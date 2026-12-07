"""Rebuild the project's Lean modules and run Audit.lean using installed dependencies."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time


ROOT = Path(__file__).resolve().parent
AUDIT = Path("Audit.lean")
THEOREMS = Path("checks/MainTheorems.lean")
TARGETS = ("v60_general", "v60_regular", "v60_sharp_general", "v60_sharp_regular")
REFERENCE = "Overfull_v60_elementary.tex"
REFERENCE_SHA256 = "2dc3281b9787cff86c1be7e14a8e27fdd7ea2caa30b81bc38b0f38e612650702"
V64_REFERENCE = "Overfull_Proposed_Third_v64_06Dec2026.tex"
V64_SHA256 = "253d53f4a787ce160ae6841638ec5e84f771e08c4efdd2b96e96b5ecb9aae9a0"
V64_CHECKS = Path("checks/V64Statements.lean")
ALGORITHM_EXAMPLES = Path("checks/V69AlgorithmExamples.lean")
V69_REFERENCE = "Overfull_Proposed_Third_v69_06Dec2026.tex"
V69_SHA256 = "486687833bc58860e071aae26299c31e485358c96f8a4a38c60f7f2cb48e8428"


def check_manuscript(path, filename, digest):
    if path is not None and hashlib.sha256(path.read_bytes()).hexdigest() != digest:
        raise ValueError(f"The supplied manuscript differs from {filename}")
    return {"filename": filename, "sha256": digest, "hash_checked": path is not None}


def verify(lean, work, jobs, components_only, checkpoint=None, manuscript=None, v64_manuscript=None,
           v69_manuscript=None):
    reference = check_manuscript(manuscript, REFERENCE, REFERENCE_SHA256)
    v64_reference = check_manuscript(v64_manuscript, V64_REFERENCE, V64_SHA256)
    v69_reference = check_manuscript(v69_manuscript, V69_REFERENCE, V69_SHA256)
    source = work / "source"
    library = work / "lib"
    library.mkdir()
    inherited = [str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
    deps_env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(source), *inherited]))
    build_env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(library), *inherited]))
    version = subprocess.check_output([lean, "--version"], cwd=ROOT, text=True).strip()
    print(version, flush=True)
    toolchain = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
    expected_version = toolchain.split(":v")[-1]
    if f"version {expected_version}," not in version:
        raise ValueError(f"{toolchain} is required, got {version}")

    # Compile the same bytes we hash, even if a working file changes during the run.
    paths = sorted(ROOT.glob("*.lean"))
    for package in ["Overfull", "LeanPool"]:
        paths.extend(sorted((ROOT / package).rglob("*.lean")))
    hashes = {}
    for path in paths:
        relative = path.relative_to(ROOT)
        snapshot = source / relative
        snapshot.parent.mkdir(parents=True, exist_ok=True)
        content = path.read_bytes()
        snapshot.write_bytes(content)
        hashes[relative] = hashlib.sha256(content).hexdigest()
    goal_source = source / THEOREMS
    goal_source.parent.mkdir(parents=True, exist_ok=True)
    goal_contents = (ROOT / THEOREMS).read_bytes()
    goal_source.write_bytes(goal_contents)
    v64_source = source / V64_CHECKS
    v64_contents = (ROOT / V64_CHECKS).read_bytes()
    v64_source.write_bytes(v64_contents)
    example_source = source / ALGORITHM_EXAMPLES
    example_contents = (ROOT / ALGORITHM_EXAMPLES).read_bytes()
    example_source.write_bytes(example_contents)

    dependencies = {}
    for path in hashes:
        output = subprocess.check_output(
            [lean, "--deps", str(source / path)], cwd=ROOT, env=deps_env, text=True, encoding="utf-8"
        )
        local = set()
        for line in output.splitlines():
            dependency = Path(line).resolve()
            if dependency.is_relative_to(source):
                target = dependency.relative_to(source).with_suffix(".lean")
                if target not in hashes:
                    raise ValueError(f"{path} imports missing project source {target}")
                local.add(target)
        dependencies[path] = sorted(local)
    # The axiom audit inspects the modules actually imported by Audit.lean.
    # Compiling some additional module by itself would leave it unaudited.
    imported = set()
    pending = [AUDIT]
    while pending:
        path = pending.pop()
        if path not in imported:
            imported.add(path)
            pending.extend(dependencies[path])
    if omitted := hashes.keys() - imported:
        raise ValueError(f"Lean sources missing from the audit imports: {sorted(omitted)}")

    # An optional, trusted local checkpoint is useful when a long build is
    # interrupted. A new directory starts empty. A module key includes the
    # complete local import closure, compiler and pinned library configuration.
    # A normal invocation always rebuilds everything from source.
    reused = set()
    keys = {}
    if checkpoint is not None:
        checkpoint.mkdir(parents=True, exist_ok=True)
        context = [version, inherited, hashes[AUDIT],
                   hashlib.sha256((ROOT / "lake-manifest.json").read_bytes()).hexdigest(),
                   hashlib.sha256(Path(__file__).read_bytes()).hexdigest()]
        for path in TopologicalSorter(dependencies).static_order():
            signature = [context, path.as_posix(), hashes[path], [keys[d] for d in dependencies[path]]]
            keys[path] = hashlib.sha256(json.dumps(signature).encode()).hexdigest()

    def compile_module(path):
        target = (library / path).with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        cached = None if checkpoint is None or path == AUDIT else checkpoint / keys[path]
        if cached and (cached / "outputs.json").is_file():
            outputs = json.loads((cached / "outputs.json").read_text(encoding="ascii"))
            if target.name in outputs and all(
                Path(name).name == name and name.startswith(target.stem + ".") and
                (cached / name).is_file() and hashlib.sha256((cached / name).read_bytes()).hexdigest() == digest
                for name, digest in outputs.items()
            ):
                for name in outputs:
                    shutil.copyfile(cached / name, target.parent / name)
                reused.add(path)
                return ""
        print(f"Checking {path.as_posix()}", flush=True)
        for attempt in range(3):
            result = subprocess.run(
                [lean, f"--root={source}", "-DwarningAsError=true", "-o", str(target), str(source / path)],
                cwd=ROOT, env=build_env, capture_output=True, text=True, encoding="utf-8",
            )
            if result.returncode and "std::bad_alloc" in result.stderr and attempt < 2:
                print(f"Insufficient memory to check {path}. Retrying in 20 seconds.", flush=True)
                time.sleep(20)
                continue
            break
        if result.stderr:
            print(result.stderr, file=sys.stderr, flush=True)
        if result.returncode or path != AUDIT:
            if result.stdout:
                print(result.stdout, flush=True)
        result.check_returncode()
        if cached:
            cached.mkdir(exist_ok=True)
            outputs = {}
            # Lean's module system emits additional .olean.server, .olean.private
            # and .ir files for some sources. Each one is an import dependency.
            for artifact in sorted(target.parent.glob(target.stem + ".*")):
                if artifact.is_file():
                    shutil.copyfile(artifact, cached / artifact.name)
                    outputs[artifact.name] = hashlib.sha256(artifact.read_bytes()).hexdigest()
            (cached / "outputs.json").write_text(json.dumps(outputs, sort_keys=True) + "\n", encoding="ascii", newline="\n")
        return result.stdout.strip() if path == AUDIT else ""

    order = []
    audit_output = ""
    schedule = TopologicalSorter(dependencies)
    schedule.prepare()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while schedule.is_active():
            ready = sorted(schedule.get_ready())
            for path, message in zip(ready, pool.map(compile_module, ready)):
                if path == AUDIT:
                    audit_output = message
                    print(message, flush=True)
                order.append(path)
            schedule.done(*ready)
    gate = subprocess.run(
        [lean, f"--root={source}", "-DwarningAsError=true", str(goal_source)],
        cwd=ROOT, env=build_env, text=True, encoding="utf-8",
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    # Independently elaborate each of the four exact statements from the same
    # source. A failed joint check can coexist with two proved sharpness results.
    blocks = re.split(r"^-- Target: (\w+)\s*$", goal_contents.decode("utf-8"), flags=re.MULTILINE)
    if tuple(blocks[1::2]) != TARGETS:
        raise ValueError("The publication check must include all four v60 targets")
    individual = {}
    for name, example in zip(blocks[1::2], blocks[2::2]):
        target_source = source / THEOREMS.parent / f"{name}.lean"
        target_source.write_text(blocks[0] + example, encoding="utf-8")
        result = subprocess.run(
            [lean, f"--root={source}", "-DwarningAsError=true", str(target_source)],
            cwd=ROOT, env=build_env, text=True, encoding="utf-8",
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
        individual[name] = result.returncode == 0
        if result.returncode and f"Overfull.{name}" not in result.stdout:
            print(result.stdout, file=sys.stderr, flush=True)
        print(f"{name}: {'proved' if individual[name] else 'unproved'}", flush=True)
    if all(individual.values()) != (gate.returncode == 0):
        raise ValueError("Individual and combined publication checks disagree")
    if gate.returncode:
        print(gate.stdout, file=sys.stderr, flush=True)
        if not components_only:
            gate.check_returncode()
    subprocess.run(
        [lean, f"--root={source}", "-DwarningAsError=true", str(v64_source)],
        cwd=ROOT, env=build_env, check=True,
    )
    subprocess.run(
        [lean, f"--root={source}", "-DwarningAsError=true", str(example_source)],
        cwd=ROOT, env=build_env, check=True,
    )
    return {
        "scope": "components only" if components_only else "audited components and publication statements",
        "publication_statements_proved": gate.returncode == 0,
        "publication_statements": individual,
        "publication_test_exit_code": gate.returncode,
        "publication_test_diagnostics": gate.stdout.strip().replace(str(source), "."),
        "statement_test_sha256": hashlib.sha256(goal_contents).hexdigest(),
        "lean_version": version,
        "warning_as_error": True,
        "modules_from_local_checkpoint": sorted(p.as_posix() for p in reused),
        "manuscript_reference": reference,
        "v64": {
            "manuscript_reference": v64_reference,
            "statement_test_sha256": hashlib.sha256(v64_contents).hexdigest(),
            "general_and_regular_from_structure_theorem": True,
            "general_and_regular_sharpness_unconditional": True,
            "extremal_existence_structure_part_three_unconditional": True,
            "structure_theorem": "proved from EdmondsMatchingPolytopeTheorem, PlantholtEight, PlantholtTipnisNine and PlantholtTipnisTen",
        },
        "v69": {
            "manuscript_reference": v69_reference,
            "coverage": "verification/v69.md",
            "statement_test": V64_CHECKS.as_posix(),
            "algorithm_execution_tests": ALGORITHM_EXAMPLES.as_posix(),
            "algorithm_execution_tests_sha256": hashlib.sha256(example_contents).hexdigest(),
            "boundary_alternative_from_edmonds": True,
            "five_tight_sets_from_edmonds": True,
            "regular_from_edmonds": True,
            "general_from_edmonds_and_plantholt_tipnis_ten": True,
            "structure_theorem_from_cited_small_order_and_edmonds": True,
            "cut_subroutine_specifications": ["BinaryMinimumOddCut", "RootMinimumCut", "BinaryMinimumCut"],
            "cited_theorems_as_hypotheses": [
                "EdmondsMatchingPolytopeTheorem", "PlantholtEight",
                "PlantholtTipnisNine", "PlantholtTipnisTen",
                "GoldbergSeymourTheorem", "ErdosStoneSimonovitsTheorem",
                "CitedCutAlgorithms",
            ],
        },
        "project_inputs": {
            path: hashlib.sha256((ROOT / path).read_bytes()).hexdigest()
            for path in ["lean-toolchain", "lakefile.toml", "lake-manifest.json",
                         "verify.py"]
        },
        "modules": [{"source": p.as_posix(), "sha256": hashes[p]} for p in order],
        "audit_output": audit_output,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Lean executable (default: lean on PATH)")
    parser.add_argument("--jobs", type=int, default=1, help="simultaneous independent Lean processes")
    parser.add_argument("--components-only", action="store_true",
                        help="report the component audit even if the publication statements fail")
    parser.add_argument("--receipt", type=Path, help="write a new JSON receipt after a successful audit")
    parser.add_argument("--checkpoint", type=Path, help="reuse outputs from a trusted local build directory")
    parser.add_argument("--manuscript", type=Path,
                        help="check that an external copy of the manuscript matches the reference SHA-256")
    parser.add_argument("--v64-manuscript", type=Path,
                        help="check an external copy of the December 6 multigraph manuscript")
    parser.add_argument("--v69-manuscript", type=Path,
                        help="check an external copy of the v69 multigraph manuscript")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("jobs must be positive")
    if args.receipt and args.receipt.exists():
        parser.error(f"receipt already exists: {args.receipt}")
    lean = os.fspath(Path(args.lean).resolve()) if os.path.dirname(args.lean) else args.lean
    try:
        with tempfile.TemporaryDirectory(prefix="overfull-verify-") as directory:
            receipt = verify(lean, Path(directory).resolve(), args.jobs, args.components_only,
                             args.checkpoint, args.manuscript, args.v64_manuscript,
                             args.v69_manuscript)
        if args.receipt:
            with args.receipt.open("x", encoding="utf-8", newline="\n") as out:
                json.dump(receipt, out, indent=2, ensure_ascii=False)
                out.write("\n")
        print(f"Verified {len(receipt['modules'])} Lean source files ({receipt['scope']}).", flush=True)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        print(f"Verification failed: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())

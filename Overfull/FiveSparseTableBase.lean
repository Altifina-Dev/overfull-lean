import Overfull.FiveCornerTable

/-! Local support and blocked-corner configurations at a vertex with
two to four neighbors. A pair of neighbors is blocked when their full
classes belong to one forbidden part. The two tests on every pair and
the coverage test on every triangle are evaluated as soon as their rows
are known. -/

namespace Overfull.FiveSparseTable

abbrev L := Fin 5
abbrev N := Fin 4
abbrev Row := Fin 36
abbrev SBits := Bool × Bool × Bool × Bool
abbrev CBits := Bool × Bool × Bool × Bool × Bool × Bool

def neighbor (v : L) (j : N) : L := v.succAbove j

def slot (v u : L) : N := ⟨(if u.val < v.val then u.val else u.val-1)%4,Nat.mod_lt _ (by decide)⟩

theorem neighbor_slot : ∀ v u : L, v≠u → neighbor v (slot v u)=u := by decide

theorem neighbor_ne : ∀ (v : L) (j : N), v≠neighbor v j := by decide

theorem neighbor_inj : ∀ v : L, Function.Injective (neighbor v) := by unfold Function.Injective; decide

def supportBits (s : SBits) (j : N) : Bool :=
  match j.val with | 0 => s.1 | 1 => s.2.1 | 2 => s.2.2.1 | _ => s.2.2.2

def cornerBits (c : CBits) (j k : N) : Bool :=
  match (min j k).val, (max j k).val with
  | 0, 1 => c.1
  | 0, 2 => c.2.1
  | 0, 3 => c.2.2.1
  | 1, 2 => c.2.2.2.1
  | 1, 3 => c.2.2.2.2.1
  | 2, 3 => c.2.2.2.2.2
  | _, _ => false

def seen (r : Row) (j : N) : Bool :=
  match j.val with
  | 0 => (68715536123 : Nat).testBit r.val
  | 1 => (68719222653 : Nat).testBit r.val
  | 2 => (68719468670 : Nat).testBit r.val
  | _ => (68719476608 : Nat).testBit r.val

def excluded (r : Row) (j : N) : Bool :=
  match j.val with
  | 0 => (34359873731 : Nat).testBit r.val
  | 1 => (17181968677 : Nat).testBit r.val
  | 2 => (2148605974 : Nat).testBit r.val
  | _ => (134784384 : Nat).testBit r.val

def forced (r : Row) (j : N) : Bool :=
  match j.val with
  | 0 => (63812377843 : Nat).testBit r.val
  | 1 => (64369466741 : Nat).testBit r.val
  | 2 => (68136181878 : Nat).testBit r.val
  | _ => (68622728576 : Nat).testBit r.val

def blocked (r : Row) (j k : N) : Bool :=
  match (min j k).val, (max j k).val with
  | 0, 1 => (10880025616 : Nat).testBit r.val
  | 0, 2 => (18404638752 : Nat).testBit r.val
  | 0, 3 => (19629410304 : Nat).testBit r.val
  | 1, 2 => (34830024768 : Nat).testBit r.val
  | 1, 3 => (38118887424 : Nat).testBit r.val
  | 2, 3 => (64426737664 : Nat).testBit r.val
  | _, _ => false

def rowValid (s : SBits) (c : CBits) :=
  (∀ j k, cornerBits c j k=true → supportBits s j=true ∧ supportBits s k=true) ∧
  (∀ j k l, j≠k → j≠l → k≠l → cornerBits c j k=true → cornerBits c j l=true → cornerBits c k l=true) ∧
  (∃ j k, j≠k ∧ supportBits s j=true ∧ supportBits s k=true ∧ cornerBits c j k=false)

private def validTest (s : SBits) (c : CBits) : Bool :=
  ((List.finRange 4).all fun j => (List.finRange 4).all fun k =>
    decide (cornerBits c j k=true → supportBits s j=true ∧ supportBits s k=true)) &&
  ((List.finRange 4).all fun j => (List.finRange 4).all fun k => (List.finRange 4).all fun l =>
    decide (j≠k → j≠l → k≠l → cornerBits c j k=true → cornerBits c j l=true → cornerBits c k l=true)) &&
  ((List.finRange 4).any fun j => (List.finRange 4).any fun k =>
    decide (j≠k ∧ supportBits s j=true ∧ supportBits s k=true ∧ cornerBits c j k=false))

private def matchesRow (s : SBits) (c : CBits) (r : Row) : Bool :=
  ((List.finRange 4).all fun j => decide (seen r j=supportBits s j)) &&
  ((List.finRange 4).all fun j => (List.finRange 4).all fun k => decide (blocked r j k=cornerBits c j k))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
private theorem row_table : ∀ (s : SBits) (c : CBits), validTest s c=true →
    (List.finRange 36).any (matchesRow s c)=true := by decide

theorem realize (s : SBits) (c : CBits) (h : rowValid s c) : ∃ r : Row,
    (∀ j, seen r j=supportBits s j) ∧ (∀ j k, blocked r j k=cornerBits c j k) := by
  obtain ⟨a,b,j,k,distinct,first,second,openPair⟩ := h
  have yes : validTest s c=true := by
    simp only [validTest,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,decide_eq_true_eq]
    exact ⟨⟨fun x _ y _ => a x y,fun x _ y _ z _ => b x y z⟩,j,by simp,k,by simp,distinct,first,second,openPair⟩
  obtain ⟨r,_,ok⟩ := List.any_eq_true.mp (row_table s c yes)
  simp only [matchesRow,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  exact ⟨r,fun x => ok.1 x (by simp),fun x y => ok.2 x (by simp) y (by simp)⟩

theorem excluded_spec : ∀ (r : Row) (u : N), excluded r u=true ↔ seen r u=true ∧
    ∀ x y, x≠u → y≠u → x≠y → seen r x=true → seen r y=true → blocked r x y=true := by decide

theorem forced_spec : ∀ (r : Row) (u : N), forced r u=true ↔
    excluded r u=true ∨ ∃ j, j≠u ∧ blocked r u j=true := by decide

def pairGate (v u : L) (a b : Row) : Bool :=
  (seen a (slot v u) == seen b (slot u v)) &&
  !(excluded a (slot v u) && forced b (slot u v)) &&
  !(excluded b (slot u v) && forced a (slot v u))

def triangleGate (v u w : L) (a b c : Row) : Bool :=
  !(seen a (slot v u) && seen a (slot v w) && seen b (slot u w)) ||
    blocked a (slot v u) (slot v w) || blocked b (slot u v) (slot u w) || blocked c (slot w v) (slot w u)

def gate1 (r0 r1 : Row) : Bool :=
  pairGate 0 1 r0 r1

def gate2 (r0 r1 r2 : Row) : Bool :=
  pairGate 0 2 r0 r2 &&
  pairGate 1 2 r1 r2 &&
  triangleGate 0 1 2 r0 r1 r2

def gate3 (r0 r1 r2 r3 : Row) : Bool :=
  pairGate 0 3 r0 r3 &&
  pairGate 1 3 r1 r3 &&
  pairGate 2 3 r2 r3 &&
  triangleGate 0 1 3 r0 r1 r3 &&
  triangleGate 0 2 3 r0 r2 r3 &&
  triangleGate 1 2 3 r1 r2 r3

def gate4 (r0 r1 r2 r3 r4 : Row) : Bool :=
  pairGate 0 4 r0 r4 &&
  pairGate 1 4 r1 r4 &&
  pairGate 2 4 r2 r4 &&
  pairGate 3 4 r3 r4 &&
  triangleGate 0 1 4 r0 r1 r4 &&
  triangleGate 0 2 4 r0 r2 r4 &&
  triangleGate 0 3 4 r0 r3 r4 &&
  triangleGate 1 2 4 r1 r2 r4 &&
  triangleGate 1 3 4 r1 r3 r4 &&
  triangleGate 2 3 4 r2 r3 r4

def full (r : L → Row) := (List.finRange 5).all (fun v => (List.finRange 4).all (seen (r v)))

def center (r : L → Row) (v : L) :=
  (!(List.finRange 4).all (seen (r v))) &&
  (List.finRange 4).all (fun j =>
    !(seen (r v) j) || forced (r (neighbor v j)) (slot (neighbor v j) v))

def rows (r0 r1 r2 r3 r4 : Row) (v : L) : Row :=
  match v.val with | 0 => r0 | 1 => r1 | 2 => r2 | 3 => r3 | _ => r4

def outcome (r : L → Row) := full r || (List.finRange 5).any (center r)

end Overfull.FiveSparseTable

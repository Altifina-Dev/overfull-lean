import Overfull.CircuitReduction

/-! Finite corner classification for five labels. The 14 rows list all
partitions of four neighbors except the single four-element block. -/
namespace Overfull.FiveCornerTable

abbrev Row := Fin 14

def bit (r : Row) (k : Nat) : Bool :=
  match k with
  | 0 => (2594 : Nat).testBit r.val
  | 1 => (4388 : Nat).testBit r.val
  | 2 => (4680 : Nat).testBit r.val
  | 3 => (8304 : Nat).testBit r.val
  | 4 => (9088 : Nat).testBit r.val
  | 5 => (15360 : Nat).testBit r.val
  | _ => false

def gate1 (r0 r1 : Row) : Bool :=
  (!(bit (r1) 3 && bit (r1) 4) ||
    !bit (r0) 0 && !bit (r0) 1 && !bit (r0) 2 && !(bit (r0) 3 && bit (r0) 4)) &&
  (!(bit (r0) 3 && bit (r0) 4) ||
    !bit (r1) 0 && !bit (r1) 1 && !bit (r1) 2 && !(bit (r1) 3 && bit (r1) 4))

def gate2 (r0 r1 r2 : Row) : Bool :=
  (!(bit (r2) 3 && bit (r2) 4) ||
    !bit (r0) 0 && !bit (r0) 3 && !bit (r0) 4 && !(bit (r0) 1 && bit (r0) 2)) &&
  (!(bit (r0) 1 && bit (r0) 2) ||
    !bit (r2) 0 && !bit (r2) 1 && !bit (r2) 2 && !(bit (r2) 3 && bit (r2) 4)) &&
  (!(bit (r2) 1 && bit (r2) 2) ||
    !bit (r1) 0 && !bit (r1) 3 && !bit (r1) 4 && !(bit (r1) 1 && bit (r1) 2)) &&
  (!(bit (r1) 1 && bit (r1) 2) ||
    !bit (r2) 0 && !bit (r2) 3 && !bit (r2) 4 && !(bit (r2) 1 && bit (r2) 2)) &&
  (bit (r0) 0 || bit (r1) 0 || bit (r2) 0)

def gate3 (r0 r1 r2 r3 : Row) : Bool :=
  (!(bit (r3) 3 && bit (r3) 4) ||
    !bit (r0) 1 && !bit (r0) 3 && !bit (r0) 5 && !(bit (r0) 0 && bit (r0) 2)) &&
  (!(bit (r0) 0 && bit (r0) 2) ||
    !bit (r3) 0 && !bit (r3) 1 && !bit (r3) 2 && !(bit (r3) 3 && bit (r3) 4)) &&
  (!(bit (r3) 1 && bit (r3) 2) ||
    !bit (r1) 1 && !bit (r1) 3 && !bit (r1) 5 && !(bit (r1) 0 && bit (r1) 2)) &&
  (!(bit (r1) 0 && bit (r1) 2) ||
    !bit (r3) 0 && !bit (r3) 3 && !bit (r3) 4 && !(bit (r3) 1 && bit (r3) 2)) &&
  (!(bit (r3) 0 && bit (r3) 2) ||
    !bit (r2) 1 && !bit (r2) 3 && !bit (r2) 5 && !(bit (r2) 0 && bit (r2) 2)) &&
  (!(bit (r2) 0 && bit (r2) 2) ||
    !bit (r3) 1 && !bit (r3) 3 && !bit (r3) 5 && !(bit (r3) 0 && bit (r3) 2)) &&
  (bit (r0) 1 || bit (r1) 1 || bit (r3) 0) &&
  (bit (r0) 3 || bit (r2) 1 || bit (r3) 1) &&
  (bit (r1) 3 || bit (r2) 3 || bit (r3) 3)

def gate4 (r0 r1 r2 r3 r4 : Row) : Bool :=
  (!(bit (r4) 3 && bit (r4) 4) ||
    !bit (r0) 2 && !bit (r0) 4 && !bit (r0) 5 && !(bit (r0) 0 && bit (r0) 1)) &&
  (!(bit (r0) 0 && bit (r0) 1) ||
    !bit (r4) 0 && !bit (r4) 1 && !bit (r4) 2 && !(bit (r4) 3 && bit (r4) 4)) &&
  (!(bit (r4) 1 && bit (r4) 2) ||
    !bit (r1) 2 && !bit (r1) 4 && !bit (r1) 5 && !(bit (r1) 0 && bit (r1) 1)) &&
  (!(bit (r1) 0 && bit (r1) 1) ||
    !bit (r4) 0 && !bit (r4) 3 && !bit (r4) 4 && !(bit (r4) 1 && bit (r4) 2)) &&
  (!(bit (r4) 0 && bit (r4) 2) ||
    !bit (r2) 2 && !bit (r2) 4 && !bit (r2) 5 && !(bit (r2) 0 && bit (r2) 1)) &&
  (!(bit (r2) 0 && bit (r2) 1) ||
    !bit (r4) 1 && !bit (r4) 3 && !bit (r4) 5 && !(bit (r4) 0 && bit (r4) 2)) &&
  (!(bit (r4) 0 && bit (r4) 1) ||
    !bit (r3) 2 && !bit (r3) 4 && !bit (r3) 5 && !(bit (r3) 0 && bit (r3) 1)) &&
  (!(bit (r3) 0 && bit (r3) 1) ||
    !bit (r4) 2 && !bit (r4) 4 && !bit (r4) 5 && !(bit (r4) 0 && bit (r4) 1)) &&
  (bit (r0) 2 || bit (r1) 2 || bit (r4) 0) &&
  (bit (r0) 4 || bit (r2) 2 || bit (r4) 1) &&
  (bit (r0) 5 || bit (r3) 2 || bit (r4) 2) &&
  (bit (r1) 4 || bit (r2) 4 || bit (r4) 3) &&
  (bit (r1) 5 || bit (r3) 4 || bit (r4) 4) &&
  (bit (r2) 5 || bit (r3) 5 || bit (r4) 5)

def unique (x y z : Bool) := (x && !y && !z) || (!x && y && !z) || (!x && !y && z)

def complete (r0 r1 r2 r3 r4 : Row) : Bool :=
  ((bit (r0) 0 && bit (r0) 5) || (bit (r0) 1 && bit (r0) 4) || (bit (r0) 2 && bit (r0) 3)) &&
  ((bit (r1) 0 && bit (r1) 5) || (bit (r1) 1 && bit (r1) 4) || (bit (r1) 2 && bit (r1) 3)) &&
  ((bit (r2) 0 && bit (r2) 5) || (bit (r2) 1 && bit (r2) 4) || (bit (r2) 2 && bit (r2) 3)) &&
  ((bit (r3) 0 && bit (r3) 5) || (bit (r3) 1 && bit (r3) 4) || (bit (r3) 2 && bit (r3) 3)) &&
  ((bit (r4) 0 && bit (r4) 5) || (bit (r4) 1 && bit (r4) 4) || (bit (r4) 2 && bit (r4) 3)) &&
  unique (bit (r0) 0) (bit (r1) 0) (bit (r2) 0) &&
  unique (bit (r0) 1) (bit (r1) 1) (bit (r3) 0) &&
  unique (bit (r0) 2) (bit (r1) 2) (bit (r4) 0) &&
  unique (bit (r0) 3) (bit (r2) 1) (bit (r3) 1) &&
  unique (bit (r0) 4) (bit (r2) 2) (bit (r4) 1) &&
  unique (bit (r0) 5) (bit (r3) 2) (bit (r4) 2) &&
  unique (bit (r1) 3) (bit (r2) 3) (bit (r3) 3) &&
  unique (bit (r1) 4) (bit (r2) 4) (bit (r4) 3) &&
  unique (bit (r1) 5) (bit (r3) 4) (bit (r4) 4) &&
  unique (bit (r2) 5) (bit (r3) 5) (bit (r4) 5)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3500000 in
private theorem certify : ∀ r0 r1 : Row, gate1 r0 r1 = true →
    ∀ r2 : Row, gate2 r0 r1 r2 = true →
    ∀ r3 : Row, gate3 r0 r1 r2 r3 = true →
    ∀ r4 : Row, gate4 r0 r1 r2 r3 r4 = true →
    complete r0 r1 r2 r3 r4 = true := by decide

theorem classified (r0 r1 r2 r3 r4 : Row)
    (h1 : gate1 r0 r1 = true)
    (h2 : gate2 r0 r1 r2 = true)
    (h3 : gate3 r0 r1 r2 r3 = true)
    (h4 : gate4 r0 r1 r2 r3 r4 = true) :
    complete r0 r1 r2 r3 r4 = true := certify r0 r1 h1 r2 h2 r3 h3 r4 h4

end Overfull.FiveCornerTable

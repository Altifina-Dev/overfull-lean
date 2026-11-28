import Overfull.FiveSparseTableBase

/-! Exhaustive compatibility check of the 36 locally realizable support
and corner states. The first row is fixed in each of the 36 certificates
to bound the size of each separate kernel reduction. -/

namespace Overfull.FiveSparseTable

private def suffix (r0 : Row) := ∀ r1 : Row, gate1 r0 r1=true → ∀ r2 : Row, gate2 r0 r1 r2=true →
  ∀ r3 : Row, gate3 r0 r1 r2 r3=true → ∀ r4 : Row, gate4 r0 r1 r2 r3 r4=true → outcome (rows r0 r1 r2 r3 r4)=true

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private theorem check0 : suffix 0 := by unfold suffix; decide
private theorem check1 : suffix 1 := by unfold suffix; decide
private theorem check2 : suffix 2 := by unfold suffix; decide
private theorem check3 : suffix 3 := by unfold suffix; decide
private theorem check4 : suffix 4 := by unfold suffix; decide
private theorem check5 : suffix 5 := by unfold suffix; decide
private theorem check6 : suffix 6 := by unfold suffix; decide
private theorem check7 : suffix 7 := by unfold suffix; decide
private theorem check8 : suffix 8 := by unfold suffix; decide
private theorem check9 : suffix 9 := by unfold suffix; decide
private theorem check10 : suffix 10 := by unfold suffix; decide
private theorem check11 : suffix 11 := by unfold suffix; decide
private theorem check12 : suffix 12 := by unfold suffix; decide
private theorem check13 : suffix 13 := by unfold suffix; decide
private theorem check14 : suffix 14 := by unfold suffix; decide
private theorem check15 : suffix 15 := by unfold suffix; decide
private theorem check16 : suffix 16 := by unfold suffix; decide
private theorem check17 : suffix 17 := by unfold suffix; decide
private theorem check18 : suffix 18 := by unfold suffix; decide
private theorem check19 : suffix 19 := by unfold suffix; decide
private theorem check20 : suffix 20 := by unfold suffix; decide
private theorem check21 : suffix 21 := by unfold suffix; decide
private theorem check22 : suffix 22 := by unfold suffix; decide
private theorem check23 : suffix 23 := by unfold suffix; decide
private theorem check24 : suffix 24 := by unfold suffix; decide
private theorem check25 : suffix 25 := by unfold suffix; decide
private theorem check26 : suffix 26 := by unfold suffix; decide
private theorem check27 : suffix 27 := by unfold suffix; decide
private theorem check28 : suffix 28 := by unfold suffix; decide
private theorem check29 : suffix 29 := by unfold suffix; decide
private theorem check30 : suffix 30 := by unfold suffix; decide
private theorem check31 : suffix 31 := by unfold suffix; decide
private theorem check32 : suffix 32 := by unfold suffix; decide
private theorem check33 : suffix 33 := by unfold suffix; decide
private theorem check34 : suffix 34 := by unfold suffix; decide
private theorem check35 : suffix 35 := by unfold suffix; decide

theorem classified (r : L → Row) (h1 : gate1 (r 0) (r 1)=true) (h2 : gate2 (r 0) (r 1) (r 2)=true)
    (h3 : gate3 (r 0) (r 1) (r 2) (r 3)=true) (h4 : gate4 (r 0) (r 1) (r 2) (r 3) (r 4)=true) :
    outcome r=true := by
  have all (i : Row) : suffix i := by
    fin_cases i
    · exact check0
    · exact check1
    · exact check2
    · exact check3
    · exact check4
    · exact check5
    · exact check6
    · exact check7
    · exact check8
    · exact check9
    · exact check10
    · exact check11
    · exact check12
    · exact check13
    · exact check14
    · exact check15
    · exact check16
    · exact check17
    · exact check18
    · exact check19
    · exact check20
    · exact check21
    · exact check22
    · exact check23
    · exact check24
    · exact check25
    · exact check26
    · exact check27
    · exact check28
    · exact check29
    · exact check30
    · exact check31
    · exact check32
    · exact check33
    · exact check34
    · exact check35
  have agree : rows (r 0) (r 1) (r 2) (r 3) (r 4)=r := by funext j; fin_cases j <;> rfl
  simpa only [agree] using all (r 0) (r 1) h1 (r 2) h2 (r 3) h3 (r 4) h4

end Overfull.FiveSparseTable

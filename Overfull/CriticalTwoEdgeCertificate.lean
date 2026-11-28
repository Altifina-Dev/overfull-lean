import Overfull.CaoChenBoardWin

/-! Recolouring a five-vertex path with two low terminal vertices. Each
branch of each two-colour interchange is checked in the kernel. -/

namespace Overfull.CaoChen.TwoEdgeCertificate
open Board

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def d0 : Diagram := ⟨0,1,[⟨0,2,0⟩,⟨1,3,1⟩,⟨2,4,1⟩],[(0,0),(1,0)]⟩
private def d1 : Diagram := ⟨0,1,[⟨0,2,4⟩,⟨1,3,3⟩,⟨2,4,1⟩],[(0,0),(0,1),(3,1),(0,2),(3,2),(1,4),(4,4),(0,5),(4,5)]⟩
private def d2 : Diagram := ⟨0,1,[⟨0,2,2⟩,⟨1,3,3⟩,⟨2,4,1⟩],[(0,0),(0,1),(3,1),(1,2),(3,2),(0,4),(4,4),(0,5),(4,5)]⟩
private def d3 : Diagram := ⟨0,1,[⟨0,2,2⟩,⟨1,3,2⟩,⟨2,4,1⟩],[(0,0),(0,1),(3,1),(1,3),(3,3),(0,4),(4,4),(0,5),(4,5)]⟩
private def d4 : Diagram := ⟨0,1,[⟨0,2,2⟩,⟨1,3,2⟩,⟨2,4,1⟩],[(0,0),(0,1),(3,1),(0,3),(3,3),(1,4),(4,4),(0,5),(4,5)]⟩
private def d5 : Diagram := ⟨0,1,[⟨0,2,2⟩,⟨1,3,2⟩,⟨2,4,1⟩],[(0,0),(1,1),(3,1),(0,3),(3,3),(0,4),(4,4),(0,5),(4,5)]⟩
private def d6 : Diagram := ⟨0,1,[⟨0,2,2⟩,⟨1,3,1⟩,⟨2,4,1⟩],[(0,0),(1,2),(3,2),(0,3),(3,3),(0,4),(4,4),(0,5),(4,5)]⟩
private def d7 : Diagram := ⟨0,1,[⟨0,2,0⟩,⟨1,3,1⟩,⟨2,4,1⟩],[(1,0),(0,2),(3,2),(0,3),(3,3),(0,4),(4,4),(0,5),(4,5)]⟩
private def d8 : Diagram := ⟨0,1,[⟨0,2,4⟩,⟨1,3,1⟩,⟨2,4,1⟩],[(0,0),(0,1),(3,2),(4,2),(0,3),(3,3),(1,4),(4,4)]⟩
private def d9 : Diagram := ⟨0,1,[⟨0,2,0⟩,⟨1,3,1⟩,⟨2,4,1⟩],[(1,0),(0,1),(3,2),(4,2),(0,3),(3,3),(0,4),(4,4)]⟩
private def d10 : Diagram := ⟨0,1,[⟨0,2,3⟩,⟨1,3,3⟩,⟨2,4,2⟩],[(0,0),(0,1),(1,1),(3,1),(4,1),(3,2),(0,4),(4,4)]⟩
private def d11 : Diagram := ⟨0,1,[⟨0,2,3⟩,⟨1,3,1⟩,⟨2,4,2⟩],[(0,0),(0,1),(4,1),(3,2),(1,3),(3,3),(0,4),(4,4)]⟩
private def d12 : Diagram := ⟨0,1,[⟨0,2,0⟩,⟨1,3,1⟩,⟨2,4,2⟩],[(1,0),(0,1),(4,1),(3,2),(0,3),(3,3),(0,4),(4,4)]⟩
private def d13 : Diagram := ⟨0,1,[⟨0,2,4⟩,⟨1,3,2⟩,⟨2,4,1⟩],[(0,0),(0,1),(3,1),(4,2),(0,3),(3,3),(1,4),(4,4)]⟩
private def d14 : Diagram := ⟨0,1,[⟨0,2,0⟩,⟨1,3,2⟩,⟨2,4,1⟩],[(1,0),(0,1),(3,1),(4,2),(0,3),(3,3),(0,4),(4,4)]⟩
private def d15 : Diagram := ⟨0,1,[⟨0,2,0⟩,⟨1,3,1⟩,⟨2,4,1⟩],[(1,0),(0,2),(3,2),(4,2),(0,3),(3,3),(0,4),(4,4)]⟩
private def d16 : Diagram := ⟨0,1,[⟨0,2,2⟩,⟨1,3,2⟩,⟨2,4,1⟩],[(0,0),(0,1),(1,1),(3,1),(4,2),(3,3),(4,3)]⟩
private def d17 : Diagram := ⟨0,1,[⟨0,2,2⟩,⟨1,3,1⟩,⟨2,4,1⟩],[(0,0),(0,1),(1,2),(3,2),(4,2),(3,3),(4,3)]⟩
private def d18 : Diagram := ⟨0,1,[⟨0,2,2⟩,⟨1,3,2⟩,⟨2,4,3⟩],[(0,0),(0,1),(1,1),(3,1),(4,1),(4,2),(3,3)]⟩
private def d19 : Diagram := ⟨0,1,[⟨0,2,2⟩,⟨1,3,1⟩,⟨2,4,3⟩],[(0,0),(0,1),(4,1),(1,2),(3,2),(4,2),(3,3)]⟩
private def d20 : Diagram := ⟨0,1,[⟨0,2,2⟩,⟨1,3,3⟩,⟨2,4,1⟩],[(0,0),(0,1),(3,1),(1,2),(3,2),(4,2),(4,3)]⟩
private def d21 : Diagram := ⟨0,1,[⟨0,2,2⟩,⟨1,3,1⟩,⟨2,4,1⟩],[(0,0),(1,2),(3,2),(4,2),(0,3),(3,3),(4,3)]⟩
private def d22 : Diagram := ⟨0,1,[⟨0,2,0⟩,⟨1,3,1⟩,⟨2,4,1⟩],[(1,0),(0,2),(3,2),(4,2),(0,3),(3,3),(4,3)]⟩
def separate : Diagram := d7
def oneShared : Diagram := d15
def twoShared : Diagram := d22

private theorem w0 : Win d0 := by
  exact win_closed (by decide)

private theorem w1 : Win d1 := by
  apply win_swap 1 4 0 [] [⟨false,d0⟩] (by decide)
  intro e he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  obtain rfl := he
  exact w0

private theorem w2 : Win d2 := by
  apply win_swap 2 4 0 [] [⟨false,d1⟩] (by decide)
  intro e he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  obtain rfl := he
  exact w1

private theorem w3 : Win d3 := by
  exact win_paint 1 3 3 2 (by decide) w2

private theorem w4 : Win d4 := by
  apply win_swap 4 3 0 [] [⟨false,d3⟩] (by decide)
  intro e he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  obtain rfl := he
  exact w3

private theorem w5 : Win d5 := by
  apply win_swap 1 4 0 [] [⟨false,d4⟩] (by decide)
  intro e he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  obtain rfl := he
  exact w4

private theorem w6 : Win d6 := by
  exact win_paint 1 3 2 1 (by decide) w5

private theorem w7 : Win d7 := by
  apply win_swap 0 2 0 [] [⟨false,d6⟩] (by decide)
  intro e he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  obtain rfl := he
  exact w6

private theorem w8 : Win d8 := by
  apply win_swap 1 4 0 [] [⟨false,d0⟩] (by decide)
  intro e he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  obtain rfl := he
  exact w0

private theorem w9 : Win d9 := by
  apply win_swap 0 4 0 [] [⟨false,d8⟩] (by decide)
  intro e he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  obtain rfl := he
  exact w8

private theorem w10 : Win d10 := by
  exact win_closed (by decide)

private theorem w11 : Win d11 := by
  exact win_paint 1 3 3 1 (by decide) w10

private theorem w12 : Win d12 := by
  apply win_swap 0 3 0 [] [⟨false,d11⟩] (by decide)
  intro e he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  obtain rfl := he
  exact w11

private theorem w13 : Win d13 := by
  apply win_swap 1 4 0 [] [⟨false,d0⟩] (by decide)
  intro e he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  obtain rfl := he
  exact w0

private theorem w14 : Win d14 := by
  apply win_swap 0 4 0 [] [⟨false,d13⟩] (by decide)
  intro e he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  obtain rfl := he
  exact w13

private theorem w15 : Win d15 := by
  apply win_swap 1 2 0 [] [⟨false,d9⟩,⟨false,d12⟩,⟨false,d14⟩] (by decide)
  intro e he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl
  · exact w9
  · exact w12
  · exact w14

private theorem w16 : Win d16 := by
  exact win_closed (by decide)

private theorem w17 : Win d17 := by
  exact win_paint 1 3 2 1 (by decide) w16

private theorem w18 : Win d18 := by
  exact win_closed (by decide)

private theorem w19 : Win d19 := by
  exact win_paint 1 3 2 1 (by decide) w18

private theorem w20 : Win d20 := by
  apply win_swap 1 2 0 [] [⟨false,d0⟩] (by decide)
  intro e he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  obtain rfl := he
  exact w0

private theorem w21 : Win d21 := by
  apply win_swap 1 3 0 [] [⟨false,d17⟩,⟨false,d19⟩,⟨false,d20⟩] (by decide)
  intro e he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl
  · exact w17
  · exact w19
  · exact w20

private theorem w22 : Win d22 := by
  apply win_swap 0 2 0 [] [⟨false,d21⟩] (by decide)
  intro e he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  obtain rfl := he
  exact w21

theorem separate_win : Win separate := w7

theorem oneShared_win : Win oneShared := w15

theorem twoShared_win : Win twoShared := w22

end Overfull.CaoChen.TwoEdgeCertificate

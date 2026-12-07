import Overfull.V69PaletteCirculationFrame
import Overfull.V69PaletteCirculationDegree
import Overfull.V69PaletteCirculationSites

/-! Incidence bounds for the request triangles and the four copies of
each group triangle. -/

namespace Overfull.V69.Palette.Circulation
open Finset
open scoped Classical

variable {E V : Type*} {k s r : ℕ} (T : Templates k s)
variable (t h : E → V) (g : V → Fin s) (c : E → Fin r)

private theorem req_touch (z : U V s r) (e : E) (j q : Fin 3)
    (hit : Frame.touches z (side (vertices T t h g c (.inl (e,j))) q)) :
    reqSite t h g c z e := by
  rcases z with v | x | i <;> fin_cases j <;> fin_cases q <;>
    simp [Frame.touches,side,vertices,original,group,label,reqSite] at * <;> tauto

private theorem route_touch (z : U V s r) (i : Fin r) (p : pairs T) (b : Fin 4) (q : Fin 3)
    (hit : Frame.touches z (side (vertices T t h g c (.inr (i,p,b))) q)) :
    routeSite T z i p := by
  rcases z with v | x | j <;> fin_cases q <;>
    simp [Frame.touches,side,vertices,group,label,routeSite] at * <;> tauto

variable [Fintype E] [Fintype V]

theorem request_raw_degree (z : U V s r) {d : ℕ}
    (cap : ∀ v, deg t h v ≤ d)
    (grouped : ∀ x, ∑ v ∈ univ.filter (fun v => g v=x), deg t h v ≤ r)
    (proper : ∀ e f, c e=c f → (g (h e)=g (h f) ∨ g (t e)=g (t f)) → e=f) :
    (requestFrame T t h g c).rawDegree z ≤ 9*(d+r+s) + 12*(8*k*r+4*k*s) := by
  let count (a : Triangles T E r) :=
    ∑ q : Fin 3, if Frame.touches z (side (vertices T t h g c a) q) then 1 else 0
  have req (e : E) (j : Fin 3) : count (.inl (e,j)) ≤ if reqSite t h g c z e then 3 else 0 := by
    by_cases H : reqSite t h g c z e
    · simp only [H,ite_true]
      calc _ ≤ ∑ _q : Fin 3, 1 := sum_le_sum (fun q _ => by split_ifs <;> omega)
           _ = _ := by simp
    · simp [count,H,fun q => mt (req_touch T t h g c z e j q) H]
  have route (i : Fin r) (p : pairs T) (b : Fin 4) :
      count (.inr (i,p,b)) ≤ if routeSite T z i p then 3 else 0 := by
    by_cases H : routeSite T z i p
    · simp only [H,ite_true]
      calc _ ≤ ∑ _q : Fin 3, 1 := sum_le_sum (fun q _ => by split_ifs <;> omega)
           _ = _ := by simp
    · simp [count,H,fun q => mt (route_touch T t h g c z i p b q) H]
  have lhs (e : E) : ∑ j : Fin 3, count (.inl (e,j)) ≤ if reqSite t h g c z e then 9 else 0 := by
    apply (sum_le_sum (fun j _ => req e j)).trans
    by_cases H : reqSite t h g c z e <;> simp [H]
  have rhs (i : Fin r) (p : pairs T) : ∑ b : Fin 4, count (.inr (i,p,b)) ≤
      if routeSite T z i p then 12 else 0 := by
    apply (sum_le_sum (fun b _ => route i p b)).trans
    by_cases H : routeSite T z i p <;> simp [H]
  have expand : (requestFrame T t h g c).rawDegree z =
      (∑ e, ∑ j, count (.inl (e,j))) + ∑ i, ∑ p, ∑ b, count (.inr (i,p,b)) := by
    simp only [Frame.rawDegree,card_filter,Fintype.sum_prod_type,Fintype.sum_sum_type]
    rfl
  rw [expand]
  apply Nat.add_le_add
  · apply (sum_le_sum (fun e _ => lhs e)).trans
    have H := request_sites t h g c cap grouped proper z
    calc _ = 9*(univ.filter (reqSite t h g c z)).card := by simp [←sum_filter,Nat.mul_comm]
         _ ≤ _ := Nat.mul_le_mul_left _ H
  · apply (sum_le_sum (fun i _ => sum_le_sum (fun p _ => rhs i p))).trans
    have H := routing_sites T z
    calc _ = 12*∑ i, (univ.filter (routeSite T z i)).card := by
           rw [Finset.mul_sum]
           apply sum_congr rfl; intro i _; simp [←sum_filter,Nat.mul_comm]
         _ ≤ _ := Nat.mul_le_mul_left _ H

end Overfull.V69.Palette.Circulation

import Overfull.FiveHostDonor
import Overfull.FiveCoordinates
import Overfull.FiveCrossingPainting
import Overfull.BoundaryPaintedTargets
import Overfull.BoundaryRepairAssembly

/-! Physical boundary parity correction from the original boundary
data, with the switch components embedded into the five coordinates. -/

namespace Overfull.BoundaryApplication

open Finset SimpleGraph ContractCircuit FiveCorners BoundaryCrossing BoundaryDetach BoundaryRecords
open scoped Classical

theorem corrected_boundary : CorrectBoundaryParity := by
  classical
  apply correct_of_crossing
  intro n d k G _ part α h ha tiny five J tag p U D H old U' S f bad R lab orig few dis _ num fixed live cap degree cuts good
  let _ : Fintype S.ConnectedComponent := Fintype.ofFinite _
  have onto : Function.Surjective S.connectedComponentMk := by
    intro c
    induction c using Quot.ind with
    | _ i => exact ⟨i,rfl⟩
  have limit : Fintype.card S.ConnectedComponent≤5 := by simpa using Fintype.card_le_of_surjective _ onto
  let e : S.ConnectedComponent ↪ L := (Fintype.equivFin S.ConnectedComponent).toEmbedding.trans (Fin.castLEEmb limit)
  let chart := e ∘ S.connectedComponentMk
  let color := e ∘ lab
  have fixed' (x) (i) (eq : old x=some i) : color x=chart i := congrArg e (fixed x i eq)
  have live' (x) : ∃ i,(∃ v,old v=some i) ∧ color x=chart i := by
    obtain ⟨i,existsAt,eq⟩ := live x
    exact ⟨i,existsAt,congrArg e eq⟩
  have count (v) : ((crossingColors orig color R v).card:ℝ)≤max ((R.card:ℝ)/100) (10001*α*d)+500000 := by
    change ((crossingColors orig (e ∘ lab) R v).card:ℝ)≤_
    rw [crossing_coordinates]
    exact cap v
  have positive : 0<d := by
    by_contra! h
    have zero : d=0 := by omega
    norm_num [zero] at five
  obtain ⟨Q,s,g,paired,cover,extra,keep,all⟩ := paint_crossings H old chart color p orig R bad few dis positive
    ha.le num count (fun s=>degree (s ∘ e)) (fun s => by
      obtain ⟨odd,even⟩ := cuts (s ∘ e)
      refine ⟨odd,fun zero v => ?_⟩
      convert! even zero v using 1
      congr! 3)
    (fun c hc s=>(class_coordinates H lab e orig c s).trans (good c hc (s ∘ e)))
    (host_donor G part h tiny five chart color fixed' live')
  obtain ⟨g',same,correct⟩ := return_paint H lab e orig Q old S.connectedComponentMk p g keep all
  exact ⟨Q,s,g',paired,cover,extra,same,painted_targets H lab g' old S.connectedComponentMk p correct⟩

end Overfull.BoundaryApplication

import Overfull.V69QuotientColorBudget
import Overfull.V69QuotientColorComplete

/-! Every completed bounded-cover certificate extends to a binary
matching certificate for the whole graph in the large-order branch. -/

namespace Overfull.V69.QuotientColor

open Finset Cover Intervals Extraction

variable {n : ℕ}

theorem split_weights (μ : Pair n → ℕ) (S : Finset (Fin n)) (p : Pair n) :
    starWeights μ S p+innerWeights μ Sᶜ p = μ p := by
  induction p using Sym2.inductionOn with
  | _ u v =>
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [starWeights_mk,inner_mk,hu,hv]

theorem extendStar_spec (μ : Pair n → ℕ) (D r k : ℕ) (S : Finset (Fin n)) (L : Runs (Row n))
    (pD : 0 < D) (pk : 0 < k) (B : ExtensionBounds μ D r k S)
    (pos : ∀ w ∈ L, 0 < w.2) (ok : Model column matching (data (starWeights μ S) D) (counts L)) :
    (∀ w ∈ extendStar μ D r k S L, 0 < w.2) ∧ Model column matching (data μ D) (counts (extendStar μ D r k S L)) := by
  let cut := slots k S*r
  let F := (splitAt cut L).1
  let R := (splitAt cut L).2
  let p := positions k D r S F
  have w := model_width L ok
  have total : width F+width R = D := by
    simpa only [mass_one,w] using mass_split (fun _ => 1) L cut
  have wf : width F = cut := (split_spec L cut).2.1.trans (min_eq_left (w ▸ B.rounds))
  have wr : width R = D-cut := by omega
  have counted (q) : copies q F+copies q R = starWeights μ S q :=
    (mass_split _ L cut).trans (model_copies L ok q)
  have both := all_split (fun z : Row n × ℕ => matching z.1) L cut (rows_of_model L _ ok pos)
    (fun _ _ _ old _ _ => old)
  have room := enough_reserve μ D r k S F R pD pk B wf.ge wr counted
  have h := complete_spec F R μ Sᶜ r p (positions_inj k D r S F) B.cap wf.ge both.1 both.2 room
  refine ⟨h.1,model_of_runs _ (h.2.1.trans total) (fun q => ?_) h.2.2.2⟩
  change copies q (complete F R r p (innerWeights μ Sᶜ)) = μ q
  exact (h.2.2.1 q).trans ((congrArg (· + innerWeights μ Sᶜ q) (counted q)).trans (split_weights μ S q))

end Overfull.V69.QuotientColor

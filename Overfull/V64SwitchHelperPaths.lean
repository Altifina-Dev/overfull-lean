import Overfull.V64SwitchArms

/-! The helper colors and their alternating paths at one exceptional vertex
(proof of Theorem 4.1, TeX lines 2094–2106 and 2126–2131).

"Choose helper colors `c_3,c_4`, distinct from `c_1,c_2`, on the links from `u`
to `i,j`, respectively. For `t ∈ [2]`, let `x_t` be the private end of the
`c_{t+2}`-edge at `u`, and let `z_t` be the other end of the `c_t`-edge there.
If `z_t ∉ U`, require that `c_{t+2}` be missing at `z_t`. If `z_t ∈ U`, require
that its `c_{t+2}`-edge lead to a private end of a large link."

Here `mate f u c` is the other end of the copy of color `c` at `u`, the set
`blocked f lab a z` consists of the helper colors that the requirement at `z`
excludes, and `pathSet f lab u c h` is the vertex set of the alternating path
for the specified color `c` and the helper color `h` at `u`. -/

set_option autoImplicit false

namespace Overfull.V64.Kempe

open Finset
open scoped Classical

variable {W F : Type*} {H : Multigraph W F}

section Mate

variable {C : Type*}

/-- The other end of the copy of color `c` at `u`; the vertex `u` itself if
the color is missing at `u`. -/
noncomputable def mate (f : Coloring H C) (u : W) (c : C) : W :=
  if h : hit f u c then H.otherEnd u h.choose else u

theorem mate_eq (f : Coloring H C) {u : W} {c : C} {e : F} (he : H.Incident u e)
    (col : f e = c) : mate f u c = H.otherEnd u e := by
  have h : hit f u c := ⟨e,he,col⟩
  have spec := h.choose_spec
  have same : h.choose = e := f.proper spec.1 he (spec.2.trans col.symm)
  unfold mate
  rw [dite_eq_left h,same]

variable {k : ℕ}

/-- The vertex set of the alternating path at `u` for the specified color `c`
and the helper color `h`: the private end of the helper copy at `u`, the vertex
`u`, the other end `z` of the specified copy and, if `z` is exceptional, the
other end of the helper copy at `z`. -/
noncomputable def pathSet (f : Coloring H C) (lab : W → Option (Fin k)) (u : W) (c h : C) :
    Finset W :=
  if lab (mate f u c) = none then {mate f u h, u, mate f u c, mate f (mate f u c) h}
  else {mate f u h, u, mate f u c}

/-- The far end of the alternating path at `u`. -/
noncomputable def farEnd (f : Coloring H C) (lab : W → Option (Fin k)) (u : W) (c h : C) : W :=
  if lab (mate f u c) = none then mate f (mate f u c) h else mate f u c

end Mate

variable [Fintype F] {k D : ℕ}

/-- "Every `u ∈ U` has degree `Δ`, so exactly one edge of each color is incident
with `u`" (TeX lines 2091–2092). -/
theorem hit_of_full (f : Coloring H (Fin D)) {u : W} (full : H.degree u = D) (c : Fin D) :
    hit f u c := by
  have inj : Function.Injective (fun e : H.incidentEdges u => f e.val) := by
    intro e e' same
    exact Subtype.ext (f.proper (H.mem_incidentEdges.mp e.property)
      (H.mem_incidentEdges.mp e'.property) same)
  have bij : Function.Bijective (fun e : H.incidentEdges u => f e.val) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,by
      simpa only [Multigraph.degree,Fintype.card_coe,Fintype.card_fin] using full⟩
  obtain ⟨e,he⟩ := bij.surjective c
  exact ⟨e.val,H.mem_incidentEdges.mp e.property,he⟩

/-- The helper colors that the requirement at the other end `z` of a
specified copy excludes: all colors present at `z` if `z` is not exceptional,
and the colors of the copies at `z` outside the large links if it is. -/
noncomputable def blocked (f : Coloring H (Fin D)) (lab : W → Option (Fin k)) (a : ℝ) (z : W) :
    Finset (Fin D) :=
  if lab z = none then (H.outsideLarge lab a D z).image fun e => f e
  else (H.incidentEdges z).image fun e => f e

/-- "The respective requirements exclude at most `aΔ` and `41aΔ` choices for
the helper color" (TeX lines 2105–2106). -/
theorem card_blocked_le (f : Coloring H (Fin D)) (lab : W → Option (Fin k)) {a : ℝ}
    (nonneg : 0 ≤ a * D) (low : ∀ v, lab v ≠ none → (H.degree v : ℝ) ≤ a * D)
    (few : ∀ u, lab u = none → ((H.outsideLarge lab a D u).card : ℝ) ≤ 41 * a * D) (z : W) :
    ((blocked f lab a z).card : ℝ) ≤ 41 * a * D := by
  unfold blocked
  by_cases zU : lab z = none
  · rw [ite_eq_left zU]
    have le : (((H.outsideLarge lab a D z).image fun e => f e).card : ℝ) ≤
        (H.outsideLarge lab a D z).card := by
      exact_mod_cast card_image_le
    exact le.trans (few z zU)
  · rw [ite_eq_right zU]
    have le : (((H.incidentEdges z).image fun e => f e).card : ℝ) ≤ H.degree z := by
      exact_mod_cast (card_image_le :
        ((H.incidentEdges z).image fun e => f e).card ≤ (H.incidentEdges z).card)
    have bound := low z zU
    linarith

/-- The alternating path of a helper color at an exceptional vertex `u`: the
helper copy `e` at `u` lies in the link to `i`, its other end is a private end
with label `i`, the path is an arm, its far end is not exceptional, and the
only exceptional vertices on it are `u` and possibly the other end of the
specified copy at `u`. -/
structure Site (f : Coloring H (Fin D)) (lab : W → Option (Fin k)) (u : W) (c h : Fin D)
    (i : Fin k) (e : F) : Prop where
  atHub : H.Incident u e
  color : f e = h
  label : lab (H.otherEnd u e) = some i
  leaf : H.degree (H.otherEnd u e) = 1
  arm : Arm f c h u (H.otherEnd u e) (farEnd f lab u c h) (pathSet f lab u c h)
  far : lab (farEnd f lab u c h) ≠ none
  exceptional : ∀ w ∈ pathSet f lab u c h, lab w = none → w = u ∨ w = mate f u c

/-- "The `(c_t,c_{t+2})`-alternating path starts at `x_t`, passes through `u`,
and then reaches `z_t`. It stops there if `z_t ∉ U`, because the helper color
is missing. Otherwise it takes one more edge and stops at a private end. Thus
its far end is outside `U` and has one of the `k` labels" (TeX lines
2126–2131). -/
theorem helper_site (f : Coloring H (Fin D)) (lab : W → Option (Fin k)) {a : ℝ}
    (full : ∀ u, lab u = none → H.degree u = D) (priv : H.PrivateEnds lab a D) {u : W}
    (hu : lab u = none) {i : Fin k} (large : H.LargeLink lab a D u i) {c h : Fin D}
    (ch : c ≠ h) {eh : F} (ehl : eh ∈ H.link lab u i) (colh : f eh = h)
    (allowed : h ∉ blocked f lab a (mate f u c)) : Site f lab u c h i eh := by
  obtain ⟨uh,tagx⟩ := (H.mem_link lab).mp ehl
  have xh := H.otherEnd_incident u eh
  have leafx := priv u i hu large eh ehl
  have mx : mate f u h = H.otherEnd u eh := mate_eq f uh colh
  obtain ⟨ec,uc,colc⟩ := hit_of_full f (full u hu) c
  have mz : mate f u c = H.otherEnd u ec := mate_eq f uc colc
  have zc := H.otherEnd_incident u ec
  have uz : u ≠ H.otherEnd u ec := (H.otherEnd_ne uc).symm
  by_cases zU : lab (mate f u c) = none
  · have zU' : lab (H.otherEnd u ec) = none := by
      rw [← mz]
      exact zU
    obtain ⟨eh',zh,colh'⟩ := hit_of_full f (full _ zU') h
    have my : mate f (mate f u c) h = H.otherEnd (H.otherEnd u ec) eh' := by
      rw [mz]
      exact mate_eq f zh colh'
    have notOut : eh' ∉ H.outsideLarge lab a D (H.otherEnd u ec) := by
      intro out
      apply allowed
      rw [mz]
      unfold blocked
      rw [ite_eq_left zU']
      exact mem_image.mpr ⟨eh',out,colh'⟩
    have inLarge : ∃ l, lab (H.otherEnd (H.otherEnd u ec) eh') = some l ∧
        H.LargeLink lab a D (H.otherEnd u ec) l := by
      by_contra none
      exact notOut ((H.mem_outsideLarge lab).mpr ⟨zh,none⟩)
    obtain ⟨l,tagy,largez⟩ := inLarge
    have leafy := priv _ l zU' largez eh' ((H.mem_link lab).mpr ⟨zh,tagy⟩)
    have arm := long_arm f ch leafx xh uh colh uc zc colc uz zh
      (H.otherEnd_incident _ eh') colh' leafy
    have setEq : pathSet f lab u c h =
        {H.otherEnd u eh, u, H.otherEnd u ec, H.otherEnd (H.otherEnd u ec) eh'} := by
      unfold pathSet
      rw [ite_eq_left zU,mx,my,mz]
    have farEq : farEnd f lab u c h = H.otherEnd (H.otherEnd u ec) eh' := by
      unfold farEnd
      rw [ite_eq_left zU,my]
    refine ⟨uh,colh,tagx,leafx,?_,?_,?_⟩
    · rw [setEq,farEq]
      exact arm
    · rw [farEq,tagy]
      exact Option.some_ne_none l
    · intro w hw wU
      rw [setEq] at hw
      have cases : w = H.otherEnd u eh ∨ w = u ∨ w = H.otherEnd u ec ∨
          w = H.otherEnd (H.otherEnd u ec) eh' := by simpa using hw
      rcases cases with e1 | e2 | e3 | e4
      · rw [e1,tagx] at wU
        exact (Option.some_ne_none i wU).elim
      · exact Or.inl e2
      · right
        rw [mz]
        exact e3
      · rw [e4,tagy] at wU
        exact (Option.some_ne_none l wU).elim
  · have zU' : lab (H.otherEnd u ec) ≠ none := by
      rw [← mz]
      exact zU
    have absent : ¬ hit f (H.otherEnd u ec) h := by
      rintro ⟨e,he,col⟩
      apply allowed
      rw [mz]
      unfold blocked
      rw [ite_eq_right zU']
      exact mem_image.mpr ⟨e,H.mem_incidentEdges.mpr he,col⟩
    have arm := short_arm f ch leafx xh uh colh uc zc colc uz absent
    have setEq : pathSet f lab u c h = {H.otherEnd u eh, u, H.otherEnd u ec} := by
      unfold pathSet
      rw [ite_eq_right zU,mx,mz]
    have farEq : farEnd f lab u c h = H.otherEnd u ec := by
      unfold farEnd
      rw [ite_eq_right zU,mz]
    refine ⟨uh,colh,tagx,leafx,?_,?_,?_⟩
    · rw [setEq,farEq]
      exact arm
    · rw [farEq]
      exact zU'
    · intro w hw wU
      rw [setEq] at hw
      have cases : w = H.otherEnd u eh ∨ w = u ∨ w = H.otherEnd u ec := by simpa using hw
      rcases cases with e1 | e2 | e3
      · rw [e1,tagx] at wU
        exact (Option.some_ne_none i wU).elim
      · exact Or.inl e2
      · right
        rw [mz]
        exact e3

end Overfull.V64.Kempe

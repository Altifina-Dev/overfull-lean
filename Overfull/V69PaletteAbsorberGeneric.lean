import Overfull.V69PaletteAbsorberAssembly
import Overfull.V69PaletteAbsorberLift
import Overfull.V69PaletteAbsorberBudget
import Overfull.AbsorberPaper

/-! Applying the directed construction to either physical lift, with the
same order, degree and walk hypotheses in both cases. -/

namespace Overfull.V69.Palette.Absorber
open SimpleGraph Finset Circulation PhysicalPieces SwitchAssembly CirculationPieces
open scoped Classical

def HasCirculation (β : ℕ) := ∀ (V E : Type) [Fintype V] [Fintype E] (t h : E → V),
  (∀ e, t e ≠ h e) → ∃ D : Extension V E, D.Valid t h β

noncomputable def kappa (β d e : ℕ) := max 2 (2*(β:ℝ))*((d:ℝ)+Real.sqrt e)

noncomputable def maxDegree {V C : Type} [Fintype V] [Fintype C]
    [DecidableEq V] [DecidableEq C]
    (G : SimpleGraph V) (X : Finset (Resource G C)) :=
  univ.sup (fun z : V ⊕ C => (X.filter (fun a => z∈physical G a)).card)

theorem basic_scale {b : ℝ} {L m : ℕ} (bp : 0<b) (bcap : b≤1) (len : 3≤L)
    {κ : ℝ} (small : gamma b L^2*κ≤m) (kn : 0≤κ) : κ≤m ∧ κ≤b/4*m := by
  let γ := gamma b L
  have LR : (3:ℝ)≤L := by exact_mod_cast len
  have pos : 0<γ := by dsimp [γ,gamma]; positivity
  have prod : γ*b=100000*(L:ℝ)^3 := by dsimp [γ,gamma]; field_simp
  have prod4 : 4≤γ*b := by nlinarith [show 1≤(L:ℝ)^3 from one_le_pow₀ (by linarith)]
  have g : 1≤γ := by linarith [mul_le_mul_of_nonneg_left bcap pos.le]
  have gg : 4≤γ^2*b := by nlinarith only [prod4,mul_le_mul_of_nonneg_right g (mul_nonneg pos.le bp.le)]
  have S := mul_le_mul_of_nonneg_right (show 4≤γ^2*b from gg) kn
  have M := mul_le_mul_of_nonneg_left (show γ^2*κ≤m from small) bp.le
  have one : κ≤b/4*m := by nlinarith only [S,M]
  exact ⟨one.trans (by nlinarith [mul_le_mul_of_nonneg_right bcap (Nat.cast_nonneg m (α := ℝ))]),one⟩

variable {V C U E : Type} [Fintype V] [Fintype C] [Fintype U] [Fintype E]
variable [DecidableEq V] [DecidableEq C] (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → Finset C)

theorem from_lift (β : ℕ) (cir : HasCirculation β) (X : Finset (Resource G C))
    (nonempty : 0<X.card) (t h : E → U) (loop : ∀ a,t a≠h a) (mark : U ↪ Mark V C)
    (id : E ↪ Resource G C × Bool) (inside : ∀ a,(id a).1 ∈ X)
    (eq : ∀ a, s((mark (t a)).physical,(mark (h a)).physical)=physical G (id a).1)
    (valid : ∀ a, Step G P (mark (t a)) (mark (h a))) (A B : Finset V)
    (allowed : ∀ u, available A B univ (mark u))
    {l m gain missing : ℕ} {b η : ℝ} (hl : 1≤l) (bp : 0<b) (bcap : b≤1) (eta : η≤b/(100*(2*l+1)))
    (small : gamma b (2*l+1)^2 * kappa β (maxDegree G X) X.card ≤ m)
    (oldOrder : Fintype.card U ≤ 4*m)
    (gainB : b/4*m≤gain) (colorsB : b/4*m≤Fintype.card C) (miss : (missing:ℝ)≤2*η*m)
    (den : HostTrails.Density (host G P) (A.image Sum.inl) (B.image Sum.inl)
      ((univ : Finset C).image Sum.inr) gain missing)
    (rowMiss : ∀ v, (P v)ᶜ.card≤missing) (colMiss : ∀ c, (univ.filter (fun v => c∉P v)).card≤missing)
    (maxdeg : ∀ v,G.degree v≤m) (mpos : 0<m)
    (walks : ∀ a∈A, ∀ b'∈B, a ≠ b' → b/4*(m:ℝ)^(2*l) ≤ (G.finsetWalkLength (2*l+1) a b').card) :
    ∃ R : Set (Resource G C), ∃ blocked : Finset (Sym2 (V ⊕ C)),
      Disjoint R (X : Set _) ∧ (∀ a ∈ (X : Set _) ∪ R, physical G a ∈ blocked) ∧
      (∀ z, ((HostTrails.forbiddenNeighbors blocked z).card:ℝ) ≤
        2*gamma b (2*l+1)*kappa β (maxDegree G X) X.card) ∧
      Decomposable (triangleSupport G) (allowedTriangle G (fun v => P v)) R ∧
      ∀ Y ⊆ (X : Set _), PhysicalAbsorber.projects G t h mark Y →
        Decomposable (triangleSupport G) (allowedTriangle G (fun v => P v)) (R∪Y) := by
  classical
  let d₀ := maxDegree G X
  let κ := kappa β d₀ X.card
  have root : 1≤Real.sqrt (X.card:ℝ) := by
    have one : (1:ℝ) ≤ X.card := by exact_mod_cast nonempty
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg X.card (α := ℝ)),Real.sqrt_nonneg (X.card:ℝ)]
  have f1 : 2≤max 2 (2*(β:ℝ)) := le_max_left ..
  have f2 : 2*(β:ℝ)≤max 2 (2*(β:ℝ)) := le_max_right ..
  have K : 1≤κ ∧ (β:ℝ)≤κ ∧ (d₀:ℝ)≤κ := by
    have one : (1:ℝ)≤(d₀:ℝ)+Real.sqrt X.card := by linarith [Nat.cast_nonneg d₀ (α := ℝ)]
    have a := mul_le_mul_of_nonneg_left one (show 0≤max 2 (2*(β:ℝ)) by positivity)
    have c := mul_le_mul_of_nonneg_right f1 (show 0≤(d₀:ℝ)+Real.sqrt X.card by positivity)
    dsimp only [κ,kappa]
    refine ⟨?_,?_,?_⟩ <;> nlinarith only [a,c,f1,f2,one,root,Nat.cast_nonneg β (α := ℝ),Nat.cast_nonneg d₀ (α := ℝ)]
  let d := ⌊κ⌋₊
  obtain ⟨D,H⟩ := cir U E t h loop
  obtain ⟨arcs,degree⟩ := lift_degrees G t h mark id X inside eq loop
  have dc (z : V ⊕ C) : (X.filter (fun a => z∈physical G a)).card ≤ d₀ :=
    Finset.le_sup (f := fun z : V ⊕ C => (X.filter (fun a => z∈physical G a)).card) (mem_univ z)
  have scale := circulation_scale arcs (fun u => (degree u).trans (Nat.mul_le_mul_left 2 (dc _))) β
  have orderD : (Fintype.card D.W : ℝ) ≤ κ := H.size.trans scale
  have inc (z) : incident D z ≤ d := Nat.le_floor ((H.degrees z).trans scale)
  have fit := basic_scale bp bcap (show 3≤2*l+1 by omega) small (by linarith : 0≤κ)
  have Wm : Fintype.card D.W ≤ m := by exact_mod_cast orderD.trans fit.1
  have count : Fintype.card (U⊕D.W)≤5*m := by rw [Fintype.card_sum]; omega
  have colorCount : Fintype.card D.W≤(univ : Finset C).card := by
    rw [card_univ]; exact_mod_cast (orderD.trans fit.2).trans colorsB
  obtain ⟨new,inj,_⟩ := assign_colors (univ : Finset C) colorCount
  let marker : D.W ↪ C := ⟨new,inj⟩
  let F := X.image (physical G)
  have initial (z) : (HostTrails.forbiddenNeighbors F z).card≤d := by
    have bound : (Reserve.atVertex F z).card ≤ (X.filter (fun a => z∈physical G a)).card := by
      have sub : Reserve.atVertex F z ⊆ (X.filter (fun a => z∈physical G a)).image (physical G) := by
        intro a ha
        obtain ⟨u,hu,eq⟩ := mem_image.mp (mem_filter.mp ha).1
        exact mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,eq.symm ▸ (mem_filter.mp ha).2⟩,eq⟩
      exact (card_le_card sub).trans card_image_le
    exact (AbsorberPaper.neighbors_atVertex F z).trans (bound.trans ((dc z).trans (Nat.le_floor K.2.2)))
  obtain ⟨parameters⟩ := budget bp bcap hl eta K.1 (Nat.floor_le (by linarith : 0≤κ)) K.2.1 small
  have space := parameters.space.trans_le gainB
  have colors := (parameters.colors missing miss).trans_le colorsB
  have path := parameters.walks missing miss
  let q := parameters.q
  let k := 5*(2*l+2)+6
  let z := d+6*(2*d+(q+β))+k*(2*d+(q+β)+q)
  have lifted (a) (ha : a∈A) (b') (hb : b'∈B) (ne : a≠b') :
      ((2*l)*(k*(5*m*d)/q+2*(missing+z)+10+5*(2*l+2))+(2*l+1)*z+(2*l)*(2*l+1))*m^(2*l-1) <
      (G.finsetWalkLength (2*l+1) a b').card := by
    have split : (m:ℝ)^(2*l) = (m:ℝ)*(m:ℝ)^(2*l-1) := by
      nth_rw 1 [show 2*l=(2*l-1)+1 by omega]
      ring
    have H := mul_lt_mul_of_pos_right path (show 0<(m:ℝ)^(2*l-1) by positivity)
    have W := walks a ha b' hb ne
    rw [split] at W
    have mid : b/4*m*(m:ℝ)^(2*l-1) ≤ ((G.finsetWalkLength (2*l+1) a b').card:ℝ) := by
      simpa only [mul_assoc] using W
    exact_mod_cast H.trans_le mid
  obtain ⟨R,B',off,cover,cap,decomp,works⟩ := assemble G P H mark marker A B valid allowed (X:Set _) F
    (fun a ha => mem_image_of_mem _ ha) den inc initial count parameters.positive hl rowMiss colMiss maxdeg
    (by exact_mod_cast space) (by exact_mod_cast colors) lifted
  exact ⟨R,B',off,cover,fun z => (by exact_mod_cast cap z : _≤(_ : ℝ)).trans parameters.degree,decomp,works⟩

end Overfull.V69.Palette.Absorber

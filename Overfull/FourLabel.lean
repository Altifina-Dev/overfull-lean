import Overfull.CircuitReduction
import Overfull.ContractCircuit

/-! The four-label case of the November 25 elementary alternative,
`section_4_1_direct.tex`. Multiplicities and forbidden-part sizes
are unbounded. A parallel class is called a bank. -/

namespace Overfull.FourLabel

open Finset

abbrev L := Fin 4

/-- Each edge copy belongs to its undirected bank, with a forbidden part
at each endpoint. Parts at different labels have independent meanings. -/
structure Banks (E P : Type*) where
  bank : L → L → Finset E
  symm : ∀ x y, bank x y = bank y x
  diag : ∀ x, bank x x = ∅
  part : L → E → P

variable {E P : Type*} (G : Banks E P)

def mass (u v : L) : ℕ := (G.bank u v).card
def degree (u : L) := ∑ v, mass G u v

def Uniform (u v : L) : Prop := ∀ e ∈ G.bank u v, ∀ f ∈ G.bank u v, G.part u e = G.part u f
def Clean (u : L) : Prop := ∀ v, Uniform G u v

def Digon : Prop := ∃ u v e f, e ∈ G.bank u v ∧ f ∈ G.bank u v ∧
  G.part u e ≠ G.part u f ∧ G.part v e ≠ G.part v f

def Triangle : Prop := ∃ a b c : L, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
  ∃ e ∈ G.bank a b, ∃ f ∈ G.bank b c, ∃ g ∈ G.bank c a,
    G.part a e ≠ G.part a g ∧ G.part b e ≠ G.part b f ∧ G.part c f ≠ G.part c g

def Corner (v a b : L) : Prop :=
  ∃ p : P, (∀ e ∈ G.bank v a, G.part v e = p) ∧ (∀ e ∈ G.bank v b, G.part v e = p)

noncomputable def partMass (v u : L) (p : P) : ℕ := by
  classical exact ((G.bank v u).filter (fun e => G.part v e = p)).card

def LocalBound : Prop := ∀ v p, 2 * (∑ u, partMass G v u p) ≤ degree G v

/-- Consequence of strictness at the foreign singleton cuts: a nonempty
bank constant at its far endpoint occupies less than half the tested
label's degree. -/
def ForeignStrict : Prop := ∀ v u, (G.bank v u).Nonempty → Uniform G u v →
  2 * mass G v u < degree G v

private theorem limited {u v : L} (no : ¬Digon G) :
    Uniform G u v ∨ Uniform G v u := by
  let D := ↥(G.bank u v)
  have either (a b : D) : G.part u a.val = G.part u b.val ∨ G.part v a.val = G.part v b.val := by
    by_cases h : G.part u a.val = G.part u b.val
    · exact Or.inl h
    · exact Or.inr (by
        by_contra h'
        exact no ⟨u,v,a.val,b.val,a.property,b.property,h,h'⟩)
  rcases CircuitReduction.constant_at_one_end (fun a : D => G.part u a.val)
      (fun a : D => G.part v a.val) either with hl | hr
  · exact Or.inl (fun e he f hf => hl ⟨e,he⟩ ⟨f,hf⟩)
  · apply Or.inr
    intro e he f hf
    rw [← G.symm u v] at he hf
    exact hr ⟨e,he⟩ ⟨f,hf⟩

private theorem mass_of_part {v u : L} {p : P} (h : ∀ e ∈ G.bank v u, G.part v e = p) :
    partMass G v u p = mass G v u := by
  classical
  simp [partMass,mass,filter_eq_self.mpr h]

private theorem each_half (no : ¬ Digon G) (localBound : LocalBound G) (foreign : ForeignStrict G)
    (v u : L) : 2 * mass G v u ≤ degree G v := by
  classical
  by_cases h : (G.bank v u).Nonempty
  · rcases limited G no (u := v) (v := u) with own | far
    · obtain ⟨a, ha⟩ := h
      have eq := mass_of_part G (p := G.part v a) (fun e he => own e he a ha)
      have le := single_le_sum (f := fun x => partMass G v x (G.part v a))
        (fun _ _ => Nat.zero_le _) (mem_univ u)
      have bound := localBound v (G.part v a)
      omega
    · exact (foreign v u h far).le
  · simp [mass,not_nonempty_iff_eq_empty.mp h]

private def Four (v a b c : L) : Prop :=
  v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

private theorem order_all : ∀ v a b c : L, Four v a b c → ∀ u, u = v ∨ u = a ∨ u = b ∨ u = c := by
  unfold Four
  decide

private theorem fourth : ∀ v a b : L, v ≠ a → v ≠ b → a ≠ b → ∃ c, Four v a b c := by
  unfold Four
  decide

private theorem row (v a b c : L) (h : Four v a b c) :
    degree G v = mass G v a + mass G v b + mass G v c := by
  classical
  have all : ({v,a,b,c} : Finset L) = univ := by
    apply eq_univ_of_forall
    intro u
    simpa only [mem_insert,mem_singleton] using order_all v a b c h u
  unfold degree
  rw [← all]
  rcases h with ⟨va,vb,vc,ab,ac,bc⟩
  simp [va,vb,vc,ab,ac,bc,mass,G.diag,Nat.add_assoc]

private theorem corner_sums (v a b : L) (ab : a ≠ b) (localBound : LocalBound G)
    (corner : Corner G v a b) : 2 * (mass G v a + mass G v b) ≤ degree G v := by
  classical
  obtain ⟨p,ha,hb⟩ := corner
  have le : (∑ u ∈ ({a,b} : Finset L), partMass G v u p) ≤ ∑ u, partMass G v u p :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  simp only [sum_pair ab, mass_of_part G ha, mass_of_part G hb] at le
  have last := localBound v p
  omega

private theorem forced (no : ¬Digon G) (foreign : ForeignStrict G) {v u : L}
    (positive : 0 < mass G v u) (half : degree G v ≤ 2 * mass G v u) :
    Uniform G v u ∧ ¬Uniform G u v := by
  have bad : ¬Uniform G u v := fun h => (Nat.not_lt_of_ge half)
    (foreign v u (card_pos.mp positive) h)
  exact ⟨(limited G no).resolve_right bad,bad⟩

private theorem missing_forces (no : ¬Digon G) (localBound : LocalBound G)
    (foreign : ForeignStrict G) {v a b : L} (av : a ≠ v) (bv : b ≠ v) (ab : a ≠ b)
    (positive : 0 < mass G v a) (missing : mass G v b = 0) :
    Uniform G v a ∧ ¬Uniform G a v := by
  obtain ⟨c,h⟩ := fourth v a b av.symm bv.symm ab
  have sumRow := row G v a b c h
  have limit := each_half G no localBound foreign v c
  exact forced G no foreign positive (by omega)

private theorem corner_clean (no : ¬Digon G) (loc : LocalBound G) (foreign : ForeignStrict G)
    {v a b c : L} (four : Four v a b c) (ha : 0 < mass G v a) (hb : 0 < mass G v b)
    (corner : Corner G v a b) : Clean G v ∧ ¬ Clean G c ∧ 0 < mass G v c := by
  have sumRow := row G v a b c four
  have bound := corner_sums G v a b four.2.2.2.1 loc corner
  have positive : 0 < mass G v c := by omega
  obtain ⟨cv,vc⟩ := forced G no foreign positive (by omega)
  refine ⟨?_,fun h => vc (h v),positive⟩
  intro u
  obtain ⟨p,ownA,ownB⟩ := corner
  rcases order_all v a b c four u with rfl | rfl | rfl | rfl
  · simp [Uniform,G.diag]
  · exact fun e he f hf => (ownA e he).trans (ownA f hf).symm
  · exact fun e he f hf => (ownB e he).trans (ownB f hf).symm
  · exact cv

private theorem cross_corner {X Y : Finset E} {v : L} (nx : X.Nonempty) (ny : Y.Nonempty)
    (equal : ∀ a : X, ∀ b : Y, G.part v a.val = G.part v b.val) :
    ∃ p, (∀ a ∈ X, G.part v a = p) ∧ (∀ b ∈ Y, G.part v b = p) := by
  obtain ⟨x,hx⟩ := nx
  obtain ⟨y,hy⟩ := ny
  exact ⟨G.part v x,fun z hz => (equal ⟨z,hz⟩ ⟨y,hy⟩).trans (equal ⟨x,hx⟩ ⟨y,hy⟩).symm,
    fun z hz => (equal ⟨x,hx⟩ ⟨z,hz⟩).symm⟩

private theorem triangle_block (nd : ¬ Digon G) (nt : ¬ Triangle G) {a b c : L}
    (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) (x : 0 < mass G a b)
    (y : 0 < mass G b c) (z : 0 < mass G c a) :
    Corner G a b c ∨ Corner G b c a ∨ Corner G c a b := by
  classical
  have either (i j : L) (e f : G.bank i j) :
      G.part i e.val = G.part i f.val ∨ G.part j e.val = G.part j f.val := by
    by_cases h : G.part i e.val = G.part i f.val
    · exact Or.inl h
    · apply Or.inr
      by_contra n
      exact nd ⟨i,j,e.val,f.val,e.property,f.property,h,n⟩
  let A := ↥(G.bank a b)
  let B := ↥(G.bank b c)
  let C := ↥(G.bank c a)
  have t := CircuitReduction.triangle_iff (fun e : A => G.part a e.val)
    (fun e : A => G.part b e.val) (fun f : B => G.part b f.val) (fun f : B => G.part c f.val)
    (fun g : C => G.part c g.val) (fun g : C => G.part a g.val) (either a b) (either b c) (either c a)
  have h := mt t.mpr (fun ⟨e,f,g,na,nb,nc⟩ =>
    nt ⟨a,b,c,ab,bc,ca,e.val,e.property,f.val,f.property,g.val,g.property,na,nb,nc⟩)
  by_cases ha : CircuitReduction.Blocked (fun e : A => G.part a e.val) (fun g : C => G.part a g.val)
  · apply Or.inl
    obtain ⟨p,h₁,h₂⟩ := cross_corner G (card_pos.mp x) (card_pos.mp z) ha
    exact ⟨p,h₁,G.symm c a ▸ h₂⟩
  by_cases hb : CircuitReduction.Blocked (fun e : A => G.part b e.val) (fun f : B => G.part b f.val)
  · apply Or.inr ∘ Or.inl
    obtain ⟨p,h₁,h₂⟩ := cross_corner G (card_pos.mp x) (card_pos.mp y) hb
    exact ⟨p,h₂,G.symm a b ▸ h₁⟩
  have hc : CircuitReduction.Blocked (fun f : B => G.part c f.val) (fun g : C => G.part c g.val) := by
    by_contra bad
    exact h ⟨ha,hb,bad⟩
  obtain ⟨p,h₁,h₂⟩ := cross_corner G (card_pos.mp y) (card_pos.mp z) hc
  exact Or.inr (Or.inr ⟨p,h₂,G.symm b c ▸ h₁⟩)

private abbrev EdgeMask := Bool × Bool × Bool × Bool × Bool × Bool
private abbrev Mask := Bool × Bool × Bool × Bool
private def mat (m : EdgeMask) (i j : L) : Bool := match i.val,j.val with
  | 0,1 | 1,0 => m.1
  | 0,2 | 2,0 => m.2.1
  | 0,3 | 3,0 => m.2.2.1
  | 1,2 | 2,1 => m.2.2.2.1
  | 1,3 | 3,1 => m.2.2.2.2.1
  | 2,3 | 3,2 => m.2.2.2.2.2
  | _,_ => false
private def bits (m : Mask) (i : L) : Bool := match i.val with
  | 0 => m.1
  | 1 => m.2.1
  | 2 => m.2.2.1
  | _ => m.2.2.2
private def full (g : L → L → Bool) (v : L) : Prop := ∀ u, u ≠ v → g v u = true

private instance (g : L → L → Bool) (v : L) : Decidable (full g v) := by
  unfold full
  infer_instance

private def Rules (g : L → L → Bool) (cl : L → Bool) : Prop :=
  (∃ i j, g i j = true) ∧
  (∀ i j, g i j = true → ∃ k ≠ j, g i k = true) ∧
  (∀ i j, g i j = true → ¬full g i → cl i = true ∧ cl j = false) ∧
  (∀ i, let a := i+1; let b := i+2; let c := i+3
    g a b = true → g b c = true → g c a = true → cl i = false ∧
      ((cl a = true ∧ full g a) ∨ (cl b = true ∧ full g b) ∨ (cl c = true ∧ full g c)))

private instance (g : L → L → Bool) (cl : L → Bool) : Decidable (Rules g cl) := by
  unfold Rules
  dsimp only
  exact @instDecidableAnd _ _ (by infer_instance) <|
    @instDecidableAnd _ _ (by infer_instance) <| @instDecidableAnd _ _ (by infer_instance) (by infer_instance)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem support_table : ∀ (m : EdgeMask) (c : Mask), ¬Rules (mat m) (bits c) := by
  decide

private theorem support_impossible (g : L → L → Bool) (cl : L → Bool)
    (diag : ∀ v, g v v = false) (symm : ∀ u v, g u v = g v u) : ¬Rules g cl := by
  let m : EdgeMask := (g 0 1,g 0 2,g 0 3,g 1 2,g 1 3,g 2 3)
  let c : Mask := (cl 0,cl 1,cl 2,cl 3)
  have hm : mat m = g := by
    funext u v
    fin_cases u <;> fin_cases v <;> first | rfl | exact (diag _).symm | exact symm _ _
  have hc : bits c = cl := by funext i; fin_cases i <;> rfl
  simpa only [hm,hc] using support_table m c

private theorem full_at_corner {v a b c : L} (h : Four v a b c)
    (ha : 0 < mass G v a) (hb : 0 < mass G v b) (hc : 0 < mass G v c) :
    full (fun x y => decide (0 < mass G x y)) v := by
  intro u ne
  rcases order_all v a b c h u with rfl | rfl | rfl | rfl
  · exact (ne rfl).elim
  · exact decide_eq_true ha
  · exact decide_eq_true hb
  · exact decide_eq_true hc

/-- A nonempty system on four labels satisfying its own singleton bounds
and strict foreign singleton bounds has an actual compatible digon or
triangle. This holds with isolated labels and arbitrary bank sizes. -/
theorem short_circuit (existsBank : ∃ u v, 0 < mass G u v)
    (loc : LocalBound G) (foreign : ForeignStrict G) : Digon G ∨ Triangle G := by
  classical
  by_contra neither
  obtain ⟨nd,nt⟩ := not_or.mp neither
  let g (v u : L) := decide (0 < mass G v u)
  let cl (v : L) := decide (Clean G v)
  have diag (v : L) : g v v = false := by simp [g,mass,G.diag]
  have symm (u v : L) : g u v = g v u :=
    congrArg (fun b : Finset E => decide (0 < b.card)) (G.symm u v)
  apply support_impossible g cl diag symm
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨u,v,h⟩ := existsBank
    exact ⟨u,v,decide_eq_true h⟩
  · intro u v adj
    have ha : 0 < mass G u v := of_decide_eq_true adj
    by_contra none
    have others (j : L) (ne : j ≠ v) : mass G u j = 0 := by
      by_contra h
      exact none ⟨j,ne,decide_eq_true (Nat.pos_of_ne_zero h)⟩
    have rowSum : degree G u = mass G u v := by
      apply sum_eq_single v
      · exact fun j _ hj => others j hj
      · simp
    have bound := each_half G nd loc foreign u v
    omega
  · intro v u adj missing
    obtain ⟨b,bv,absent⟩ : ∃ b, b ≠ v ∧ mass G v b = 0 := by
      simpa [full,g,Nat.not_lt] using missing
    have clean (a : L) : Uniform G v a := by
      by_cases ha : 0 < mass G v a
      · have av : a ≠ v := by rintro rfl; simp [mass,G.diag] at ha
        have ab : a ≠ b := by rintro rfl; omega
        exact (missing_forces G nd loc foreign av bv ab ha absent).1
      · have empty : G.bank v a = ∅ := card_eq_zero.mp (Nat.eq_zero_of_not_pos ha)
        simp [Uniform,empty]
    have pos : 0 < mass G v u := of_decide_eq_true adj
    have uv : u ≠ v := by rintro rfl; rw [diag] at adj; contradiction
    have ub : u ≠ b := by rintro rfl; omega
    have dirty := (missing_forces G nd loc foreign uv bv ub pos absent).2
    exact ⟨decide_eq_true clean,decide_eq_false fun h => dirty (h v)⟩
  · intro i
    dsimp only
    let a := i+1; let b := i+2; let c := i+3
    have orders : ∀ j : L, Four (j+1) (j+2) (j+3) j ∧ Four (j+2) (j+3) (j+1) j ∧
        Four (j+3) (j+1) (j+2) j := by unfold Four; decide
    obtain ⟨oa,ob,oc⟩ := orders i
    have corner (v x y : L) (fr : Four v x y i) (hx : 0 < mass G v x) (hy : 0 < mass G v y)
        (blocked : Corner G v x y) : cl i = false ∧ cl v = true ∧ full g v := by
      obtain ⟨own,dirty,bank⟩ := corner_clean G nd loc foreign fr hx hy blocked
      exact ⟨decide_eq_false dirty,decide_eq_true own,full_at_corner G fr hx hy bank⟩
    intro x y z
    have ex : 0 < mass G a b := of_decide_eq_true x
    have ey : 0 < mass G b c := of_decide_eq_true y
    have ez : 0 < mass G c a := of_decide_eq_true z
    have rev (u v : L) : mass G u v = mass G v u := congrArg Finset.card (G.symm u v)
    rcases triangle_block G nd nt oa.1 ob.1 oc.1 ex ey ez with p | p | p
    · have h := corner a b c oa ex (rev c a ▸ ez) p
      exact ⟨h.1,Or.inl h.2⟩
    · have h := corner b c a ob ey (rev a b ▸ ex) p
      exact ⟨h.1,Or.inr (Or.inl h.2)⟩
    · have h := corner c a b oc ez (rev b c ▸ ey) p
      exact ⟨h.1,Or.inr (Or.inr h.2)⟩

open ContractCircuit

def joins (A : System L P E) (e : E) (v u : L) : Prop :=
  ((A.left e).1 = v ∧ (A.right e).1 = u) ∨ ((A.left e).1 = u ∧ (A.right e).1 = v)

def partAt (A : System L P E) (v : L) (e : E) : P :=
  if (A.left e).1 = v then (A.left e).2 else (A.right e).2

noncomputable def actual (A : System L P E) (es : Finset E) : Banks E P := by
  classical
  exact { bank := fun v u => es.filter (fun e => v ≠ u ∧ joins A e v u)
          symm := fun v u => by
            apply filter_congr
            intro e _
            unfold joins
            rw [ne_comm,or_comm]
          diag := fun v => by simp
          part := partAt A }

private theorem mem_bank (A : System L P E) (es : Finset E) (v u : L) (e : E) :
    e ∈ (actual A es).bank v u ↔ e ∈ es ∧ v ≠ u ∧ joins A e v u := by
  classical exact mem_filter

private theorem oriented (A : System L P E) (es : Finset E) {v u : L} {e : E}
    (h : e ∈ (actual A es).bank v u) :
    Route A (v,partAt A v e) (u,partAt A u e) {e} 0 := by
  obtain ⟨_,ne,⟨hl,hr⟩ | ⟨hl,hr⟩⟩ := (mem_bank A es v u e).mp h
  · have left : (v,partAt A v e) = A.left e := Prod.ext hl.symm (by simp [partAt,hl])
    have right : (u,partAt A u e) = A.right e := Prod.ext hr.symm (by simp [partAt,hl,ne])
    rw [left,right]
    exact .forward _
  · have left : (u,partAt A u e) = A.left e := Prod.ext hl.symm (by simp [partAt,hl])
    have right : (v,partAt A v e) = A.right e := Prod.ext hr.symm (by simp [partAt,hl,ne.symm])
    rw [left,right]
    exact .backward _

private theorem short_native (A : System L P E) (es : Finset E)
    (h : Digon (actual A es) ∨ Triangle (actual A es)) :
    ∃ c : Circuit A, 0 < c.edges.card ∧ c.edges.card ≤ 3 ∧ ∀ e ∈ c.edges, e ∈ es := by
  classical
  rcases h with ⟨v,u,e,f,he,hf,hv,hu⟩ | ⟨a,b,c,ab,bc,ca,e,he,f,hf,g,hg,ha,hb,hc⟩
  · have ne := ((mem_bank A es v u e).mp he).2.1
    have distinct : e ≠ f := by rintro rfl; exact hv rfl
    have walk := Route.join (oriented A es he) (oriented A es hf).reverse rfl hu
    let C : Circuit A := { start := (v,partAt A v e), finish := (v,partAt A v f)
                           edges := {e}+{f}, interior := 0+{u}+0, walk := walk
                           closed := rfl, allowed := hv.symm, simple := by simp [ne]
                           distinctEdges := by simp [Multiset.singleton_add,distinct] }
    refine ⟨C,by simp [C],by simp [C],?_⟩
    intro x hx
    have eq : x = e ∨ x = f := by simpa [C] using hx
    rcases eq with rfl | rfl
    · exact ((mem_bank A es v u _).mp he).1
    · exact ((mem_bank A es v u _).mp hf).1
  · have ef : e ≠ f := by rintro rfl; exact hb rfl
    have fg : f ≠ g := by rintro rfl; exact hc rfl
    have eg : e ≠ g := by rintro rfl; exact ha rfl
    have walk := Route.join (Route.join (oriented A es he) (oriented A es hf) rfl hb)
      (oriented A es hg) rfl hc
    let C : Circuit A := { start := (a,partAt A a e), finish := (a,partAt A a g)
                           edges := {e}+{f}+{g}, interior := (0+{b}+0)+{c}+0, walk := walk
                           closed := rfl, allowed := ha.symm
                           simple := by simp [Multiset.singleton_add,ab,ca.symm,bc]
                           distinctEdges := by
                             simp [Multiset.singleton_add,ef,fg,eg] }
    refine ⟨C,by simp [C],by simp [C],?_⟩
    intro x hx
    have eq : x = e ∨ x = f ∨ x = g := by simpa [C] using hx
    rcases eq with rfl | rfl | rfl
    · exact ((mem_bank A es a b _).mp he).1
    · exact ((mem_bank A es b c _).mp hf).1
    · exact ((mem_bank A es c a _).mp hg).1

def incident (A : System L P E) (v : L) (e : E) : Prop :=
  (A.left e).1 = v ∨ (A.right e).1 = v

private instance (A : System L P E) (v : L) : DecidablePred (incident A v) := by
  intro e; unfold incident; infer_instance

private theorem bank_count (A : System L P E) (es : Finset E)
    (loopless : ∀ e ∈ es, (A.left e).1 ≠ (A.right e).1) (v : L)
    (test : E → Prop) [DecidablePred test] :
    (∑ u, (((actual A es).bank v u).filter test).card) =
      (es.filter (fun e => incident A v e ∧ test e)).card := by
  classical
  let B (u : L) := ((actual A es).bank v u).filter test
  have apart : ((univ : Finset L) : Set L).PairwiseDisjoint B := by
    intro u _ w _ uw
    apply disjoint_left.mpr
    intro e he hf
    have left := ((mem_bank A es v u e).mp (mem_filter.mp he).1).2
    have right := ((mem_bank A es v w e).mp (mem_filter.mp hf).1).2
    unfold joins at left right
    grind
  have all : univ.biUnion B = es.filter (fun e => incident A v e ∧ test e) := by
    ext e
    constructor
    · intro he
      obtain ⟨u,_,member⟩ := mem_biUnion.mp he
      obtain ⟨bank,sel⟩ := mem_filter.mp member
      obtain ⟨active,_,pair⟩ := (mem_bank A es v u e).mp bank
      exact mem_filter.mpr ⟨active,pair.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2),sel⟩
    · intro he
      obtain ⟨active,h,sel⟩ := mem_filter.mp he
      have ne := loopless e active
      rcases h with h | h
      · apply mem_biUnion.mpr
        refine ⟨(A.right e).1,mem_univ _,mem_filter.mpr ⟨(mem_bank A es _ _ e).mpr
          ⟨active,h ▸ ne,Or.inl ⟨h,rfl⟩⟩,sel⟩⟩
      · apply mem_biUnion.mpr
        refine ⟨(A.left e).1,mem_univ _,mem_filter.mpr ⟨(mem_bank A es _ _ e).mpr
          ⟨active,h ▸ ne.symm,Or.inr ⟨rfl,h⟩⟩,sel⟩⟩
  exact (card_biUnion apart).symm.trans (congrArg Finset.card all)

private theorem degree_card (A : System L P E) (es : Finset E)
    (loopless : ∀ e ∈ es, (A.left e).1 ≠ (A.right e).1) (v : L) :
    degree (actual A es) v = (es.filter (incident A v)).card := by
  simpa [degree,mass] using bank_count A es loopless v (fun _ => True)

/-- The actual singleton-cut slack expressed as a count of its edge
copies and the copies in the tested forbidden part. -/
theorem singleton_slack (A : System L P E) (es : Finset E)
    (loopless : ∀ e ∈ es, (A.left e).1 ≠ (A.right e).1) (v : L) (mark : E → Bool) :
    slack A es.val (atLabel v) mark = ((es.filter (incident A v)).card : ℤ) -
      2 * (es.filter (fun e => incident A v e ∧ mark e = true)).card := by
  classical
  change (∑ e ∈ es, score (atLabel v (A.left e).1) (atLabel v (A.right e).1) (mark e)) = _
  calc
    _ = ∑ e ∈ es, ((if incident A v e then 1 else 0 : ℤ) -
          2 * (if incident A v e ∧ mark e = true then 1 else 0 : ℤ)) := by
      apply sum_congr rfl
      intro e he
      have ne := loopless e he
      by_cases l : (A.left e).1 = v <;> by_cases r : (A.right e).1 = v
      · exact (ne (l.trans r.symm)).elim
      all_goals cases mark e <;> simp [score,atLabel,incident,l,r]
    _ = _ := by rw [sum_sub_distrib, ← mul_sum]; simp

private theorem marked_at (A : System L P E) (v : L) (p : P) (e : E)
    (ne : (A.left e).1 ≠ (A.right e).1) (hit : incident A v e) :
    portMark A (v,p) e = true ↔ partAt A v e = p := by
  classical
  rcases hit with l | r
  · have nr : (A.right e).1 ≠ v := fun h => ne (l.trans h.symm)
    simp [portMark,partAt,Prod.ext_iff,l,nr]
  · have nl : (A.left e).1 ≠ v := fun h => ne (h.trans r.symm)
    simp [portMark,partAt,Prod.ext_iff,nl,r]

private theorem actual_local_bound (A : System L P E) (es : Finset E)
    (loopless : ∀ e ∈ es, (A.left e).1 ≠ (A.right e).1) (adm : Admissible A es.val) :
    LocalBound (actual A es) := by
  classical
  intro v p
  have eq : (es.filter (fun e => incident A v e ∧ partAt A v e = p)) =
      es.filter (fun e => incident A v e ∧ portMark A (v,p) e = true) := by
    apply filter_congr
    intro e he
    exact and_congr_right fun h => (marked_at A v p e (loopless e he) h).symm
  have h := adm (atLabel v) (v,p)
  rw [singleton_slack A es loopless] at h
  rw [degree_card A es loopless]
  change 2 * (∑ u, (((actual A es).bank v u).filter (fun e => partAt A v e = p)).card) ≤ _
  rw [bank_count A es loopless,eq]
  omega

private theorem actual_foreign (A : System L P E) (es : Finset E)
    (loopless : ∀ e ∈ es, (A.left e).1 ≠ (A.right e).1)
    (strict : ∀ v u p, ((actual A es).bank v u).Nonempty →
      0 < slack A es.val (atLabel v) (portMark A (u,p))) : ForeignStrict (actual A es) := by
  classical
  intro v u occupied uniform
  obtain ⟨e,he⟩ := occupied
  let p := partAt A u e
  have hpos := strict v u p ⟨e,he⟩
  rw [singleton_slack A es loopless] at hpos
  have sub : (actual A es).bank v u ⊆ es.filter (fun f => incident A v f ∧ portMark A (u,p) f = true) := by
    intro f hf
    obtain ⟨active,_,joins'⟩ := (mem_bank A es v u f).mp hf
    have huv : (actual A es).bank v u = (actual A es).bank u v := (actual A es).symm v u
    have pc : partAt A u f = p := uniform f (huv ▸ hf) e (huv ▸ he)
    have iv : incident A v f := joins'.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
    have iu : incident A u f := joins'.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)
    exact mem_filter.mpr ⟨active,iv,(marked_at A u p f (loopless f active) iu).mpr pc⟩
  have le := card_le_card sub
  rw [degree_card A es loopless]
  unfold mass
  omega

/-- Given an actual admissible four-label edge inventory, strictness at
foreign singleton cuts forces a concrete simple compatible short circuit
using its own edge identities and forbidden end parts. -/
theorem short_of_strict (A : System L P E) (es : Finset E) (nonempty : es.Nonempty)
    (loopless : ∀ e ∈ es, (A.left e).1 ≠ (A.right e).1) (adm : Admissible A es.val)
    (strict : ∀ v u p, ((actual A es).bank v u).Nonempty →
      0 < slack A es.val (atLabel v) (portMark A (u,p))) :
    ∃ c : Circuit A, 0 < c.edges.card ∧ c.edges.card ≤ 3 ∧ ∀ e ∈ c.edges, e ∈ es := by
  obtain ⟨e,he⟩ := nonempty
  apply short_native A es
  apply short_circuit (actual A es) _ (actual_local_bound A es loopless adm) (actual_foreign A es loopless strict)
  refine ⟨(A.left e).1,(A.right e).1,card_pos.mpr ⟨e,?_⟩⟩
  exact (mem_bank A es _ _ e).mpr ⟨he,loopless e he,Or.inl ⟨rfl,rfl⟩⟩

section Removal

variable {V : Type*}

private theorem slack_cons' (A : System V P E) (e : E) (es : Multiset E) (s : V → Bool)
    (m : E → Bool) : slack A (e ::ₘ es) s m =
      score (s (A.left e).1) (s (A.right e).1) (m e) + slack A es s m := by simp [slack]

private theorem slack_add' (A : System V P E) (es fs : Multiset E) (s : V → Bool) (m : E → Bool) :
    slack A (es+fs) s m = slack A es s m + slack A fs s m := by simp [slack]

private theorem cut_bounds (A : System V P E) (es : Multiset E) (s : V → Bool) (m : E → Bool) :
    slack A es s m ≤ slack A es s (fun _ => false) ∧ 0 ≤ slack A es s (fun _ => false) ∧
      slack A es s (fun _ => false) ≤ (es.card : ℤ) := by
  have per : ∀ x y b, score x y b ≤ score x y false ∧ 0 ≤ score x y false ∧
      score x y false ≤ 1 := by decide
  induction es using Multiset.induction_on with
  | empty => simp [slack]
  | cons e es ih =>
    have one := per (s (A.left e).1) (s (A.right e).1) (m e)
    simp only [slack_cons',Multiset.card_cons,Nat.cast_add,Nat.cast_one]
    omega

private theorem marked_parity (A : System V P E) (es : Multiset E) (s : V → Bool) (m : E → Bool)
    (even : Even (slack A es s (fun _ => false))) : Even (slack A es s m) := by
  have eq : Even (slack A es s m - slack A es s (fun _ => false)) := by
    clear even
    induction es using Multiset.induction_on with
    | empty => exact ⟨0, by simp [slack]⟩
    | cons e es ih =>
      have single : ∀ a b c, Even (score a b c - score a b false) := by
        rintro (_|_) (_|_) (_|_) <;> first | exact ⟨0,rfl⟩ | exact ⟨-1,rfl⟩
      obtain ⟨k,hk⟩ := single (s (A.left e).1) (s (A.right e).1) (m e)
      obtain ⟨j,hj⟩ := ih
      refine ⟨k+j,?_⟩
      rw [slack_cons',slack_cons']; omega
  obtain ⟨k,hk⟩ := eq
  obtain ⟨j,hj⟩ := even
  exact ⟨k+j,by omega⟩

private theorem route_parity (A : System V P E) (s : V → Bool) {a b : Port V P}
    {es : Multiset E} {vs : Multiset V} (r : Route A a b es vs) :
    Even (slack A es s (fun _ => false) - score (s a.1) (s b.1) false) := by
  have symm : ∀ a b, score a b false = score b a false := by decide
  have join : ∀ a b c, Even (score a b false + score b c false - score a c false) := by
    rintro (_|_) (_|_) (_|_) <;> first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩
  induction r with
  | forward e => exact ⟨0,by simp [slack]⟩
  | backward e => exact ⟨0,by simp [slack,symm (s (A.left e).1) (s (A.right e).1)]⟩
  | @join a b c d es fs ks js _ _ same _ h₁ h₂ =>
    obtain ⟨k,hk⟩ := join (s a.1) (s b.1) (s d.1)
    obtain ⟨j,hj⟩ := h₁
    obtain ⟨i,hi⟩ := h₂
    rw [← same] at hi
    refine ⟨k+j+i,?_⟩
    rw [slack_add']; omega

theorem circuit_even (A : System V P E) (c : Circuit A) : EvenCuts A c.edges := by
  intro s
  simpa [c.closed,score] using route_parity A s c.walk

private noncomputable def portCount (A : System V P E) (es : Multiset E) (p : Port V P) : ℕ := by
  classical exact (es.map (fun e => (if A.left e = p then 1 else 0) + (if A.right e = p then 1 else 0))).sum

private theorem count_route [DecidableEq V] [DecidableEq P] (A : System V P E) (p : Port V P)
    {a b : Port V P} {es : Multiset E} {vs : Multiset V} (r : Route A a b es vs) :
    portCount A es p ≤ vs.count p.1 + (if a = p then 1 else 0) + (if b = p then 1 else 0) := by
  have joint (b c : Port V P) (same : b.1 = c.1) (different : b.2 ≠ c.2) :
      (if b = p then 1 else 0) + (if c = p then 1 else 0) ≤ (if p.1 = b.1 then 1 else 0 : ℕ) := by
    by_cases h : b = p
    · subst p
      have ne : c ≠ b := fun e => different (congrArg Prod.snd e.symm)
      simp [ne]
    · by_cases k : c = p
      · subst p; simp [h,same]
      · simp [h,k]
  induction r with
  | forward e =>
    by_cases hl : A.left e = p <;> by_cases hr : A.right e = p <;> simp [portCount,hl,hr]
  | backward e =>
    by_cases hl : A.left e = p <;> by_cases hr : A.right e = p <;> simp [portCount,hl,hr]
  | join _ _ same different h₁ h₂ =>
    have hj := joint _ _ same different
    rw [show ∀ s t, portCount A (s+t) p = portCount A s p + portCount A t p by
      intro _ _; simp [portCount]]
    simp only [Multiset.count_add,Multiset.count_singleton]
    omega

private theorem count_circuit (A : System V P E) (c : Circuit A) (p : Port V P) : portCount A c.edges p ≤ 1 := by
  classical
  have h := count_route A p c.walk
  have unique := Multiset.nodup_iff_count_le_one.mp c.simple p.1
  rw [Multiset.count_cons] at unique
  have emptyAt (lab : c.start.1 = p.1) : c.interior.count p.1 = 0 :=
    Multiset.count_eq_zero.mpr (lab ▸ (Multiset.nodup_cons.mp c.simple).1)
  by_cases a : c.start = p <;> by_cases b : c.finish = p
  · exact (c.allowed (congrArg Prod.snd (b.trans a.symm))).elim
  · simpa [a,b,emptyAt (congrArg Prod.fst a)] using h
  · simpa [a,b,emptyAt (c.closed.symm.trans (congrArg Prod.fst b))] using h
  · simp [a,b] at h
    split at unique <;> omega

/-- Whenever a part occupies exactly half of its vertex degree, all the
other incidences there have the same part. -/
def Complemented (A : System V P E) (es : Multiset E) : Prop :=
  ∀ p, slack A es (atLabel p.1) (portMark A p) = 0 → ∃ q : Port V P, ∀ e ∈ es,
    ((A.left e).1 = p.1 → A.left e ≠ p → A.left e = q) ∧
    ((A.right e).1 = p.1 → A.right e ≠ p → A.right e = q)

def TrivialCut (s : V → Bool) : Prop := s = (fun _ => false) ∨ s = (fun _ => true)
def OwnStar (s : V → Bool) (v : V) : Prop := s = atLabel v ∨ s = (fun x => !atLabel v x)

def TightStars (A : System V P E) (es : Multiset E) : Prop := ∀ s p,
  slack A es s (portMark A p) = 0 → TrivialCut s ∨ OwnStar s p.1

private theorem flip_slack (A : System V P E) (es : Multiset E) (s : V → Bool) (m : E → Bool) :
    slack A es (fun v => !s v) m = slack A es s m := by
  have eq : ∀ a b c, score (!a) (!b) c = score a b c := by decide
  simp only [slack,eq]

private theorem tight_contribution (A : System V P E) (p q : Port V P) (es : Multiset E)
    (cover : ∀ e ∈ es,
      ((A.left e).1 = p.1 → A.left e ≠ p → A.left e = q) ∧
      ((A.right e).1 = p.1 → A.right e ≠ p → A.right e = q)) :
    slack A es (atLabel p.1) (portMark A p) + slack A es (atLabel p.1) (fun _ => false) ≤
      2 * (portCount A es q : ℤ) := by
  classical
  induction es using Multiset.induction_on with
  | empty => simp [portCount,slack]
  | cons e es ih =>
    have h := cover e (Multiset.mem_cons_self _ _)
    have rest := ih (fun x hx => cover x (Multiset.mem_cons_of_mem hx))
    let x := A.left e
    let y := A.right e
    have table : ∀ a b f g i j : Bool,
        (a = true → f = false → i = true) → (b = true → g = false → j = true) →
        score a b (f || g) + score a b false ≤
          2 * (((if i then 1 else 0 : ℕ) + (if j then 1 else 0 : ℕ) : ℕ) : ℤ) := by decide
    have term : score (atLabel p.1 x.1) (atLabel p.1 y.1) (portMark A p e) +
        score (atLabel p.1 x.1) (atLabel p.1 y.1) false ≤
          2 * ((if x = q then 1 else 0 : ℕ) + (if y = q then 1 else 0 : ℕ) : ℕ) := by
      have ht := table (atLabel p.1 x.1) (atLabel p.1 y.1) (decide (x=p)) (decide (y=p))
        (decide (x=q)) (decide (y=q))
        (by simpa only [atLabel,decide_eq_true_eq,decide_eq_false_iff_not] using h.1)
        (by simpa only [atLabel,decide_eq_true_eq,decide_eq_false_iff_not] using h.2)
      simpa only [portMark,decide_eq_true_eq,x,y] using ht
    rw [slack_cons',slack_cons']
    have plus : portCount A (e ::ₘ es) q =
        ((if x = q then 1 else 0) + (if y = q then 1 else 0)) + portCount A es q := by
      simp [portCount,x,y]
    rw [plus,Nat.cast_add]
    change score (atLabel p.1 x.1) (atLabel p.1 y.1) (portMark A p e) + _ +
      (score (atLabel p.1 x.1) (atLabel p.1 y.1) false + _) ≤ _
    omega

private theorem removal_test (A : System V P E) (rest : Multiset E) (c : Circuit A)
    (short : c.edges.card ≤ 3) (adm : Admissible A (rest+c.edges))
    (even : EvenCuts A (rest+c.edges)) (localParts : Complemented A (rest+c.edges))
    (s : V → Bool) (p : Port V P)
    (tight : slack A (rest+c.edges) s (portMark A p) = 0 → TrivialCut s ∨ OwnStar s p.1) :
    0 ≤ slack A rest s (portMark A p) := by
  classical
  have h := adm s p
  have parity := marked_parity A (rest+c.edges) s (portMark A p) (even s)
  have fullSum := slack_add' A rest c.edges s (portMark A p)
  have bd := cut_bounds A c.edges s (portMark A p)
  by_cases zero : slack A (rest+c.edges) s (portMark A p) = 0
  · obtain flat | star := tight zero
    · rcases flat with rfl | rfl <;> simp [slack,score]
    · have own : slack A (rest+c.edges) (atLabel p.1) (portMark A p) = 0 := by
        rcases star with rfl | rfl
        · exact zero
        · simpa only [flip_slack] using zero
      obtain ⟨q,hq⟩ := localParts p own
      have cover := tight_contribution A p q c.edges (fun e he => hq e (Multiset.mem_add.mpr (Or.inr he)))
      have count := count_circuit A c q
      have bound := cut_bounds A c.edges (atLabel p.1) (portMark A p)
      obtain ⟨k,hk⟩ := circuit_even A c (atLabel p.1)
      have small : slack A c.edges (atLabel p.1) (portMark A p) ≤ 0 := by omega
      rcases star with rfl | rfl
      · omega
      · rw [flip_slack] at fullSum zero ⊢
        rw [flip_slack,flip_slack] at fullSum
        omega
  · obtain ⟨k,hk⟩ := parity
    obtain ⟨j,hj⟩ := circuit_even A c s
    omega

/-- Removing any compatible digon or triangle preserves every cut
inequality in a complemented system whose only nontrivial tight cuts
are own stars. -/
theorem admissible_removal (A : System V P E) (rest : Multiset E) (c : Circuit A)
    (short : c.edges.card ≤ 3) (adm : Admissible A (rest+c.edges))
    (even : EvenCuts A (rest+c.edges)) (localParts : Complemented A (rest+c.edges))
    (tight : TightStars A (rest+c.edges)) : Admissible A rest :=
  fun s p => removal_test A rest c short adm even localParts s p (tight s p)

end Removal

private theorem foreign_star {u v : L} (ne : v ≠ u) :
    ¬ (TrivialCut (atLabel v) ∨ OwnStar (atLabel v) u) := by
  have spare : ∀ u v : L, ∃ w, w ≠ u ∧ w ≠ v := by decide
  obtain ⟨w,wu,wv⟩ := spare u v
  intro h
  rcases h with (h | h) | (h | h)
  · have := congrFun h v
    simp [atLabel] at this
  · have := congrFun h w
    simp [atLabel,wv] at this
  · have := congrFun h v
    simp [atLabel,ne] at this
  · have := congrFun h w
    simp [atLabel,wu,wv] at this

/-- A terminal four-label inventory contains a deletable compatible
short circuit whose remainder still has even cuts and is admissible. -/
theorem peel_terminal (A : System L P E) (es : Finset E) (nonempty : es.Nonempty)
    (loopless : ∀ e ∈ es, (A.left e).1 ≠ (A.right e).1) (adm : Admissible A es.val)
    (even : EvenCuts A es.val) (parts : Complemented A es.val) (tight : TightStars A es.val) :
    ∃ (c : Circuit A) (rest : Multiset E), rest + c.edges = es.val ∧
      0 < c.edges.card ∧ c.edges.card ≤ 3 ∧ rest.card < es.card ∧
      rest.Nodup ∧ Admissible A rest ∧ EvenCuts A rest := by
  classical
  have strict (v u : L) (p : P) (h : ((actual A es).bank v u).Nonempty) :
      0 < slack A es.val (atLabel v) (portMark A (u,p)) := by
    obtain ⟨e,he⟩ := h
    have ne := ((mem_bank A es v u e).mp he).2.1
    have pos := adm (atLabel v) (u,p)
    by_contra! hn
    exact foreign_star ne (tight _ _ (le_antisymm hn pos))
  obtain ⟨c,nonzero,small,supported⟩ := short_of_strict A es nonempty loopless adm strict
  have sub : c.edges ≤ es.val := (Multiset.le_iff_subset c.distinctEdges).mpr supported
  let rest := es.val - c.edges
  have eq : rest + c.edges = es.val := tsub_add_cancel_of_le sub
  have smaller : rest.card < es.card := by
    have h := congrArg Multiset.card eq
    rw [Multiset.card_add] at h
    change _ = es.card at h
    omega
  rw [← eq] at adm even parts tight
  refine ⟨c,rest,eq,nonzero,small,smaller,?_,admissible_removal A rest c small adm even parts tight,?_⟩
  · have h := es.nodup
    rw [← eq] at h
    exact (Multiset.nodup_add.mp h).1
  · intro s
    obtain ⟨i,hi⟩ := even s
    obtain ⟨j,hj⟩ := circuit_even A c s
    rw [slack_add'] at hi
    exact ⟨i-j, by omega⟩

section Normalize

variable {V Q : Type*}
open scoped Classical

def partMap (f : V → P → Q) (p : Port V P) : Port V Q := (p.1,f p.1 p.2)

def changeParts (A : System V P E) (f : V → P → Q) : System V Q E :=
  ⟨partMap f ∘ A.left,partMap f ∘ A.right⟩

private theorem lift_changed_route (A : System V P E) (f : V → P → Q)
    {a b : Port V Q} {es : Multiset E} {vs : Multiset V} (r : Route (changeParts A f) a b es vs) :
    ∃ x y, partMap f x = a ∧ partMap f y = b ∧ Route A x y es vs := by
  induction r with
  | forward e => exact ⟨_,_,rfl,rfl,.forward e⟩
  | backward e => exact ⟨_,_,rfl,rfl,.backward e⟩
  | join _ _ same different ih jh =>
    obtain ⟨x,y,rfl,rfl,first⟩ := ih
    obtain ⟨z,t,rfl,rfl,second⟩ := jh
    have label : y.1 = z.1 := same
    have allowed : y.2 ≠ z.2 := fun eq => different (congrArg (fun p => (partMap f p).2) (Prod.ext label eq))
    exact ⟨x,t,rfl,rfl,.join first second label allowed⟩

theorem lift_changed_circuit (A : System V P E) (f : V → P → Q) (c : Circuit (changeParts A f)) :
    ∃ d : Circuit A, d.edges = c.edges := by
  obtain ⟨x,y,hx,hy,walk⟩ := lift_changed_route A f c.walk
  have closed : y.1 = x.1 := (congrArg Prod.fst hy).trans (c.closed.trans (congrArg Prod.fst hx).symm)
  have allowed : y.2 ≠ x.2 := by
    intro eq
    exact c.allowed (congrArg Prod.snd (hy.symm.trans ((congrArg (partMap f) (Prod.ext closed eq)).trans hx)))
  have simple : (x.1 ::ₘ c.interior).Nodup := (congrArg Prod.fst hx).symm ▸ c.simple
  exact ⟨⟨x,y,c.edges,c.interior,walk,closed,allowed,simple,c.distinctEdges⟩,rfl⟩

theorem lift_changed_decomposition (A : System V P E) (f : V → P → Q) (es : Multiset E)
    (h : HasDecomposition (changeParts A f) es) : HasDecomposition A es := by
  obtain ⟨cs,rfl⟩ := h
  induction cs with
  | nil => exact ⟨[],rfl⟩
  | cons c cs ih =>
    obtain ⟨d,hd⟩ := lift_changed_circuit A f c
    obtain ⟨ds,hs⟩ := ih
    exact ⟨d::ds, by simp [hd,hs]⟩

noncomputable def halfChoice (A : System V P E) (es : Multiset E) (v : V) : Option P := by
  classical
  exact if h : ∃ p, slack A es (atLabel v) (portMark A (v,p)) = 0 then some h.choose else none

private theorem choice_tight (A : System V P E) (es : Multiset E) {v : V} {p : P}
    (h : halfChoice A es v = some p) : slack A es (atLabel v) (portMark A (v,p)) = 0 := by
  classical
  unfold halfChoice at h
  split at h
  next exists' => exact (Option.some.inj h) ▸ exists'.choose_spec
  next => contradiction

private theorem choice_not_tight (A : System V P E) (es : Multiset E) {v : V}
    (h : halfChoice A es v = none) (p : P) : slack A es (atLabel v) (portMark A (v,p)) ≠ 0 := by
  classical
  intro eq
  have exists' : ∃ q, slack A es (atLabel v) (portMark A (v,q)) = 0 := ⟨p,eq⟩
  simp [halfChoice,exists'] at h

noncomputable def mergeParts (chosen : V → Option P) (v : V) (p : P) : Option P := by
  classical exact match chosen v with
    | none => some p
    | some q => if p = q then some q else none

noncomputable def normalized (A : System V P E) (es : Multiset E) : System V (Option P) E :=
  changeParts A (mergeParts (halfChoice A es))

private noncomputable def chosenTest (v : V) (choice test : Option P) (x : Port V P) : Bool := by
  classical
  exact match choice, test with
  | none, none => false
  | none, some t => decide (x = (v,t))
  | some t, none => atLabel v x.1 && !decide (x = (v,t))
  | some t, some u => if t = u then decide (x = (v,t)) else false

private theorem part_test (choose : V → Option P) (v : V) (test : Option P) (x : Port V P)
    [Decidable (partMap (mergeParts choose) x = (v,test))] :
    decide (partMap (mergeParts choose) x = (v,test)) = chosenTest v (choose v) test x := by
  classical
  rcases x with ⟨w,p⟩
  by_cases wv : w = v
  · subst w
    cases h : choose v with
    | none => cases test <;> simp [partMap,mergeParts,h,chosenTest]
    | some t =>
      cases test with
      | none => by_cases pt : p = t <;> simp [partMap,mergeParts,h,chosenTest,pt,atLabel]
      | some u =>
        by_cases tu : t = u
        · subst u; by_cases pt : p = t <;> simp [partMap,mergeParts,h,chosenTest,pt]
        · by_cases pt : p = t <;> simp [partMap,mergeParts,h,chosenTest,pt,tu]
  · cases h : choose v <;> cases test <;> simp [partMap,Prod.ext_iff,wv,chosenTest,atLabel]

private theorem normalized_mask (A : System V P E) (es : Multiset E) (v : V) (p : Option P) :
    portMark (normalized A es) (v,p) =
      match halfChoice A es v, p with
      | none, none => fun _ => false
      | none, some t => portMark A (v,t)
      | some t, none => complementMark A (v,t)
      | some t, some u => if t = u then portMark A (v,t) else fun _ => false := by
  classical
  funext e
  conv_lhs => simp only [portMark,normalized,changeParts,Function.comp_apply]
  erw [part_test,part_test]
  cases h : halfChoice A es v with
  | none => cases p <;> simp [chosenTest,portMark]
  | some t =>
    cases p with
    | none => rfl
    | some u => by_cases tu : t = u <;> simp [chosenTest,portMark,tu]

theorem normalized_admissible (A : System V P E) (es : Multiset E)
    (loopless : ∀ e ∈ es, (A.left e).1 ≠ (A.right e).1) (adm : Admissible A es) :
    Admissible (normalized A es) es := by
  classical
  rintro s ⟨v,p⟩
  change 0 ≤ slack A es s (portMark (normalized A es) (v,p))
  rw [normalized_mask]
  cases h : halfChoice A es v with
  | none => cases p with
    | none => exact (cut_bounds A es s (fun _ => false)).2.1
    | some t => exact adm s (v,t)
  | some t =>
    cases p with
    | none => exact complement_admissible A es (v,t) loopless (choice_tight A es h) (fun s => adm s _) s
    | some u =>
      by_cases tu : t = u
      · simpa [tu] using adm s (v,u)
      · simp only [tu, ↓reduceIte]; exact (cut_bounds A es s (fun _ => false)).2.1

private theorem no_incidence (A : System V P E) (es : Multiset E) (v : V)
    (loopless : ∀ e ∈ es, (A.left e).1 ≠ (A.right e).1)
    (zero : slack A es (atLabel v) (fun _ => false) = 0) (e : E) (he : e ∈ es) :
    (A.left e).1 ≠ v ∧ (A.right e).1 ≠ v := by
  obtain ⟨rest,hr⟩ := Multiset.exists_cons_of_mem he
  have ne := loopless e he
  rw [hr,slack_cons'] at zero
  have nz := (cut_bounds A rest (atLabel v) (fun _ => false)).2.1
  constructor
  · intro hl
    have hr' : (A.right e).1 ≠ v := fun eq => ne (hl.trans eq.symm)
    simp [atLabel,score,hl,hr'] at zero
    omega
  · intro hr'
    have hl : (A.left e).1 ≠ v := fun eq => ne (eq.trans hr'.symm)
    simp [atLabel,score,hl,hr'] at zero
    omega

theorem normalized_complemented (A : System V P E) (es : Multiset E)
    (loopless : ∀ e ∈ es, (A.left e).1 ≠ (A.right e).1) : Complemented (normalized A es) es := by
  classical
  rintro ⟨v,p⟩ tight
  change slack A es (atLabel v) (portMark (normalized A es) (v,p)) = 0 at tight
  rw [normalized_mask] at tight
  have empty (zero : slack A es (atLabel v) (fun _ => false) = 0) :
      ∀ e ∈ es, (A.left e).1 ≠ v ∧ (A.right e).1 ≠ v := no_incidence A es v loopless zero
  have vacant (zero : slack A es (atLabel v) (fun _ => false) = 0) :
      ∃ q : Port V (Option P), ∀ e ∈ es,
      (((normalized A es).left e).1 = v → (normalized A es).left e ≠ (v,p) → (normalized A es).left e = q) ∧
      (((normalized A es).right e).1 = v → (normalized A es).right e ≠ (v,p) → (normalized A es).right e = q) :=
    ⟨(v,p),fun e he => ⟨fun h => False.elim (empty zero e he |>.1 <| h),
      fun h => False.elim (empty zero e he |>.2 <| h)⟩⟩
  cases h : halfChoice A es v with
  | none =>
    rw [h] at tight
    cases p with
    | none => exact vacant tight
    | some u => exact (choice_not_tight A es h u tight).elim
  | some t =>
    rw [h] at tight
    have two (x : Port V P) (hx : x.1 = v) :
        partMap (mergeParts (halfChoice A es)) x = (v,some t) ∨
        partMap (mergeParts (halfChoice A es)) x = (v,none) := by
      obtain ⟨w,a⟩ := x
      subst v
      by_cases ha : a = t <;> simp [partMap,mergeParts,h,ha]
    cases p with
    | none =>
      exact ⟨(v,some t),fun e _ => ⟨fun hx hn => (two (A.left e) hx).resolve_right hn,
        fun hx hn => (two (A.right e) hx).resolve_right hn⟩⟩
    | some u =>
      by_cases tu : t = u
      · subst u
        exact ⟨(v,none),fun e _ => ⟨fun hx hn => (two (A.left e) hx).resolve_left hn,
          fun hx hn => (two (A.right e) hx).resolve_left hn⟩⟩
      · simp only [tu,↓reduceIte] at tight
        exact vacant tight

end Normalize

section Supported

variable {V : Type*}

/-- Classify tight tests using only the labels of the inventory. -/
def TightStarsOn (A : System V P E) (es : Multiset E) (labels : Finset V) : Prop :=
  ∀ (s : V → Bool) (p : Port V P), p.1 ∈ labels → slack A es s (portMark A p) = 0 →
    ∃ t : V → Bool, (TrivialCut t ∨ OwnStar t p.1) ∧ ∀ v ∈ labels, s v = t v

private theorem slack_agrees (A : System V P E) (es : Multiset E) (s t : V → Bool) (f g : E → Bool)
    (agree : ∀ e ∈ es, s (A.left e).1 = t (A.left e).1 ∧ s (A.right e).1 = t (A.right e).1 ∧ f e = g e) :
    slack A es s f = slack A es t g := by
  induction es using Multiset.induction_on with
  | empty => rfl
  | cons e es ih =>
    obtain ⟨hl,hr,hm⟩ := agree e (Multiset.mem_cons_self _ _)
    rw [slack_cons',slack_cons',hl,hr,hm,ih (fun x hx => agree x (Multiset.mem_cons_of_mem hx))]

theorem admissible_removal_on (A : System V P E) (rest : Multiset E) (c : Circuit A) (labels : Finset V)
    (support : ∀ e ∈ rest+c.edges, (A.left e).1 ∈ labels ∧ (A.right e).1 ∈ labels)
    (short : c.edges.card ≤ 3) (adm : Admissible A (rest+c.edges))
    (even : EvenCuts A (rest+c.edges)) (parts : Complemented A (rest+c.edges))
    (tight : TightStarsOn A (rest+c.edges) labels) : Admissible A rest := by
  classical
  intro s p
  have sub (e : E) (he : e ∈ rest) := support e (Multiset.mem_add.mpr (Or.inl he))
  by_cases active : p.1 ∈ labels
  · by_cases zero : slack A (rest+c.edges) s (portMark A p) = 0
    · obtain ⟨t,form,h⟩ := tight s p active zero
      rw [slack_agrees A rest s t _ _ (fun e he => ⟨h _ (sub e he).1,h _ (sub e he).2,rfl⟩)]
      exact removal_test A rest c short adm even parts t p (fun _ => form)
    · exact removal_test A rest c short adm even parts s p (fun z => (zero z).elim)
  · have eq : slack A rest s (portMark A p) = slack A rest s (fun _ => false) := by
      apply slack_agrees
      intro e he
      have ne (x : Port V P) (hx : x.1 ∈ labels) : x ≠ p := fun eq => active (eq ▸ hx)
      exact ⟨rfl,rfl,by simp [portMark,ne _ (sub e he).1,ne _ (sub e he).2]⟩
    rw [eq]
    exact (cut_bounds A rest s (fun _ => false)).2.1

end Supported

private theorem single_bank_impossible (A : Banks E P) {a b : L}
    (localBound : LocalBound A) (busy : (A.bank a b).Nonempty) (uniform : Uniform A a b)
    (onlyHere : ∀ w ≠ b, ¬(A.bank a w).Nonempty) : False := by
  classical
  obtain ⟨e,he⟩ := busy
  have degree_eq : degree A a = mass A a b := by
    apply Finset.sum_eq_single b
    · intro w _ wb
      simp [mass,not_nonempty_iff_eq_empty.mp (onlyHere w wb)]
    · simp
  have part_eq := mass_of_part A (p := A.part a e) (fun f hf => uniform f hf e he)
  have bound := localBound a (A.part a e)
  have le := single_le_sum (f := fun x => partMass A a x (A.part a e))
    (fun _ _ => Nat.zero_le _) (mem_univ b)
  have positive : 0 < mass A a b := card_pos.mpr ⟨e,he⟩
  omega

private theorem short_on (A : System L P E) (es : Finset E) (labels : Finset L)
    (nonempty : es.Nonempty) (support : ∀ e ∈ es, (A.left e).1 ∈ labels ∧ (A.right e).1 ∈ labels)
    (loopless : ∀ e ∈ es, (A.left e).1 ≠ (A.right e).1) (adm : Admissible A es.val)
    (tight : TightStarsOn A es.val labels) :
    ∃ c : Circuit A, 0 < c.edges.card ∧ c.edges.card ≤ 3 ∧ ∀ e ∈ c.edges, e ∈ es := by
  classical
  let G := actual A es
  by_cases dig : Digon G
  · exact short_native A es (Or.inl dig)
  have labeled {x y : L} (busy : (G.bank x y).Nonempty) : x ∈ labels ∧ y ∈ labels ∧ x ≠ y := by
    obtain ⟨e,he⟩ := busy
    obtain ⟨active,ne,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := (mem_bank A es x y e).mp he
    · exact ⟨(support _ active).1,(support _ active).2,ne⟩
    · exact ⟨(support _ active).2,(support _ active).1,ne⟩
  apply short_of_strict A es nonempty loopless adm
  intro v u p busy
  obtain ⟨hv,hu,vu⟩ := labeled busy
  have positive := adm (atLabel v) (u,p)
  by_contra! hn
  obtain ⟨t,form,agrees⟩ := tight (atLabel v) (u,p) hu (le_antisymm hn positive)
  by_cases third : ∃ w ∈ labels, w ≠ v ∧ w ≠ u
  · obtain ⟨w,hw,wv,wu⟩ := third
    rcases form with (rfl | rfl) | (rfl | rfl)
    · simpa [atLabel] using agrees v hv
    · simpa [atLabel,wv] using agrees w hw
    · simpa [atLabel,vu] using agrees v hv
    · simpa [atLabel,wu,wv] using agrees w hw
  · have onlyBank {a b : L} (either : (a=v ∧ b=u) ∨ (a=u ∧ b=v))
        (w : L) (wb : w ≠ b) (occupied : (G.bank a w).Nonempty) : False := by
      obtain ⟨_,hw,aw⟩ := labeled occupied
      exact third ⟨w,hw,by rcases either with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
                           · exact ⟨aw.symm,wb⟩
                           · exact ⟨wb,aw.symm⟩⟩
    have bound := actual_local_bound A es loopless adm
    rcases limited G dig (u:=v) (v:=u) with atV | atU
    · exact single_bank_impossible G bound busy atV (onlyBank (Or.inl ⟨rfl,rfl⟩))
    · have reverse : (G.bank u v).Nonempty := G.symm v u ▸ busy
      exact single_bank_impossible G bound reverse atU (onlyBank (Or.inr ⟨rfl,rfl⟩))

/-- The terminal step is valid with any number of active labels from one
to four, independently of isolated padding labels. -/
theorem peel_terminal_on (A : System L P E) (es : Finset E) (labels : Finset L)
    (nonempty : es.Nonempty) (support : ∀ e ∈ es, (A.left e).1 ∈ labels ∧ (A.right e).1 ∈ labels)
    (loopless : ∀ e ∈ es, (A.left e).1 ≠ (A.right e).1) (adm : Admissible A es.val)
    (even : EvenCuts A es.val) (parts : Complemented A es.val) (tight : TightStarsOn A es.val labels) :
    ∃ (c : Circuit A) (rest : Multiset E), rest + c.edges = es.val ∧
      0 < c.edges.card ∧ c.edges.card ≤ 3 ∧ rest.card < es.card ∧
      rest.Nodup ∧ Admissible A rest ∧ EvenCuts A rest := by
  classical
  obtain ⟨c,nonzero,small,active⟩ := short_on A es labels nonempty support loopless adm tight
  have sub : c.edges ≤ es.val := (Multiset.le_iff_subset c.distinctEdges).mpr active
  let rest := es.val - c.edges
  have eq : rest + c.edges = es.val := tsub_add_cancel_of_le sub
  have smaller : rest.card < es.card := by
    have h := congrArg Multiset.card eq
    rw [Multiset.card_add] at h
    change _ = es.card at h
    omega
  have ends : ∀ e ∈ rest+c.edges, (A.left e).1 ∈ labels ∧ (A.right e).1 ∈ labels := eq ▸ support
  rw [← eq] at adm even parts tight
  refine ⟨c,rest,eq,nonzero,small,smaller,?_,admissible_removal_on A rest c labels ends small adm even parts tight,?_⟩
  · have h := es.nodup
    rw [← eq] at h
    exact (Multiset.nodup_add.mp h).1
  · intro s
    obtain ⟨i,hi⟩ := even s
    obtain ⟨j,hj⟩ := circuit_even A c s
    rw [slack_add'] at hi
    exact ⟨i-j,by omega⟩

section Occurrences

variable {V I : Type*}

/-- Pull both endpoint ports back along an occurrence-to-identifier map. -/
def reindex (A : System V P E) (f : I → E) : System V P I :=
  ⟨A.left ∘ f,A.right ∘ f⟩

private theorem reindex_slack (A : System V P E) (f : I → E) (es : Multiset I)
    (s : V → Bool) (m : E → Bool) :
    slack (reindex A f) es s (m ∘ f) = slack A (es.map f) s m := by
  simp [slack,reindex,Multiset.map_map,Function.comp_def]

private theorem reindex_route (A : System V P E) (f : I → E) {a b : Port V P}
    {es : Multiset I} {vs : Multiset V} (r : Route (reindex A f) a b es vs) :
    Route A a b (es.map f) vs := by
  induction r with
  | forward i => simpa [reindex] using Route.forward (G := A) (f i)
  | backward i => simpa [reindex] using Route.backward (G := A) (f i)
  | join _ _ same different h₁ h₂ => simpa using Route.join h₁ h₂ same different

private theorem count_image (A : System V P E) (f : I → E) (es : Multiset I) (e : E) [DecidableEq E] :
    (es.map f).count e ≤ portCount (reindex A f) es (A.left e) := by
  classical
  induction es using Multiset.induction_on with
  | empty => simp [portCount]
  | cons i es ih =>
    have add : portCount (reindex A f) (i ::ₘ es) (A.left e) =
        ((if A.left (f i) = A.left e then 1 else 0) + (if A.right (f i) = A.left e then 1 else 0)) +
        portCount (reindex A f) es (A.left e) := by
      by_cases hl : A.left (f i) = A.left e <;> by_cases hr : A.right (f i) = A.left e <;>
        simp [portCount,reindex,hl,hr]
    rw [add,Multiset.map_cons,Multiset.count_cons]
    by_cases eq : e = f i
    · simp [eq] at ih ⊢
      omega
    · simp [eq]
      omega

theorem forget_occurrences (A : System V P E) (f : I → E) (es : Multiset I)
    (h : HasDecomposition (reindex A f) es) : HasDecomposition A (es.map f) := by
  classical
  obtain ⟨cs,rfl⟩ := h
  induction cs with
  | nil => exact ⟨[],rfl⟩
  | cons c cs ih =>
    have nd : (c.edges.map f).Nodup := Multiset.nodup_iff_count_le_one.mpr (fun e =>
      (count_image A f c.edges e).trans (count_circuit (reindex A f) c (A.left e)))
    let d : Circuit A := ⟨c.start,c.finish,c.edges.map f,c.interior,reindex_route A f c.walk,
      c.closed,c.allowed,c.simple,nd⟩
    obtain ⟨ds,hs⟩ := ih
    exact ⟨d::ds,by simp [d,hs]⟩

/-- The decomposition theorem for uniquely indexed occurrences implies
the legacy multiset statement, even when the input repeats an identifier.
A compatible simple circuit visits each original port at most once. -/
theorem of_occurrence_decompositions (A : System V P E)
    (solve : ∀ (n : ℕ) (f : Fin n → E) (labels : Finset V), labels.card ≤ 4 →
      (∀ i, (A.left (f i)).1 ∈ labels ∧ (A.right (f i)).1 ∈ labels) →
      (∀ i, (A.left (f i)).1 ≠ (A.right (f i)).1) →
      EvenCuts (reindex A f) Finset.univ.val → Admissible (reindex A f) Finset.univ.val →
      HasDecomposition (reindex A f) Finset.univ.val) : FourLabelDecomposition A := by
  classical
  intro es labels small support loopless even adm
  let f := es.toList.get
  have eq : Finset.univ.val.map f = es := by
    rw [Fin.univ_val_map]
    exact (congrArg (fun l : List E => (l : Multiset E)) (List.ofFn_get es.toList)).trans es.coe_toList
  have inside (i) : f i ∈ es := eq ▸ Multiset.mem_map.mpr ⟨i,Finset.mem_univ i,rfl⟩
  have parity : EvenCuts (reindex A f) Finset.univ.val := by
    intro s
    exact (reindex_slack A f Finset.univ.val s (fun _ => false)).symm ▸ (eq.symm ▸ even s)
  have valid : Admissible (reindex A f) Finset.univ.val := by
    intro s p
    have ht := reindex_slack A f Finset.univ.val s (portMark A p)
    rw [eq] at ht
    exact ht.symm ▸ adm s p
  exact eq ▸ forget_occurrences A f _ (solve _ f labels small (fun i => support _ (inside i))
    (fun i => loopless _ (inside i)) parity valid)

end Occurrences

end Overfull.FourLabel

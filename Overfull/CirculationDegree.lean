import Overfull.CirculationAsymptotics

namespace Overfull.FormalCirculation.Parameters

open Overfull.Cube Endpoints Load
open scoped Classical

variable {E V : Type} [Fintype E] [Fintype V]

noncomputable def originalDegree (tail head : E → V) (v : V) :=
  count (fun e => head e=v)+count (fun e => tail e=v)

noncomputable def oldIncidence {k r : ℕ} (tail head : E → V) : Vertex V k r → ℕ :=
  Sum.elim (originalDegree tail head) (fun _ => 0)

/-- The old arcs and private copies are disjoint. This counts the actual
incidences in their union, keeping the multiplicity of each directed arc. -/
theorem total_incidence {k r : ℕ} (tail head : E → V) (g : V → Point k)
    (c : E → Fin r) (noLoop : ∀ e, tail e≠head e) (x : Vertex V k r) :
    count (fun e : Edge tail head g c =>
      (edgeEnds tail head g c e).1=x ∨ (edgeEnds tail head g c e).2=x) =
      oldIncidence tail head x+padded tail head g c x := by
  classical
  have p := padded_counts_edges tail head g c x
  have add {U W : Type} [Fintype U] [Fintype W] (P : U ⊕ W → Prop) :
      count P=count (fun u => P (.inl u))+count (fun w => P (.inr w)) := by
    simp only [count,Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter,Fintype.sum_sum_type]
  rw [add,p]
  congr 1
  cases x with
  | inr x =>
    change count (fun e => Sum.inl (tail e)=Sum.inr x ∨ Sum.inl (head e)=Sum.inr x)=0
    simp [count]
  | inl v =>
    change count (fun e => Sum.inl (β:=Point k ⊕ Label r) (tail e)=Sum.inl v ∨
      Sum.inl (head e)=Sum.inl v)=_
    simp only [Sum.inl.injEq]
    change _=count (fun e => head e=v)+count (fun e => tail e=v)
    simp only [count,Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    by_cases a : tail e=v <;> by_cases b : head e=v
    · exact (noLoop e (a.trans b.symm)).elim
    all_goals simp [a,b]

theorem choose_extension {β : ℝ} (hβ : 0<β) (small : β<1) :
    ∃ C : ℝ, 0<C ∧ ∀ (m : ℕ), 1≤m → ∀ (E V : Type) [Fintype E] [Fintype V] (tail head : E → V),
      (∀ e, tail e≠head e) → Fintype.card V≤4*m →
      (∀ v, (originalDegree tail head v:ℝ) ≤ (m:ℝ)^(1-β)) →
      ∃ k r : ℕ, ∃ g : V → Point k, ∃ c : E → Fin r,
        (Fintype.card (Point k ⊕ Label r):ℝ) ≤ 65*(m:ℝ)^(1-β/2) ∧
        (∀ x : Vertex V k r, (count (fun e : Edge tail head g c =>
          (edgeEnds tail head g c e).1=x ∨ (edgeEnds tail head g c e).2=x):ℝ) ≤
            C*(m:ℝ)^(1-β/4)) ∧
        ∀ Q : Finset E, Balanced tail head Q →
          ∃ use, ExactCover (family (height k r tail head g c) (distributedTriangle k r tail head g c))
            use (Sum.elim (Q : Set E) (fun _ => True)) := by
  classical
  obtain ⟨C,hC,growth⟩ := padded_growth hβ
  refine ⟨1+C,by linarith,?_⟩
  intro m hm E V _ _ tail head noLoop size deg
  obtain ⟨k,b,space,occupied,cube⟩ := choose_cube hm hβ small
  obtain ⟨g,pos,inj⟩ := group_vertices (V:=V) k b (size.trans space)
  let d := ⌊(m:ℝ)^(1-β)⌋₊
  let r := 32*2^k
  have orig v : originalDegree tail head v ≤ d := Nat.le_floor (deg v)
  have hp v : Fintype.card {e // head e=v}≤d := by
    have h := orig v
    simpa only [originalDegree,count,Nat.card_eq_fintype_card] using
      (Nat.le_add_right (count (fun e => head e=v)) (count (fun e => tail e=v))).trans h
  have tp v : Fintype.card {e // tail e=v}≤d := by
    have h := orig v
    simpa only [originalDegree,count,Nat.card_eq_fintype_card] using
      (Nat.le_add_left (count (fun e => tail e=v)) (count (fun e => head e=v))).trans h
  have gh p := (grouped_requests head g pos inj hp p).trans occupied
  have gt p := (grouped_requests tail g pos inj tp p).trans occupied
  obtain ⟨c,proper,cover⟩ := distributed_cover k r tail head g gh gt
  refine ⟨k,r,g,c,?_,?_,cover⟩
  · simp only [Fintype.card_sum,Fintype.card_fin,point_card,Label,r,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [cube]
  · intro x
    rw [total_incidence tail head g c noLoop x,Nat.cast_add]
    have posB : 1 ≤ b := by
      by_contra! z
      have bz : b=0 := by omega
      simp [bz] at space
      omega
    have dr : d≤r := by
      have h := Nat.mul_le_mul_right d posB
      exact (by simpa using h : d≤b*d).trans occupied
    have rawBound : incident g (raw tail head g c) x ≤ 2000*2^k*(1+k) := by
      rcases x with v | (p | a)
      · rw [old_raw]
        have dBound : 3*originalDegree tail head v ≤ 3*(32*2^k) := Nat.mul_le_mul_left _ ((orig v).trans dr)
        exact dBound.trans (by nlinarith only [Nat.zero_le (2^k*k),Nat.zero_le (2^k)])
      · have h := cube_raw_le tail head g c p
        simp only [Fintype.card_sum,Fintype.card_fin,Label,schedule_length,count,Nat.card_eq_fintype_card] at h
        have h' := gh p
        have h'' := gt p
        dsimp only [r] at h
        nlinarith only [h,h',h'',Nat.zero_le (2^k*k)]
      · have h := label_raw_le tail head g c a (fun e f eq pt => proper e f eq (Or.inl pt))
        rw [point_card,schedule_length] at h
        nlinarith only [h,Nat.zero_le (2^k*k)]
    have hpad := (show ((padded tail head g c x:ℕ):ℝ) ≤ _ by exact_mod_cast padded_le tail head g c x).trans
      (growth m k _ hm cube rawBound)
    have one : (1:ℝ)≤m := by exact_mod_cast hm
    have oldBound : (oldIncidence tail head x:ℝ) ≤ (m:ℝ)^(1-β/4) := by
      cases x with
      | inl v => exact (deg v).trans (Real.rpow_le_rpow_of_exponent_le one (by linarith))
      | inr y => simpa [oldIncidence] using Real.rpow_nonneg (Nat.cast_nonneg m) (1-β/4)
    linarith only [oldBound,hpad]

end Overfull.FormalCirculation.Parameters

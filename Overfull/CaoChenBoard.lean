import Overfull.CaoChenInterchange
import Overfull.CaoChenEndpoint
import Overfull.CriticalHoleShift

/-! Semantics of finite records of marked edges and missing colors in a
seven-vertex fork. Every component mask is derived from actual reachability. -/
namespace Overfull.CaoChen.Board
open Finset SimpleGraph LeanPool.Vizing

abbrev Port := Fin 7
abbrev Tone := Fin 13
abbrev Mask := Finset Port

structure Edge where
  src : Port
  dst : Port
  ink : Tone
  deriving DecidableEq, Repr

structure Diagram where
  left : Port
  right : Port
  edges : List Edge
  absent : List (Port × Tone)
  deriving DecidableEq, Repr

structure Labels (V : Type) (D : ℕ) where
  node : Port ↪ V
  ink : Tone ↪ Fin D

variable {V : Type} {D : ℕ} {G : SimpleGraph V}
  (L : Labels V D) (c : PEC G (Fin D))

structure Holds (s : Diagram) : Prop where
  hole : Hole c (L.node s.left) (L.node s.right)
  edge : ∀ e∈s.edges, c.col (L.node e.src) (L.node e.dst)=some (L.ink e.ink)
  free : ∀ p∈s.absent, c.IsFree (L.node p.1) (L.ink p.2)

def refines (s t : Diagram) : Prop :=
  ((s.left=t.left ∧ s.right=t.right) ∨ (s.left=t.right ∧ s.right=t.left)) ∧
  (∀ e∈t.edges, e∈s.edges ∨ ⟨e.dst,e.src,e.ink⟩∈s.edges) ∧
  (∀ p∈t.absent, p∈s.absent)

instance (s t : Diagram) : Decidable (refines s t) := by unfold refines; infer_instance

variable {L c}

theorem Holds.weaken {s t : Diagram} (h : Holds L c s) (ht : refines s t) : Holds L c t := by
  obtain ⟨ends,edges,absent⟩ := ht
  constructor
  · rcases ends with ⟨a,b⟩|⟨a,b⟩
    · simpa only [←a,←b] using h.hole
    · simpa only [←a,←b] using h.hole.reverse c
  · intro e he
    rcases edges e he with direct|rev
    · exact h.edge e direct
    · exact (c.col_symm ..).trans (h.edge _ rev)
  · exact fun p hp => h.free _ (absent p hp)

def closed (s : Diagram) : Prop := ∃ a : Tone, (s.left,a)∈s.absent ∧ (s.right,a)∈s.absent
instance (s : Diagram) : Decidable (closed s) := by unfold closed; infer_instance

theorem Holds.impossible {s : Diagram} (h : Holds L c s) (notcol : ¬G.lineGraph.Colorable D)
    (hc : closed s) : False := by
  classical
  obtain ⟨a,h1,h2⟩ := hc
  exact center_tip_disjoint h.hole notcol (first_tip h.hole) (h.free _ h1) (h.free _ h2)

def feasible (s : Diagram) (a b : Tone) (root : Port) (extra : List (Port × Port)) (M : Mask) : Prop :=
  root∈M ∧
  s.edges.all (fun e => decide (e.ink=a ∨ e.ink=b → (e.src∈M ↔ e.dst∈M)))=true ∧
  (((s.left,a)∈s.absent ∧ (s.right,b)∈s.absent) ∨ ((s.right,a)∈s.absent ∧ (s.left,b)∈s.absent) →
    (s.left∈M ↔ s.right∈M)) ∧
  extra.all (fun e => decide (e.1∈M ↔ e.2∈M))=true ∧
  (M.filter (fun i => (i,a)∈s.absent ∨ (i,b)∈s.absent)).card≤2

instance (s : Diagram) (a b : Tone) (root : Port) (extra : List (Port × Port)) (M : Mask) :
    Decidable (feasible s a b root extra M) := by unfold feasible; infer_instance

variable (L c)
noncomputable def component (a b : Tone) (root : Port) : Mask := by
  classical
  exact univ.filter (fun i => (c.kempeGraph (L.ink a) (L.ink b)).Reachable (L.node root) (L.node i))

theorem component_mem (a b : Tone) (r t : Port) : t∈component L c a b r ↔
    (c.kempeGraph (L.ink a) (L.ink b)).Reachable (L.node r) (L.node t) := by simp [component]

variable {L c}
theorem component_pair {a b r i j : _}
    (p : (c.kempeGraph (L.ink a) (L.ink b)).Reachable (L.node i) (L.node j)) :
    i∈component L c a b r ↔ j∈component L c a b r := by
  rw [component_mem,component_mem]
  exact ⟨fun q => q.trans p,fun q => q.trans p.symm⟩

theorem components_apart {a b r u : _} (off : u∉component L c a b r) :
    Disjoint (component L c a b r) (component L c a b u) := by
  apply Finset.disjoint_left.mpr
  intro v hr hu
  exact off ((component_mem ..).mpr (((component_mem ..).mp hr).trans ((component_mem ..).mp hu).symm))

theorem Holds.feasible [Fintype V] [DecidableEq V] {s : Diagram} (h : Holds L c s)
    (notcol : ¬G.lineGraph.Colorable D) (a b : Tone) (r : Port) (extra : List (Port×Port))
    (known : ∀ e∈extra, (c.kempeGraph (L.ink a) (L.ink b)).Reachable (L.node e.1) (L.node e.2)) :
    feasible s a b r extra (component L c a b r) := by
  classical
  let H := c.kempeGraph (L.ink a) (L.ink b)
  let M := component L c a b r
  unfold Overfull.CaoChen.Board.feasible
  simp only [List.all_eq_true,decide_eq_true_eq]
  refine ⟨(component_mem ..).mpr (Reachable.refl _),?_,?_,fun e he => component_pair (known e he),?_⟩
  · intro e he col
    apply component_pair
    exact c.reachable_of_col (Reachable.refl _) (col.elim
      (fun eq => Or.inl ((h.edge e he).trans (congrArg (fun z => some (L.ink z)) eq)))
      (fun eq => Or.inr ((h.edge e he).trans (congrArg (fun z => some (L.ink z)) eq))))
  · intro link
    apply component_pair
    rcases link with ⟨l,r'⟩|⟨r',l⟩
    · exact linked h.hole notcol (first_tip h.hole) (h.free _ l) (h.free _ r')
    · exact (linked (h.hole.reverse c) notcol (first_tip (h.hole.reverse c)) (h.free _ r') (h.free _ l)).symm
  · let T := M.filter (fun i => (i,a)∈s.absent ∨ (i,b)∈s.absent)
    have degree {i} (mem : i∈T) : H.degree (L.node i)≤1 :=
      (mem_filter.mp mem).2.elim
        (fun f => c.kempe_degree_le_one_of_isFree (Or.inl rfl) (h.free _ f))
        (fun f => c.kempe_degree_le_one_of_isFree (Or.inr rfl) (h.free _ f))
    by_contra! big
    change 2<T.card at big
    obtain ⟨i,hi⟩ := card_pos.mp (show 0<T.card by omega)
    have ei := card_erase_of_mem hi
    obtain ⟨j,hj⟩ := card_pos.mp (show 0<(T.erase i).card by omega)
    have ej := card_erase_of_mem hj
    obtain ⟨k,hk⟩ := card_pos.mp (show 0<((T.erase i).erase j).card by omega)
    obtain ⟨ji,jT⟩ := mem_erase.mp hj
    obtain ⟨kj,k'⟩ := mem_erase.mp hk
    obtain ⟨ki,kT⟩ := mem_erase.mp k'
    have reach {p} (hp : p∈T) : H.Reachable (L.node r) (L.node p) := (component_mem ..).mp (mem_filter.mp hp).1
    exact no_three_endpoints (c.kempe_degree_le_two (L.ink a) (L.ink b)) (L.node.injective.ne ji.symm)
      (L.node.injective.ne ki.symm) (L.node.injective.ne kj.symm) (degree hi) (degree jT) (degree kT)
      ((reach hi).symm.trans (reach jT)) ((reach hi).symm.trans (reach kT))

def perm (a b : Tone) (M : Mask) (v : Port) (t : Tone) := if v∈M then Equiv.swap a b t else t

def swapped (s : Diagram) (a b : Tone) (M : Mask) : Diagram :=
  {s with edges := s.edges.map (fun e => {e with ink := perm a b M e.src e.ink}),
          absent := s.absent.map (fun p => (p.1,perm a b M p.1 p.2))}

private theorem ink_swap (a b d : Tone) :
    L.ink (Equiv.swap a b d)=Equiv.swap (L.ink a) (L.ink b) (L.ink d) := by
  by_cases da : d=a
  · subst d; simp
  by_cases db : d=b
  · subst d; simp
  rw [Equiv.swap_apply_of_ne_of_ne da db,Equiv.swap_apply_of_ne_of_ne (L.ink.injective.ne da) (L.ink.injective.ne db)]

theorem Holds.swap {s : Diagram} (h : Holds L c s) (a b : Tone) (r : Port) (out : Bool) :
    ∃ f : PEC G (Fin D), Holds L f (swapped s a b (if out then (component L c a b r)ᶜ else component L c a b r)) := by
  let M := component L c a b r
  let f := if out then outside c (L.ink a) (L.ink b) (L.node r) else c.kempeSwap (L.ink a) (L.ink b) (L.node r)
  let K := if out then Mᶜ else M
  have edge {u v : Port} {d : Tone} (hc : c.col (L.node u) (L.node v)=some (L.ink d)) :
      f.col (L.node u) (L.node v)=some (L.ink (perm a b K u d)) := by
    by_cases hu : u∈M
    · have re := (component_mem ..).mp hu
      cases out
      · change (c.kempeSwap _ _ _).col _ _=some (L.ink (perm a b M u d))
        rw [swap_on _ re,hc,show perm a b M u d=Equiv.swap a b d by simp [perm,hu],ink_swap]
        rfl
      · change (outside c _ _ _).col _ _=some (L.ink (perm a b Mᶜ u d))
        rw [show perm a b Mᶜ u d=d by simp [perm,hu]]
        exact (outside_on _ re).trans hc
    · have re : ¬(c.kempeGraph (L.ink a) (L.ink b)).Reachable (L.node r) (L.node u) :=
        fun q => hu ((component_mem ..).mpr q)
      cases out
      · change (c.kempeSwap _ _ _).col _ _=some (L.ink (perm a b M u d))
        simpa only [perm,ite_eq_right hu] using (swap_off _ re).trans hc
      · change (outside c _ _ _).col _ _=some (L.ink (perm a b Mᶜ u d))
        rw [outside_off _ re,hc,show perm a b Mᶜ u d=Equiv.swap a b d by simp [perm,hu],ink_swap]
        rfl
  have free {u : Port} {d : Tone} (hc : c.IsFree (L.node u) (L.ink d)) :
      f.IsFree (L.node u) (L.ink (perm a b K u d)) := by
    by_cases hu : u∈M
    · have re := (component_mem ..).mp hu
      cases out <;> simp [f,K,perm,hu,M] at *
      all_goals first | exact (outside_free_on re _).mpr hc |
        rw [ink_swap]; exact (c.isFree_kempeSwap_of_reachable _ _ re _).mpr (by simpa using hc)
    · have re : ¬(c.kempeGraph (L.ink a) (L.ink b)).Reachable (L.node r) (L.node u) :=
        fun q => hu ((component_mem ..).mpr q)
      cases out <;> simp [f,K,perm,hu,M] at *
      all_goals first | exact (c.isFree_kempeSwap_of_not_reachable _ _ re _).mpr hc |
        rw [ink_swap]; exact (outside_free_off re _).mpr (by simpa using hc)
  refine ⟨f,⟨?_,?_,?_⟩⟩
  · cases out
    · exact h.hole.swap ..
    · exact h.hole.outside ..
  · intro e he
    obtain ⟨e',mem,rfl⟩ := List.mem_map.mp he
    exact edge (h.edge _ mem)
  · intro p hp
    obtain ⟨p',mem,rfl⟩ := List.mem_map.mp hp
    exact free (h.free _ mem)

end Overfull.CaoChen.Board

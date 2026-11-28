import Overfull.CaoChenArms

/-! A large set of distinct terminal colors yields a rainbow fork whose
five colors are missing at the original low vertex. -/
namespace Overfull.CaoChen
open Finset SimpleGraph LeanPool.Vizing
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

structure Rainbow (k : ℕ) (c : PEC G (Fin G.maxDegree)) (x y z : V) (α : Fin G.maxDegree)
    extends Arms G k 2 c x y z where
  terminal_free : ∀ i, c.IsFree x (terminal i)
  cross_free : ∀ i j, i≠j → c.IsFree (tip i) (terminal j)
  terminal_off : ∀ i, terminal i≠α
  terminal_stem : ∀ i j, terminal i≠stem j

def two {I : Type} (i j : I) (ne : i≠j) : Fin 2 ↪ I where
  toFun a := if a=0 then i else j
  inj' := by
    intro a b eq
    by_cases a0 : a=0 <;> by_cases b0 : b=0
    · exact a0.trans b0.symm
    · exact (ne (by simpa [a0,b0] using eq)).elim
    · exact (ne (by simpa [a0,b0] using eq.symm)).elim
    · omega

theorem two_mem {I : Type} {i j : I} (ne : i≠j) (a : Fin 2) :
    two i j ne a=i ∨ two i j ne a=j := by
  change (if a=0 then i else j)=i ∨ (if a=0 then i else j)=j
  by_cases h : a=0 <;> simp [h]

private theorem independent_pair {I : Type} [Fintype I] (Bad : I → I → Prop) [DecidableRel Bad]
    {r : ℕ} (diagonal : ∀ i, Bad i i) (row : ∀ i, (univ.filter (Bad i)).card≤r)
    (room : 2*r<Fintype.card I) : ∃ i j, i≠j ∧ ¬Bad i j ∧ ¬Bad j i := by
  classical
  by_contra! impossible
  have cover (i j : I) : Bad i j ∨ Bad j i := by
    by_cases eq : i=j
    · exact Or.inl (eq ▸ diagonal _)
    · by_cases ij : Bad i j
      · exact Or.inl ij
      · exact Or.inr (impossible i j eq ij)
  let m (i j : I) : ℕ := if Bad i j then 1 else 0
  have hit (i j : I) : 1≤m i j+m j i := by
    rcases cover i j with h|h <;> simp [m,h]
  have weight (i : I) : ∑ j,m i j≤r := by simpa [m,←sum_filter] using row i
  have all := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun j _ => hit i j))
  simp only [sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one] at all
  rw [sum_comm (f:=fun i j => m j i)] at all
  have lim := sum_le_sum (s:=univ) (fun i _ => weight i)
  simp only [sum_const,card_univ,smul_eq_mul] at lim
  have strict := Nat.mul_lt_mul_of_pos_left room (by omega : 0<Fintype.card I)
  nlinarith

private theorem choose_pair {k q : ℕ} {c : PEC G (Fin G.maxDegree)} {x y z : V}
    (P : Arms G k q c x y z) {α : Fin G.maxDegree} (T : Finset (Fin G.maxDegree))
    (mem : ∀ b∈T, b∈univ.image P.terminal ∧ c.IsFree x b ∧ b≠α)
    (room : 2*(k+1)<T.card) : Nonempty (Rainbow G k c x y z α) := by
  classical
  have occurrence (a : T) : ∃ i, P.terminal i=a.val := by
    simpa using (mem a a.property).1
  let id (a : T) := (occurrence a).choose
  have actual (a : T) : P.terminal (id a)=a.val := (occurrence a).choose_spec
  have inject : Function.Injective id := fun a b eq =>
    Subtype.ext ((actual a).symm.trans ((congrArg P.terminal eq).trans (actual b)))
  let Bad (a b : T) := ¬c.IsFree (P.tip (id a)) b.val ∨ b.val=P.stem (id a)
  have self (a : T) : Bad a a := Or.inl (fun miss => miss _ (by
    rw [c.col_symm,←actual a]; exact P.second _))
  have cap (a : T) : (univ.filter (Bad a)).card≤k+1 := by
    let v := P.tip (id a)
    let F := insert (P.stem (id a)) (missing c v)ᶜ
    have h := card_le_card_of_injOn (fun b : T => b.val) (s:=univ.filter (Bad a)) (t:=F) (by
      intro b hb
      rcases (mem_filter.mp hb).2 with absent|eq
      · exact mem_insert_of_mem (mem_compl.mpr (fun has => absent ((mem_missing c _ _).mp has)))
      · exact mem_insert.mpr (Or.inl eq)) Subtype.val_injective.injOn
    exact h.trans ((card_insert_le ..).trans (by
      have used := (used_le_degree c v).trans (P.tip_low (id a)).le
      omega))
  obtain ⟨a,b,ne,h,k'⟩ := independent_pair Bad self cap (by simpa using room)
  let s := two a b ne
  let idx : Fin 2 ↪ Fin q := s.trans ⟨id,inject⟩
  have val (i : Fin 2) : P.terminal (idx i)=(s i).val := actual _
  have apart {i j : Fin 2} (ij : i≠j) : ¬Bad (s i) (s j) := by
    have d := s.injective.ne ij
    rcases two_mem ne i with hi|hi <;> rcases two_mem ne j with hj|hj
    · exact (d (hi.trans hj.symm)).elim
    · rw [show s i=a from hi,show s j=b from hj]
      exact h
    · rw [show s i=b from hi,show s j=a from hj]
      exact k'
    · exact (d (hi.trans hj.symm)).elim
  refine ⟨⟨⟨idx.trans P.inner,idx.trans P.tip,fun i => P.stem (idx i),fun i => (s i).val,
    fun i => P.first _,fun i => (P.second (idx i)).trans (congrArg some (val i)),
    fun i => P.stem_free _,fun i => P.inner_ne _,fun i => P.tip_low _,fun i => P.tip_out _⟩,
    fun i => (mem _ (s i).property).2.1,?_,fun i => (mem _ (s i).property).2.2,?_⟩⟩
  · intro i j ij
    by_contra no
    exact apart ij (Or.inl no)
  · intro i j eq
    by_cases same : i=j
    · subst j
      have first : c.col (P.inner (idx i)) z=some (s i).val :=
        (c.col_symm ..).trans ((P.first _).trans (congrArg some eq.symm))
      have second := (P.second (idx i)).trans (congrArg some (val i))
      have clash := c.col_proper second first
      exact (P.tip_out _).2 (by rw [clash]; exact mem_insert_self ..)
    · exact apart (Ne.symm same) (Or.inr eq)

theorem rainbow_of_distinct {k q : ℕ} {c : PEC G (Fin G.maxDegree)} {x y z : V}
    (P : Arms G k q c x y z) (α : Fin G.maxDegree) (low : G.degree x≤k)
    (many : 3*k+3<(univ.image P.terminal).card) : Nonempty (Rainbow G k c x y z α) := by
  classical
  let R := univ.image P.terminal
  let F := insert α (missing c x)ᶜ
  apply choose_pair G P (R \ F)
  · intro a ha
    obtain ⟨mem,off⟩ := mem_sdiff.mp ha
    have good : a∈missing c x := by
      by_contra h
      exact off (mem_insert_of_mem (mem_compl.mpr h))
    exact ⟨mem,(mem_missing c _ _).mp good,fun eq => off (mem_insert.mpr (Or.inl eq))⟩
  · have bound : F.card≤k+1 := (card_insert_le ..).trans (by
      have cap := (used_le_degree c x).trans low
      omega)
    have sub : R ⊆ (R \ F) ∪ F := fun a ha => by
      by_cases h : a∈F
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨ha,h⟩)
    have h := (card_le_card sub).trans (card_union_le ..)
    change 3*k+3<R.card at many
    omega

end Overfull.CaoChen

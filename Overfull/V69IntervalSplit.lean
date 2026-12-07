import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! Binary run-length lists for the palette in Theorem 13.5. Splitting at
one endpoint creates at most one new run and never iterates over colors.
Expansion is a specification used only in proofs. -/

namespace Overfull.V69.Intervals

abbrev Runs (α : Type*) := List (α × ℕ)

def width {α : Type*} : Runs α → ℕ
  | [] => 0
  | (_,k)::t => k + width t

def expand {α : Type*} : Runs α → List α
  | [] => []
  | (x,k)::t => List.replicate k x ++ expand t

@[simp] theorem length_expand {α : Type*} (L : Runs α) : (expand L).length = width L := by
  induction L with
  | nil => rfl
  | cons h t ih => rcases h with ⟨x,k⟩; simp [expand,width,ih]

@[simp] theorem expand_append {α : Type*} (L R : Runs α) : expand (L ++ R) = expand L ++ expand R := by
  induction L with
  | nil => rfl
  | cons h t ih => rcases h with ⟨x,k⟩; simp [expand,ih,List.append_assoc]

def splitAt {α : Type*} (n : ℕ) : Runs α → Runs α × Runs α
  | [] => ([],[])
  | (x,k)::t =>
    if n = 0 then ([],(x,k)::t)
    else if n < k then ([(x,n)],(x,k-n)::t)
    else let rest := splitAt (n-k) t
         ((x,k)::rest.1,rest.2)

theorem split_spec {α : Type*} (L : Runs α) (n : ℕ) :
    expand (splitAt n L).1 ++ expand (splitAt n L).2 = expand L ∧
    width (splitAt n L).1 = min n (width L) ∧
    (splitAt n L).1.length + (splitAt n L).2.length ≤ L.length+1 := by
  induction L generalizing n with
  | nil => simp [splitAt,expand,width]
  | cons h t ih =>
    obtain ⟨x,k⟩ := h
    by_cases zero : n=0
    · subst n; simp [splitAt,expand,width]
    by_cases small : n<k
    · simp [splitAt,zero,small,expand,width,show n ≤ k+width t by omega]
      constructor
      · rw [← List.append_assoc,List.replicate_append_replicate,show n+(k-n)=k by omega]
      · omega
    · obtain ⟨agree,sz,count⟩ := ih (n-k)
      simp only [splitAt,zero,small,ite_false,expand,width,List.length_cons,List.append_assoc,agree,true_and,sz]
      omega

theorem split_lists {α : Type*} (L : Runs α) (n : ℕ) :
    expand (splitAt n L).1 = (expand L).take n ∧ expand (splitAt n L).2 = (expand L).drop n := by
  obtain ⟨join,sz,_⟩ := split_spec L n
  let A := expand (splitAt n L).1
  let B := expand (splitAt n L).2
  have count : A.length = min n (expand L).length := by simpa [A] using sz
  change A = _ ∧ B = _
  have take := congrArg (List.take A.length) join
  have drop := congrArg (List.drop A.length) join
  change (A++B).take A.length = _ at take
  change (A++B).drop A.length = _ at drop
  simp only [List.take_left,List.drop_left] at take drop
  by_cases le : n ≤ (expand L).length
  · rw [min_eq_left le] at count
    exact ⟨count ▸ take,count ▸ drop⟩
  · rw [min_eq_right (by omega)] at count
    rw [count,List.take_length] at take
    rw [count,List.drop_length] at drop
    rw [List.take_of_length_le (by omega),List.drop_of_length_le (by omega)]
    exact ⟨take,drop⟩

def mapRuns {α β : Type*} (f : α → β) (L : Runs α) : Runs β :=
  L.map (fun x => (f x.1,x.2))

@[simp] theorem expand_map {α β : Type*} (f : α → β) (L : Runs α) :
    expand (mapRuns f L) = (expand L).map f := by
  induction L with
  | nil => rfl
  | cons h t ih =>
    rcases h with ⟨x,k⟩
    simp [mapRuns,expand] at ih ⊢
    rw [ih]

def overlay {α : Type*} (lo len : ℕ) (f : α → α) (L : Runs α) : Runs α :=
  let p := splitAt lo L
  let q := splitAt len p.2
  p.1 ++ mapRuns f q.1 ++ q.2

theorem overlay_spec {α : Type*} (lo len : ℕ) (f : α → α) (L : Runs α) :
    expand (overlay lo len f L) = (expand L).take lo ++ (((expand L).drop lo).take len).map f ++
      ((expand L).drop lo).drop len ∧ (overlay lo len f L).length ≤ L.length+2 := by
  have p := split_lists L lo
  have q := split_lists (splitAt lo L).2 len
  have a := (split_spec L lo).2.2
  have b := (split_spec (splitAt lo L).2 len).2.2
  constructor
  · simp only [overlay,expand_append,expand_map,q.1,q.2,p.1,p.2]
  · simp only [overlay,List.length_append,mapRuns,List.length_map]
    omega

end Overfull.V69.Intervals

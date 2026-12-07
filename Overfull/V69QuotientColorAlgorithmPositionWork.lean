import Overfull.V69QuotientColorAlgorithmSweeps

/-! Window queries in the placement step. We charge a fresh bad-position computation
at each endpoint query, so the bound also applies without caching the placements. -/

namespace Overfull.V69.QuotientColor

open Finset Cover Intervals

variable {n : ℕ}

/-- The two splits and the mass scan used by a binary window query. -/
def countedWindow (u : Fin n) (lo len : ℕ) (L : Runs (Row n)) : ℕ × ℕ :=
  let p := splitAt lo L
  let q := splitAt len p.2
  (mass (fun M => if touches u M then 1 else 0) q.1,
    splitVisits lo L + splitVisits len p.2 + q.1.length)

theorem countedWindow_spec (u : Fin n) (lo len : ℕ) (L : Runs (Row n)) :
    (countedWindow u lo len L).1 = windowLoad u lo len L ∧
    (countedWindow u lo len L).2 ≤ 3*(L.length+2) := by
  refine ⟨rfl,?_⟩
  have p := (split_spec L lo).2.2
  have q := (split_spec (splitAt lo L).2 len).2.2
  have v := splitVisits_le L lo
  have w := splitVisits_le (splitAt lo L).2 len
  dsimp only [countedWindow]
  omega

/-- Each row gives the load and inspected run count for one possible partner position. -/
def loadRow (k r : ℕ) (S : Finset (Fin n)) (L : Runs (Row n)) (i : Fin (slots k S)) : ℕ × ℕ :=
  ∑ u : Outside S, countedWindow u.val ((i+firstPos k S u).val*r) r L

theorem loadRow_spec (k r : ℕ) (S : Finset (Fin n)) (L : Runs (Row n)) (i : Fin (slots k S)) :
    (loadRow k r S L i).1 = load (fun u : Outside S => roundLoads L r (slots k S) u.val) (firstPos k S) i ∧
    (loadRow k r S L i).2 ≤ Sᶜ.card*(3*(L.length+2)) := by
  constructor
  · simp [loadRow,load,Prod.fst_sum,(countedWindow_spec ..).1,roundLoads]
  · simp only [loadRow,Prod.snd_sum]
    calc
      _ ≤ ∑ _u : Outside S, 3*(L.length+2) := sum_le_sum fun u _ => (countedWindow_spec ..).2
      _ = _ := by simp [Outside]

/-- Compute all the bad flags and their window costs with one row per position. -/
def countedBad (k D r : ℕ) (S : Finset (Fin n)) (L : Runs (Row n)) :
    Finset (Fin (slots k S)) × ℕ :=
  let rows := (List.finRange (slots k S)).map (fun i => (i,loadRow k r S L i))
  (((rows.filter (fun w => D < k*w.2.1)).map Prod.fst).toFinset,(rows.map (fun w => w.2.2)).sum)

theorem countedBad_spec (k D r : ℕ) (S : Finset (Fin n)) (L : Runs (Row n)) :
    (countedBad k D r S L).1 =
      badPositions (fun u : Outside S => roundLoads L r (slots k S) u.val) (firstPos k S) D k ∧
    (countedBad k D r S L).2 ≤ slots k S*(Sᶜ.card*(3*(L.length+2))) := by
  constructor
  · ext i
    simp [countedBad,badPositions,List.mem_map,List.mem_filter,(loadRow_spec ..).1]
  · let T := (List.finRange (slots k S)).map (fun i => (loadRow k r S L i).2)
    have each (x : ℕ) (member : x ∈ T) : x ≤ Sᶜ.card*(3*(L.length+2)) := by
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp member
      exact (loadRow_spec ..).2
    simpa [countedBad,T,List.map_map,Function.comp_def] using T.sum_le_length_nsmul _ each

def countedPosition (k D r : ℕ) (S : Finset (Fin n)) (L : Runs (Row n)) (v : Fin n) :
    Fin (slots k S) × ℕ :=
  if h : v ∈ Sᶜ then
    let B := countedBad k D r S L
    (relocate (firstPos k S) B.1 ⟨v,h⟩,B.2)
  else (0,0)

theorem countedPosition_spec (k D r : ℕ) (S : Finset (Fin n)) (L : Runs (Row n)) (v : Fin n) :
    (countedPosition k D r S L v).1 = positions k D r S L v ∧
    (countedPosition k D r S L v).2 ≤ slots k S*(Sᶜ.card*(3*(L.length+2))) := by
  unfold countedPosition positions
  split
  · exact ⟨congrArg (fun B => relocate (firstPos k S) B _) (countedBad_spec k D r S L).1,
      (countedBad_spec k D r S L).2⟩
  · simp

variable {s : ℕ}

def countedRound (z : Fin n → Fin s × ℕ) : Pair n → Fin s × ℕ :=
  Sym2.lift ⟨fun a b => z a+z b,fun _ _ => add_comm ..⟩

theorem countedRound_spec (z : Fin n → Fin s × ℕ) (pos : Fin n → Fin s) {d : ℕ}
    (ok : ∀ a, (z a).1 = pos a ∧ (z a).2 ≤ d) (p : Pair n) :
    (countedRound z p).1 = roundOf pos p ∧ (countedRound z p).2 ≤ 2*d := by
  induction p using Sym2.inductionOn with
  | _ a b =>
    change (z a).1+(z b).1 = pos a+pos b ∧ (z a).2+(z b).2 ≤ 2*d
    rw [(ok a).1,(ok b).1]
    exact ⟨rfl,by have := (ok a).2; have := (ok b).2; omega⟩

/-- The round assignment pass, instrumented just for the window visits of its round lookups. -/
def paintWithPositions (L : Runs (Row n)) (r : ℕ) (z : Fin n → Fin s × ℕ) (ν : Pair n → ℕ) :
    List (Pair n) → Runs (Row n × Row n) × ℕ
  | [] => (mapRuns (fun M => (M,∅)) L,0)
  | p :: ps =>
    let t := paintWithPositions L r z ν ps
    let j := countedRound z p
    (overlay (j.1.val*r) (ν p) (addAt p) t.1,t.2+j.2)

theorem paintWithPositions_spec (L : Runs (Row n)) (r : ℕ) (z : Fin n → Fin s × ℕ)
    (pos : Fin n → Fin s) {d : ℕ} (ok : ∀ a, (z a).1 = pos a ∧ (z a).2 ≤ d)
    (ν : Pair n → ℕ) (ps : List (Pair n)) :
    (paintWithPositions L r z ν ps).1 = paint L r pos ν ps ∧
    (paintWithPositions L r z ν ps).2 ≤ ps.length*(2*d) := by
  induction ps with
  | nil => simp [paintWithPositions,paint]
  | cons p ps ih =>
    have round := countedRound_spec z pos ok p
    simp only [paintWithPositions,paint,ih.1,round.1,List.length_cons,Nat.add_mul,one_mul]
    exact ⟨True.intro,Nat.add_le_add ih.2 round.2⟩

theorem placement_window_visits (L : Runs (Row n)) (k D r : ℕ) (S : Finset (Fin n))
    (ν : Pair n → ℕ) {H b : ℕ} (small : S.card ≤ H) (runs : L.length ≤ b) :
    (paintWithPositions L r (countedPosition k D r S L) ν (pairs n)).2 ≤
      (n*n)*(2*((n+k*H+1)*(n*(3*(b+2))))) := by
  have size : (pairs n).length ≤ n*n := (List.dedup_sublist (BoundedOrder.pairs n)).length_le.trans_eq
    (BoundedOrder.dimensions (fun _ : Pair n => 0)).1
  have U : Sᶜ.card ≤ n := by simpa using card_le_univ Sᶜ
  apply (paintWithPositions_spec _ _ _ _ (countedPosition_spec k D r S L) _ _).2.trans
  apply Nat.mul_le_mul size
  apply Nat.mul_le_mul_left
  exact Nat.mul_le_mul (slot_limit k S H small)
    (Nat.mul_le_mul U (Nat.mul_le_mul_left _ (Nat.add_le_add_right runs _)))

/-- Every row scanned by a forbidden-color lookup has at most n² support pairs,
including intermediate rows. -/
theorem row_pair_bound (M : Row n) : M.card ≤ n*n := by
  have sub : M ⊆ (BoundedOrder.pairs n).toFinset := fun p _ =>
    List.mem_toFinset.mpr (BoundedOrder.mem_pairs p)
  exact (card_le_card sub).trans ((List.toFinset_card_le _).trans_eq
    (BoundedOrder.dimensions (fun _ : Pair n => 0)).1)

end Overfull.V69.QuotientColor

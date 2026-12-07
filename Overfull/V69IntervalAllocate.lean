import Overfull.V69IntervalSplit

/-! First-fit assignment to an eligible set of palette runs. Whole runs
are changed in place. At most one run splits per parallel class. -/

namespace Overfull.V69.Intervals

variable {α : Type*}

def mass (f : α → ℕ) : Runs α → ℕ
  | [] => 0
  | (x,k)::t => k * f x + mass f t

def supply (ok : α → Bool) (L : Runs α) := mass (fun x => if ok x then 1 else 0) L

def allocate (ok : α → Bool) (add : α → α) (n : ℕ) : Runs α → Runs α
  | [] => []
  | (x,k)::t =>
    if n = 0 then (x,k)::t
    else if ok x then
      if n < k then (add x,n)::(x,k-n)::t else (add x,k)::allocate ok add (n-k) t
    else (x,k)::allocate ok add n t

theorem allocation_length (ok : α → Bool) (add : α → α) (L : Runs α) (n : ℕ) :
    (allocate ok add n L).length ≤ L.length+1 := by
  induction L generalizing n with
  | nil => simp [allocate]
  | cons h t ih =>
    obtain ⟨x,k⟩ := h
    simp only [allocate]
    split <;> try simp
    split
    · split
      · simp
      · simpa only [List.length_cons,Nat.add_le_add_iff_right] using Nat.add_le_add_right (ih (n-k)) 1
    · simpa only [List.length_cons,Nat.add_le_add_iff_right] using Nat.add_le_add_right (ih n) 1

theorem allocation_mass (ok : α → Bool) (add : α → α) (f : α → ℕ) (d : ℕ)
    (gain : ∀ x, ok x = true → f (add x) = f x + d) (L : Runs α) (n : ℕ) :
    mass f (allocate ok add n L) = mass f L + min n (supply ok L)*d := by
  induction L generalizing n with
  | nil => simp [allocate,mass,supply]
  | cons h t ih =>
    obtain ⟨x,k⟩ := h
    by_cases zero : n = 0
    · subst n; simp [allocate]
    cases hit : ok x with
    | false =>
      simp only [allocate,zero,ite_false,hit,Bool.false_eq_true,mass]
      rw [ih n]
      simp [supply,mass,hit,Nat.add_assoc]
    | true =>
      have avail : supply ok ((x,k)::t) = k + supply ok t := by simp [supply,mass,hit]
      by_cases small : n<k
      · simp only [allocate,zero,hit,small,ite_false,ite_true,mass,gain x hit,avail,min_eq_left (by omega : n ≤ k+supply ok t)]
        have sum : n*f x + (k-n)*f x = k*f x := by rw [←Nat.add_mul,show n+(k-n)=k by omega]
        rw [Nat.mul_add]
        omega
      · simp only [allocate,zero,hit,small,ite_false,ite_true,mass,gain x hit,avail,ih (n-k)]
        have m : min n (k+supply ok t) = k+min (n-k) (supply ok t) := by omega
        rw [m,Nat.add_mul,Nat.mul_add]
        omega

theorem allocation_rows (ok : α → Bool) (add : α → α) (P : α → Prop)
    (closed : ∀ x, ok x = true → P x → P (add x)) (L : Runs α) (valid : ∀ r ∈ L, P r.1) (n : ℕ) :
    ∀ r ∈ allocate ok add n L, P r.1 := by
  induction L generalizing n with
  | nil => simp [allocate]
  | cons h t ih =>
    obtain ⟨x,k⟩ := h
    have old := valid (x,k) (List.mem_cons_self ..)
    have tail (r) (hr : r ∈ t) := valid r (List.mem_cons_of_mem _ hr)
    simp only [allocate]
    split
    · exact valid
    split
    next hit =>
      have new := closed x hit old
      split
      · simpa only [List.forall_mem_cons] using And.intro new (And.intro old tail)
      · simpa only [List.forall_mem_cons] using And.intro new (ih tail (n-k))
    · simpa only [List.forall_mem_cons] using And.intro old (ih tail n)

end Overfull.V69.Intervals

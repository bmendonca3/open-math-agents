import Mathlib

/-! The nested-choice counting lemma used in the displacement permutation proofs.
Process rows in order of increasing allowed column sets. An assignment is a list of
column choices, in row order, with every column used at most once. -/
namespace OMA.NestedChoices

variable {α : Type*} [DecidableEq α]

def assignments (used : Finset α) : List (Finset α) → Finset (List α)
  | [] => {[]}
  | r :: rs => (r \ used).biUnion fun x =>
      (assignments (insert x used) rs).image (List.cons x)

/-- A specification independent of the enumeration algorithm. -/
theorem mem_assignments {used : Finset α} {rs : List (Finset α)} {xs : List α} :
    xs ∈ assignments used rs ↔
      xs.Nodup ∧ (∀ x ∈ xs, x ∉ used) ∧ List.Forall₂ (fun x r => x ∈ r) xs rs := by
  induction rs generalizing xs used with
  | nil => cases xs <;> simp [assignments]
  | cons r rs ih =>
    cases xs with
    | nil => simp [assignments]
    | cons x xs =>
      simp [assignments, ih, List.nodup_cons, List.forall₂_cons]
      grind

/-- Product of the successive available-column counts. -/
def factors (k : ℕ) : List (Finset α) → ℕ
  | [] => 1
  | r :: rs => (r.card - k) * factors (k + 1) rs

theorem card_assignments (rs : List (Finset α)) (used : Finset α)
    (nested : rs.Pairwise (· ⊆ ·)) (available : ∀ r ∈ rs, used ⊆ r) :
    (assignments used rs).card = factors used.card rs := by
  induction rs generalizing used with
  | nil => simp [assignments, factors]
  | cons r rs ih =>
    obtain ⟨subsets, tail⟩ := List.pairwise_cons.mp nested
    rw [assignments, Finset.card_biUnion]
    · calc
        _ = ∑ _x ∈ r \ used, factors (used.card + 1) rs := by
          apply Finset.sum_congr rfl
          intro x hx
          obtain ⟨xr, xu⟩ := Finset.mem_sdiff.mp hx
          rw [Finset.card_image_of_injective _ (by intro l m h; exact (List.cons.inj h).2)]
          rw [ih (insert x used) tail, Finset.card_insert_of_notMem xu]
          intro s hs
          exact Finset.insert_subset (subsets s hs xr) (available s (by simp [hs]))
        _ = _ := by
          simp [factors, Finset.card_sdiff_of_subset (available r (by simp))]
    · intro x hx y hy hxy
      apply Finset.disjoint_left.mpr
      intro l hlx hly
      obtain ⟨l₁, _, rfl⟩ := Finset.mem_image.mp hlx
      obtain ⟨l₂, _, he⟩ := Finset.mem_image.mp hly
      exact hxy (List.cons.inj he).1.symm

/-- For a top row the displacement condition forces the column to its right. -/
theorem top_displacement {n i j : ℕ} (hi : i < n) :
    (n : ℤ) ≤ |(j : ℤ) - (i : ℤ)| ↔ n + i ≤ j := by
  rw [le_abs']
  omega

/-- Allowed columns of the first n rows, processed from the most restricted row down. -/
def topRows (n : ℕ) (columns : Finset ℕ) : List (Finset ℕ) :=
  (List.range n).reverse.map fun i => columns.filter (fun j => n + i ≤ j)

/-- Exact product count of admissible top-row injections into any selected columns. -/
theorem top_count (n : ℕ) (columns : Finset ℕ) :
    (assignments ∅ (topRows n columns)).card = factors 0 (topRows n columns) := by
  apply card_assignments
  · rw [topRows, List.pairwise_map, List.pairwise_reverse]
    apply List.pairwise_lt_range.imp
    intro i j hij c hc
    simp only [Finset.mem_filter] at hc ⊢
    exact ⟨hc.1, by omega⟩
  · simp

/-- High columns in the zero-based indexing of the permutation board. -/
def high (n : ℕ) := Finset.Ico (n + 2) (2 * n + 2)

theorem high_filtered (n i : ℕ) :
    ((high n).filter fun j => n + i ≤ j).card = (2*n+2) - max (n+2) (n+i) := by
  have h : (high n).filter (fun j => n+i ≤ j) = Finset.Ico (max (n+2) (n+i)) (2*n+2) := by
    ext x
    simp [high, and_comm]
  rw [h, Nat.card_Ico]

private def highRows (n m : ℕ) :=
  (List.range m).reverse.map fun i => (high n).filter (fun j => n+i ≤ j)

private theorem highRows_succ (n m : ℕ) : highRows n (m+1) =
    ((high n).filter fun j => n + m ≤ j) :: highRows n m := by
  simp [highRows, List.range_succ]

private theorem high_factors (n m : ℕ) (h : m + 2 ≤ n) :
    factors (n - (m + 2)) (highRows n (m + 2)) = 2 * 3 ^ m := by
  induction m with
  | zero =>
    rw [highRows_succ, factors, highRows_succ, factors]
    rw [high_filtered, high_filtered]
    have first : 2*n+2 - max (n+2) (n+1) - (n-(0+2)) = 2 := by omega
    have second : 2*n+2 - max (n+2) (n+0) - (n-(0+2)+1) = 1 := by omega
    rw [first, second]
    rfl
  | succ m ih =>
    rw [highRows_succ, factors, high_filtered]
    have shift : n - (m + 1 + 2) + 1 = n - (m + 2) := by omega
    rw [shift, ih (by omega)]
    rw [Nat.max_eq_right (by omega)]
    have three : 2 * n + 2 - (n + (m + 1 + 1)) - (n - (m + 1 + 2)) = 3 := by omega
    rw [three, pow_succ]
    ring

/-- The empty flexible-column case of the top-row count in A183245. -/
theorem high_only_count (k : ℕ) :
    (assignments ∅ (topRows (k + 2) (high (k + 2)))).card = 2 * 3 ^ k := by
  rw [top_count]
  simpa [highRows, topRows] using high_factors (k + 2) k (by omega)

end OMA.NestedChoices
#print axioms OMA.NestedChoices.card_assignments
#print axioms OMA.NestedChoices.top_count
#print axioms OMA.NestedChoices.high_only_count
namespace OMA.NestedChoices

private theorem ofFn_valid {n : ℕ} {R : Fin n → Finset (Fin n)} (p : Equiv.Perm (Fin n)) :
    List.ofFn p ∈ assignments ∅ (List.ofFn R) ↔ ∀ i, p i ∈ R i := by
  rw [mem_assignments]
  simp only [List.nodup_ofFn_ofInjective p.injective, Finset.notMem_empty, not_false_eq_true, implies_true,
    true_and, List.forall₂_iff_get, List.length_ofFn, List.get_ofFn]
  constructor
  · intro h i
    exact h i.val (by simpa using i.isLt) (by simpa using i.isLt)
  · intro h i hi _
    exact h ⟨i,by simpa using hi⟩

/-- Row lists count exactly the permutations respecting the given board. -/
theorem permutation_count {n : ℕ} (R : Fin n → Finset (Fin n)) :
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun p => ∀ i, p i ∈ R i)).card =
    (assignments ∅ (List.ofFn R)).card := by
  classical
  apply Finset.card_bij (fun (p : Equiv.Perm (Fin n)) _ => List.ofFn (p : Fin n → Fin n))
  · intro p hp
    exact (ofFn_valid p).2 (Finset.mem_filter.mp hp).2
  · intro p _ q _ he
    exact Equiv.ext (congrFun (List.ofFn_injective he))
  · intro l hl
    obtain ⟨nodup, _, valid⟩ := mem_assignments.mp hl
    have len : l.length = n := by simpa using valid.length_eq
    let f : Fin n → Fin n := fun i => l.get (Fin.cast len.symm i)
    have ofn : List.ofFn f = l := by
      apply List.ext_getElem
      · simpa using len.symm
      · intro i h₁ h₂
        simp [f]
    have inj : Function.Injective f := List.nodup_ofFn.mp (ofn ▸ nodup)
    let p := Equiv.ofBijective f ⟨inj, Finite.surjective_of_injective inj⟩
    have eq : List.ofFn (p : Fin n → Fin n) = l := ofn
    exact ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(ofFn_valid p).1 (eq ▸ hl)⟩,eq⟩
end OMA.NestedChoices
#print axioms OMA.NestedChoices.permutation_count
namespace OMA.FiniteDisplacements
open OMA.NestedChoices

/-- Number of ways to assign the remaining rows injectively to unused columns. -/
def count {α : Type*} [DecidableEq α] (used : Finset α) : List (Finset α) → ℕ
  | [] => 1
  | row :: rows => ∑ j ∈ row \ used, count (insert j used) rows

theorem count_eq {α : Type*} [DecidableEq α] (used : Finset α) (rows : List (Finset α)) :
    (assignments used rows).card = count used rows := by
  induction rows generalizing used with
  | nil => simp [assignments, count]
  | cons r rs ih =>
    rw [assignments, Finset.card_biUnion]
    · unfold count
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.card_image_of_injective _ (by intro l m h; exact (List.cons.inj h).2), ih]
    · intro x hx y hy hxy
      apply Finset.disjoint_left.mpr
      intro l hlx hly
      obtain ⟨l₁, _, rfl⟩ := Finset.mem_image.mp hlx
      obtain ⟨l₂, _, he⟩ := Finset.mem_image.mp hly
      exact hxy (List.cons.inj he).1.symm

def board (m n : ℕ) (i : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun j => (n : ℤ) ≤ |(j.val : ℤ) - (i.val : ℤ)|

theorem displacement_count (m n : ℕ) :
    ((Finset.univ : Finset (Equiv.Perm (Fin m))).filter
      (fun p => ∀ i, (n : ℤ) ≤ |((p i).val : ℤ) - (i.val : ℤ)|)).card =
    count ∅ (List.ofFn (board m n)) := by
  rw [← count_eq, ← permutation_count]
  congr 1
  ext p
  simp [board]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a183246_two :
    ((Finset.univ : Finset (Equiv.Perm (Fin 7))).filter
      (fun p => ∀ i, (2 : ℤ) ≤ |((p i).val : ℤ) - (i.val : ℤ)|)).card = 206 := by
  apply (displacement_count 7 2).trans
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a183247_two :
    ((Finset.univ : Finset (Equiv.Perm (Fin 8))).filter
      (fun p => ∀ i, (2 : ℤ) ≤ |((p i).val : ℤ) - (i.val : ℤ)|)).card = 1708 := by
  apply (displacement_count 8 2).trans
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a183247_three :
    ((Finset.univ : Finset (Equiv.Perm (Fin 10))).filter
      (fun p => ∀ i, (3 : ℤ) ≤ |((p i).val : ℤ) - (i.val : ℤ)|)).card = 13365 := by
  apply (displacement_count 10 3).trans
  decide +kernel
end OMA.FiniteDisplacements
#print axioms OMA.FiniteDisplacements.a183246_two
#print axioms OMA.FiniteDisplacements.a183247_two
#print axioms OMA.FiniteDisplacements.a183247_three

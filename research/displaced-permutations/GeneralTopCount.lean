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

/-- The top-row count for any number of flexible columns. The low-index rows
have individual factors, while the remaining rows have one common factor. -/
theorem general_top_count (n w : ℕ) (hw : w ≤ n) (F V : Finset ℕ)
    (hf : F ⊆ Finset.Ico n (n+w)) (hv : V ⊆ Finset.Ico (2*n) (2*n+w))
    (size : F.card = V.card) :
    (assignments ∅ (topRows n ((Finset.Ico (n+w) (2*n+w) \ V) ∪ F))).card =
    (w+1-F.card)^(n-w) *
      ∏ i ∈ Finset.range w, (i+1-(F.filter (fun j => j < n+i)).card) := by
  let H := Finset.Ico (n+w) (2*n+w)
  let C := (H \ V) ∪ F
  let rows (m : ℕ) := (List.range m).reverse.map fun i => C.filter (fun j => n+i ≤ j)
  have step (m : ℕ) : rows (m+1) = (C.filter (fun j => n+m ≤ j)) :: rows m := by
    simp [rows, List.range_succ]
  have vh : V ⊆ H := by
    intro j hj
    have := Finset.mem_Ico.mp (hv hj)
    apply Finset.mem_Ico.mpr
    omega
  have hc : H.card = n := by simp [H]; omega
  have disj : Disjoint (H \ V) F := by
    apply Finset.disjoint_left.mpr
    intro j h1 h2
    have := (Finset.mem_Ico.mp (Finset.mem_sdiff.mp h1).1).1
    have := (Finset.mem_Ico.mp (hf h2)).2
    omega
  have vc := Finset.card_le_card vh
  have cc : C.card = n := by
    dsimp [C]
    rw [Finset.card_union_of_disjoint disj, Finset.card_sdiff_of_subset vh, hc, size]
    omega
  have early (i : ℕ) (hi : i < w) :
      (C.filter (fun j => n+i ≤ j)).card = n-(F.filter (fun j => j < n+i)).card := by
    have he : C.filter (fun j => n+i ≤ j) = C \ (F.filter (fun j => j < n+i)) := by
      ext j
      simp only [C, Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
      have hj : j ∈ H → n+w ≤ j := fun h => (Finset.mem_Ico.mp h).1
      grind
    rw [he, Finset.card_sdiff_of_subset, cc]
    intro j hj
    exact Finset.mem_union_right _ (Finset.mem_filter.mp hj).1
  have late (i : ℕ) (hi : w ≤ i) (hin : i < n) :
      (C.filter (fun j => n+i ≤ j)).card = (2*n+w-(n+i))-V.card := by
    have he : C.filter (fun j => n+i ≤ j) = Finset.Ico (n+i) (2*n+w) \ V := by
      ext j
      simp only [C, H, Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_Ico]
      have hj : j ∈ F → j < n+w := fun h => (Finset.mem_Ico.mp (hf h)).2
      grind
    rw [he, Finset.card_sdiff_of_subset, Nat.card_Ico]
    intro j hj
    have := Finset.mem_Ico.mp (hv hj)
    apply Finset.mem_Ico.mpr
    omega
  have prefix_count (m : ℕ) (hm : m ≤ w) : factors (n-m) (rows m) =
      ∏ i ∈ Finset.range m, (i+1-(F.filter (fun j => j < n+i)).card) := by
    induction m with
    | zero => simp [rows, factors]
    | succ m ih =>
      rw [step, factors, early m (by omega), Finset.prod_range_succ,
        show n-(m+1)+1 = n-m by omega, ih (by omega), mul_comm]
      congr 1
      omega
  have extend_count (k : ℕ) (hk : k+w ≤ n) : factors (n-(k+w)) (rows (k+w)) =
      (w+1-F.card)^k * ∏ i ∈ Finset.range w, (i+1-(F.filter (fun j => j < n+i)).card) := by
    induction k with
    | zero => simpa using prefix_count w le_rfl
    | succ k ih =>
      rw [show k+1+w = (k+w)+1 by omega, step, factors, late (k+w) (by omega) (by omega),
        show n-(k+w+1)+1 = n-(k+w) by omega, ih (by omega)]
      have eq : 2*n+w-(n+(k+w))-V.card-(n-(k+w+1)) = w+1-F.card := by omega
      rw [eq, pow_succ]
      ring
  rw [top_count]
  simpa [Nat.sub_add_cancel hw, rows, C, H, topRows] using extend_count (n-w) (by omega)
end OMA.NestedChoices
#print axioms OMA.NestedChoices.general_top_count

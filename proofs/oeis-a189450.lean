import OMAStatements.S_oeis_a189450

/-!
# Proof of the conjectures of OEIS A189450

Source: https://oeis.org/A189450
Credit: @bmendonca3

`a n` counts the permutations of the cells of the 2 X n array that move each cell zero or one
space horizontally or diagonally. The conjectures are the generating function
`x (1 + x - 4x^2 + x^3) / ((1 - x)(1 + x)(1 - 4x + x^2))` and the two closed forms.

Outline.
* General part. For a relation `R` on a finite type, `cnt R` is the number of permutations all
  of whose arcs satisfy `R`. `cnt_expand` expands a count along the image `w` of a cell `v`:
  composition with the transposition of `v` and `w` gives the permutations of a contracted
  relation. From it come rules for a cell set `S` in a graph: remove an isolated cell
  (`cnt_isolated`), a cell with one neighbour (`cnt_leaf`), a cell with two neighbours
  (`cnt_two`), and three rules for a forced arc (`cnt_arc_zero`, `cnt_arc_shift`,
  `cnt_arc_step`).
* Array part. All counts are taken inside the array with `N` columns, for cell sets that do not
  use the last columns. `AN N k` is the count for the first `k` columns, `BN N k` adds the lower
  cell of column `k`, and `PN N k` has a forced vertical arc in column `k`. The rules give
  `A (k+2) = B (k+1) + B k + A k`, `B (k+1) = A (k+1) + (A k + B (k-1)) + B k + 2 P k` and
  `P (k+1) = B k + P k`.
* Transfer part. These recursions do not depend on `N`, so `a n` is the first component of an
  explicit linear recursion `st`. This gives `a (n+4) + 4 a (n+1) = 4 a (n+3) + a n` with
  `a 0 = 1, a 1 = 1, a 2 = 5, a 3 = 16`.
* Algebra part. The generating function identity and the closed forms follow from the
  recurrence.
-/

namespace OMA.A189450Proof

open OMA.S_oeis_a189450

section General

variable {α : Type*} [Fintype α] [DecidableEq α]

open Classical in
/-- The number of permutations `σ` such that every arc `p → σ p` satisfies `R`. -/
noncomputable def cnt (R : α → α → Prop) : ℕ :=
  ((Finset.univ : Finset (Equiv.Perm α)).filter (fun σ => ∀ p, R p (σ p))).card

/-- Two relations with the same admissible permutations have the same count. -/
lemma cnt_congr {R R' : α → α → Prop}
    (h : ∀ σ : Equiv.Perm α, (∀ p, R p (σ p)) ↔ ∀ p, R' p (σ p)) : cnt R = cnt R' := by
  unfold cnt
  congr 1
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact h σ

/-- A count splits along two exclusive cases. -/
lemma cnt_split {R Ra Rb : α → α → Prop}
    (h : ∀ σ : Equiv.Perm α, (∀ p, R p (σ p)) ↔ ((∀ p, Ra p (σ p)) ∨ ∀ p, Rb p (σ p)))
    (hd : ∀ σ : Equiv.Perm α, (∀ p, Ra p (σ p)) → ¬ ∀ p, Rb p (σ p)) :
    cnt R = cnt Ra + cnt Rb := by
  classical
  unfold cnt
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact h σ
  · rw [Finset.disjoint_filter]
    intro σ _ ha
    exact hd σ ha

/-- A relation with no admissible permutation has count zero. -/
lemma cnt_zero {R : α → α → Prop} (h : ∀ σ : Equiv.Perm α, ¬ ∀ p, R p (σ p)) : cnt R = 0 := by
  classical
  unfold cnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro σ _
  exact h σ

/-- The relation that is left after the arc `v → w` is used and `v` is contracted into `w`:
`v` becomes a fixed cell, and a cell may move to `w` if it could move to `v` before. -/
def contract (R : α → α → Prop) (v w p q : α) : Prop :=
  (p = v → q = v) ∧ (p ≠ v → q ≠ v ∧ (q = w → R p v) ∧ (q ≠ w → R p q))

open Classical in
/-- The admissible permutations with `σ v = w` correspond to the admissible permutations of the
contracted relation, by composition with the transposition of `v` and `w`. -/
lemma card_fiber (R : α → α → Prop) (v w : α) :
    (((Finset.univ : Finset (Equiv.Perm α)).filter (fun σ => ∀ p, R p (σ p))).filter
      (fun σ => σ v = w)).card = if R v w then cnt (contract R v w) else 0 := by
  split_ifs with hR
  · unfold cnt
    refine Finset.card_nbij' (fun σ => Equiv.swap v w * σ) (fun τ => Equiv.swap v w * τ)
      ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq] at hσ ⊢
      obtain ⟨hσR, hσv⟩ := hσ
      intro p
      simp only [contract, Equiv.Perm.mul_apply]
      by_cases hp : p = v
      · subst hp
        rw [hσv, Equiv.swap_apply_right]
        exact ⟨fun _ => rfl, fun h => absurd rfl h⟩
      · have hne : σ p ≠ w := fun h => hp (σ.injective (h.trans hσv.symm))
        by_cases hq : σ p = v
        · rw [hq, Equiv.swap_apply_left]
          exact ⟨fun h => absurd h hp, fun _ => ⟨fun h => hne (hq.trans h.symm),
            fun _ => hq ▸ hσR p, fun h => absurd rfl h⟩⟩
        · rw [Equiv.swap_apply_of_ne_of_ne hq hne]
          exact ⟨fun h => absurd h hp, fun _ => ⟨hq, fun h => absurd h hne, fun _ => hσR p⟩⟩
    · intro τ hτ
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq] at hτ ⊢
      have hv : τ v = v := (hτ v).1 rfl
      refine ⟨fun p => ?_, by rw [Equiv.Perm.mul_apply, hv, Equiv.swap_apply_left]⟩
      rw [Equiv.Perm.mul_apply]
      by_cases hp : p = v
      · subst hp
        rw [hv, Equiv.swap_apply_left]
        exact hR
      · obtain ⟨h1, h2, h3⟩ := (hτ p).2 hp
        by_cases hq : τ p = w
        · rw [hq, Equiv.swap_apply_right]
          exact h2 hq
        · rw [Equiv.swap_apply_of_ne_of_ne h1 hq]
          exact h3 hq
    · intro σ _
      show Equiv.swap v w * (Equiv.swap v w * σ) = σ
      rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
    · intro τ _
      show Equiv.swap v w * (Equiv.swap v w * τ) = τ
      rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro σ hσ hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    exact hR (hv ▸ hσ v)

/-- Expansion of a count along the image of the cell `v`. -/
lemma cnt_expand (R : α → α → Prop) (v : α) (l : Finset α) (h : ∀ w, R v w ↔ w ∈ l) :
    cnt R = ∑ w ∈ l, cnt (contract R v w) := by
  classical
  have h1 : cnt R = ∑ w, if R v w then cnt (contract R v w) else 0 := by
    rw [← Finset.sum_congr rfl (fun w _ => card_fiber R v w)]
    exact Finset.card_eq_sum_card_fiberwise (fun σ _ => Finset.mem_univ _)
  rw [h1, ← Finset.sum_filter]
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact h w

/-- Reversing every arc does not change the count (pass to the inverse permutation). -/
lemma cnt_flip (R : α → α → Prop) : cnt R = cnt (fun p q => R q p) := by
  classical
  unfold cnt
  refine Finset.card_nbij' (fun σ => σ⁻¹) (fun σ => σ⁻¹) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
    intro p
    have := hσ (σ.symm p)
    rwa [Equiv.apply_symm_apply] at this
  · intro σ hσ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
    intro p
    have := hσ (σ.symm p)
    rwa [Equiv.apply_symm_apply] at this
  · intro σ _
    exact inv_inv σ
  · intro σ _
    exact inv_inv σ

end General

section Graph

variable {α : Type*} [Fintype α] [DecidableEq α] (Adj : α → α → Prop)

/-- The arcs allowed inside the cell set `S`: stay, or move to an adjacent cell of `S`. -/
def RS (S : α → Prop) (p q : α) : Prop := q = p ∨ (S p ∧ S q ∧ Adj p q)

/-- As `RS`, but the cell `x` must move to the cell `y` (a forced arc). -/
def RA (S : α → Prop) (x y p q : α) : Prop := (p = x → q = y) ∧ (p ≠ x → RS Adj S p q)

/-- For the empty cell set, the only permutation is the identity. -/
lemma cnt_empty {S : α → Prop} (h : ∀ p, ¬ S p) : cnt (RS Adj S) = 1 := by
  classical
  unfold cnt
  rw [Finset.card_eq_one]
  refine ⟨1, Finset.eq_singleton_iff_unique_mem.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun p => Or.inl rfl⟩, fun σ hσ => ?_⟩⟩
  ext p
  rcases (Finset.mem_filter.mp hσ).2 p with h1 | h1
  · exact h1
  · exact absurd h1.1 (h p)

/-- A cell with no neighbour in `S` can be removed. -/
lemma cnt_isolated {S S1 : α → Prop} (v : α) (hnb : ∀ w, S w → Adj v w → w = v)
    (h1 : ∀ p, S1 p ↔ S p ∧ p ≠ v) : cnt (RS Adj S) = cnt (RS Adj S1) := by
  refine cnt_congr fun σ => ?_
  simp only [RS]
  constructor
  · intro h p
    have e1 := h p
    have e2 := h v
    have i1 := σ.injective (a₁ := p) (a₂ := v)
    clear h
    grind (splitImp := true)
  · intro h p
    have e1 := h p
    clear h
    grind (splitImp := true)

/-- A cell `v` whose only neighbour in `S` is `u` is fixed or exchanged with `u`. -/
lemma cnt_leaf {S S1 S2 : α → Prop} (v u : α) (hsym : ∀ p q, Adj p q → Adj q p)
    (hv : S v) (hu : S u) (huv : u ≠ v) (hadj : Adj v u)
    (hnb : ∀ w, S w → Adj v w → w = v ∨ w = u)
    (h1 : ∀ p, S1 p ↔ S p ∧ p ≠ v) (h2 : ∀ p, S2 p ↔ S p ∧ p ≠ v ∧ p ≠ u) :
    cnt (RS Adj S) = cnt (RS Adj S1) + cnt (RS Adj S2) := by
  classical
  have hl : ∀ w, RS Adj S v w ↔ w ∈ ({v, u} : Finset α) := by
    intro w
    simp only [RS, Finset.mem_insert, Finset.mem_singleton]
    grind
  rw [cnt_expand (RS Adj S) v {v, u} hl, Finset.sum_pair huv.symm]
  congr 1
  · refine cnt_congr fun σ => ?_
    simp only [contract, RS]
    constructor
    · intro h p
      have e1 := h p
      clear h hl
      grind (splitImp := true)
    · intro h p
      have e1 := h p
      have e2 := h v
      have i1 := σ.injective (a₁ := p) (a₂ := v)
      clear h hl
      grind (splitImp := true)
  · refine cnt_congr fun σ => ?_
    obtain ⟨p₀, hp₀⟩ := σ.surjective u
    simp only [contract, RS]
    constructor
    · intro h p
      have e1 := h p
      have e2 := h v
      have e3 := h p₀
      have i1 := σ.injective (a₁ := p) (a₂ := p₀)
      clear h hl
      grind (splitImp := true)
    · intro h p
      have e1 := h p
      have e2 := h v
      have e3 := h u
      have i1 := σ.injective (a₁ := p) (a₂ := v)
      have i2 := σ.injective (a₁ := p) (a₂ := u)
      clear h hl
      grind (splitImp := true)

/-- The term of the expansion at `v` in which `v` moves to its neighbour `d`, when the
neighbours of `v` are `d` and `u`: either `d` moves to `v`, or `u` does, and then the
contraction leaves the forced arc `u → d`. -/
lemma cnt_contract_nb {S S1 S2 : α → Prop} (v d u : α) (hsym : ∀ p q, Adj p q → Adj q p)
    (hv : S v) (hd : S d) (hu : S u) (hdv : d ≠ v) (huv : u ≠ v) (hud : u ≠ d)
    (hadjd : Adj v d) (hadju : Adj v u)
    (hnb : ∀ w, S w → Adj v w → w = v ∨ w = d ∨ w = u)
    (h1 : ∀ p, S1 p ↔ S p ∧ p ≠ v) (h2 : ∀ p, S2 p ↔ S p ∧ p ≠ v ∧ p ≠ d) :
    cnt (contract (RS Adj S) v d) = cnt (RS Adj S2) + cnt (RA Adj S1 u d) := by
  refine cnt_split (fun σ => ?_) (fun σ => ?_)
  · obtain ⟨p₀, hp₀⟩ := σ.surjective d
    simp only [contract, RS, RA]
    constructor
    · intro h
      have e3 := h p₀
      have e2 := h v
      rcases hnb p₀ (by grind) (by grind) with h0 | h0 | h0
      · grind
      · left
        intro p
        have e1 := h p
        have i1 := σ.injective (a₁ := p) (a₂ := p₀)
        clear h
        grind (splitImp := true)
      · right
        intro p
        have e1 := h p
        have i1 := σ.injective (a₁ := p) (a₂ := p₀)
        clear h
        grind (splitImp := true)
    · rintro (h | h) p
      · have e1 := h p
        have e2 := h v
        have e3 := h d
        have i1 := σ.injective (a₁ := p) (a₂ := v)
        have i2 := σ.injective (a₁ := p) (a₂ := d)
        clear h
        grind (splitImp := true)
      · have e1 := h p
        have e2 := h v
        have e3 := h u
        have i1 := σ.injective (a₁ := p) (a₂ := v)
        have i2 := σ.injective (a₁ := p) (a₂ := u)
        clear h
        grind (splitImp := true)
  · simp only [RS, RA]
    intro ha hb
    have e1 := ha d
    have e2 := hb u
    have i1 := σ.injective (a₁ := u) (a₂ := d)
    clear ha hb
    grind (splitImp := true)

/-- A cell `v` with exactly two neighbours `d` and `u` in `S`. -/
lemma cnt_two {S S1 S2 S3 : α → Prop} (v d u : α) (hsym : ∀ p q, Adj p q → Adj q p)
    (hv : S v) (hd : S d) (hu : S u) (hdv : d ≠ v) (huv : u ≠ v) (hud : u ≠ d)
    (hadjd : Adj v d) (hadju : Adj v u)
    (hnb : ∀ w, S w → Adj v w → w = v ∨ w = d ∨ w = u)
    (h1 : ∀ p, S1 p ↔ S p ∧ p ≠ v) (h2 : ∀ p, S2 p ↔ S p ∧ p ≠ v ∧ p ≠ d)
    (h3 : ∀ p, S3 p ↔ S p ∧ p ≠ v ∧ p ≠ u) :
    cnt (RS Adj S) = cnt (RS Adj S1) + (cnt (RS Adj S2) + cnt (RA Adj S1 u d))
      + (cnt (RS Adj S3) + cnt (RA Adj S1 d u)) := by
  classical
  have hl : ∀ w, RS Adj S v w ↔ w ∈ ({v, d, u} : Finset α) := by
    intro w
    simp only [RS, Finset.mem_insert, Finset.mem_singleton]
    grind
  have hvn : v ∉ ({d, u} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    grind
  have hvv : cnt (contract (RS Adj S) v v) = cnt (RS Adj S1) := by
    refine cnt_congr fun σ => ?_
    simp only [contract, RS]
    constructor
    · intro h p
      have e1 := h p
      clear h hl
      grind (splitImp := true)
    · intro h p
      have e1 := h p
      have e2 := h v
      have i1 := σ.injective (a₁ := p) (a₂ := v)
      clear h hl
      grind (splitImp := true)
  have hnb' : ∀ w, S w → Adj v w → w = v ∨ w = u ∨ w = d := fun w hw hvw => by
    rcases hnb w hw hvw with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  rw [cnt_expand (RS Adj S) v {v, d, u} hl, Finset.sum_insert hvn, Finset.sum_pair hud.symm,
    cnt_contract_nb Adj v d u hsym hv hd hu hdv huv hud hadjd hadju hnb h1 h2,
    cnt_contract_nb Adj v u d hsym hv hu hd huv hdv hud.symm hadju hadjd hnb' h1 h3, hvv]
  omega

/-- A forced arc `x → y` is impossible when no cell of `S` can move to `x`. -/
lemma cnt_arc_zero {S : α → Prop} (x y : α) (hxy : x ≠ y)
    (hnb : ∀ p, S p → Adj p x → p = x) : cnt (RA Adj S x y) = 0 := by
  refine cnt_zero fun σ h => ?_
  obtain ⟨p₀, hp₀⟩ := σ.surjective x
  simp only [RA, RS] at h
  have e1 := h p₀
  have e2 := h x
  clear h
  grind (splitImp := true)

/-- With a forced arc `x → y`, if only `x'` can move to `x`, then contracting `x` leaves the
forced arc `x' → y`. -/
lemma cnt_arc_shift {S S1 : α → Prop} (x y x' : α) (hxy : x ≠ y) (hx' : x' ≠ x)
    (hSx : S x) (hSx' : S x') (hadj : Adj x' x)
    (hnb : ∀ p, S p → Adj p x → p = x ∨ p = x')
    (h1 : ∀ p, S1 p ↔ S p ∧ p ≠ x) : cnt (RA Adj S x y) = cnt (RA Adj S1 x' y) := by
  classical
  have hl : ∀ w, RA Adj S x y x w ↔ w ∈ ({y} : Finset α) := by
    intro w
    simp only [RA, Finset.mem_singleton]
    grind
  rw [cnt_expand (RA Adj S x y) x {y} hl, Finset.sum_singleton]
  refine cnt_congr fun σ => ?_
  obtain ⟨p₀, hp₀⟩ := σ.surjective y
  simp only [contract, RA, RS]
  constructor
  · intro h p
    have e1 := h p
    have e2 := h x
    have e3 := h p₀
    have i1 := σ.injective (a₁ := p) (a₂ := p₀)
    clear h hl
    grind (splitImp := true)
  · intro h p
    have e1 := h p
    have e2 := h x
    have e3 := h x'
    have i1 := σ.injective (a₁ := p) (a₂ := x)
    have i2 := σ.injective (a₁ := p) (a₂ := x')
    clear h hl
    grind (splitImp := true)

/-- With a forced arc `x → y`, the cell `y` (whose neighbours are `x` and `z`) moves back to
`x`, or moves on to `z`, and then contracting `y` leaves the forced arc `x → z`. -/
lemma cnt_arc_step {S S1 S2 : α → Prop} (x y z : α) (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y)
    (hSx : S x) (hSy : S y) (hSz : S z) (hadjx : Adj y x) (hadjz : Adj y z)
    (hnb : ∀ w, S w → Adj y w → w = y ∨ w = x ∨ w = z)
    (h1 : ∀ p, S1 p ↔ S p ∧ p ≠ y) (h2 : ∀ p, S2 p ↔ S p ∧ p ≠ x ∧ p ≠ y) :
    cnt (RA Adj S x y) = cnt (RS Adj S2) + cnt (RA Adj S1 x z) := by
  classical
  have hl : ∀ w, RA Adj S x y y w ↔ w ∈ ({y, x, z} : Finset α) := by
    intro w
    simp only [RA, RS, Finset.mem_insert, Finset.mem_singleton]
    grind
  have hyn : y ∉ ({x, z} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    grind
  have h0 : cnt (contract (RA Adj S x y) y y) = 0 := by
    refine cnt_zero fun σ h => ?_
    simp only [contract, RA, RS] at h
    have e1 := h x
    clear h hl
    grind (splitImp := true)
  rw [cnt_expand (RA Adj S x y) y {y, x, z} hl, Finset.sum_insert hyn, Finset.sum_pair hzx.symm,
    h0, zero_add]
  congr 1
  · refine cnt_congr fun σ => ?_
    simp only [contract, RA, RS]
    constructor
    · intro h p
      have e1 := h p
      have e2 := h x
      have e3 := h y
      have i1 := σ.injective (a₁ := p) (a₂ := x)
      clear h hl
      grind (splitImp := true)
    · intro h p
      have e1 := h p
      have e2 := h x
      have e3 := h y
      have i1 := σ.injective (a₁ := p) (a₂ := x)
      have i2 := σ.injective (a₁ := p) (a₂ := y)
      clear h hl
      grind (splitImp := true)
  · refine cnt_congr fun σ => ?_
    simp only [contract, RA, RS]
    constructor
    · intro h p
      have e1 := h p
      have e2 := h x
      have e3 := h y
      have i1 := σ.injective (a₁ := p) (a₂ := x)
      clear h hl
      grind (splitImp := true)
    · intro h p
      have e1 := h p
      have e2 := h x
      have e3 := h y
      have i1 := σ.injective (a₁ := p) (a₂ := x)
      have i2 := σ.injective (a₁ := p) (a₂ := y)
      clear h hl
      grind (splitImp := true)

/-- The two directions of a forced arc give the same count. -/
lemma cnt_arc_symm {S : α → Prop} (x y : α) (hsym : ∀ p q, Adj p q → Adj q p) :
    cnt (RA Adj S x y) = cnt (RA Adj S y x) := by
  rw [cnt_flip]
  refine cnt_congr fun σ => ?_
  obtain ⟨p₀, hp₀⟩ := σ.surjective x
  simp only [RA, RS]
  constructor
  · intro h p
    have e1 := h p
    have e2 := h p₀
    have i1 := σ.injective (a₁ := p) (a₂ := p₀)
    clear h
    grind (splitImp := true)
  · intro h p
    have e1 := h p
    have e2 := h y
    have i1 := σ.injective (a₁ := p) (a₂ := y)
    clear h
    grind (splitImp := true)

end Graph

section Array

variable {N : ℕ}

/-- The cells of the first `k` columns. -/
def SA (N k : ℕ) (p : Fin 2 × Fin N) : Prop := p.2.val < k

/-- The cells of the first `k` columns and the lower cell of column `k`. -/
def SB (N k : ℕ) (p : Fin 2 × Fin N) : Prop := p.2.val < k ∨ (p.1.val = 1 ∧ p.2.val = k)

/-- The cells of the first `k` columns and the upper cell of column `k`. -/
def ST (N k : ℕ) (p : Fin 2 × Fin N) : Prop := p.2.val < k ∨ (p.1.val = 0 ∧ p.2.val = k)

/-- The cells of the first `k` columns and the lower cells of columns `k` and `k + 1`. -/
def SE (N k : ℕ) (p : Fin 2 × Fin N) : Prop :=
  p.2.val < k ∨ (p.1.val = 1 ∧ (p.2.val = k ∨ p.2.val = k + 1))

lemma step_symm : ∀ p q : Fin 2 × Fin N, Step p q → Step q p := by
  rintro ⟨i, c, hc⟩ ⟨i', c', hc'⟩ h
  simp only [Step, Prod.mk.injEq, Fin.ext_iff] at h ⊢
  omega

/-- The count for the first `k` columns, inside the array with `N` columns. -/
noncomputable def AN (N k : ℕ) : ℕ := cnt (RS (Step (n := N)) (SA N k))

/-- The count for the first `k` columns and the lower cell of column `k`. -/
noncomputable def BN (N k : ℕ) : ℕ := cnt (RS (Step (n := N)) (SB N k))

/-- The count for the first `k + 1` columns with the forced arc from the upper cell of
column `k` to the lower cell of column `k`. -/
noncomputable def PN (N k : ℕ) : ℕ :=
  if h : k < N then cnt (RA (Step (n := N)) (SA N (k + 1)) (0, ⟨k, h⟩) (1, ⟨k, h⟩)) else 0

/-!
The side conditions of the general rules are statements about explicit cells. Each one is
reduced to linear arithmetic on the coordinates, with the two rows as separate cases.
-/

lemma AN_zero : AN N 0 = 1 := by
  refine cnt_empty _ ?_
  all_goals
    simp only [Step, SA, SB, ST, SE, Prod.forall, Fin.forall_iff, Fin.forall_fin_two,
      Prod.mk.injEq, Fin.ext_iff, Fin.mk.injEq, Fin.val_zero, Fin.val_one, ne_eq, true_and,
      and_true, true_or, or_true, false_and, and_false, false_or, or_false, not_true_eq_false,
      not_false_eq_true] <;> omega

lemma BN_zero (h : 0 < N) : BN N 0 = 1 := by
  refine (cnt_isolated (Step (n := N)) (S := SB N 0) (S1 := SA N 0)
    ((1 : Fin 2), (⟨0, h⟩ : Fin N)) ?_ ?_).trans AN_zero
  all_goals
    simp only [Step, SA, SB, ST, SE, Prod.forall, Fin.forall_iff, Fin.forall_fin_two,
      Prod.mk.injEq, Fin.ext_iff, Fin.mk.injEq, Fin.val_zero, Fin.val_one, ne_eq, true_and,
      and_true, true_or, or_true, false_and, and_false, false_or, or_false, not_true_eq_false,
      not_false_eq_true] <;> omega

lemma AN_one (h : 0 < N) : AN N 1 = 1 := by
  refine (cnt_isolated (Step (n := N)) (S := SA N 1) (S1 := SB N 0)
    ((0 : Fin 2), (⟨0, h⟩ : Fin N)) ?_ ?_).trans (BN_zero h)
  all_goals
    simp only [Step, SA, SB, ST, SE, Prod.forall, Fin.forall_iff, Fin.forall_fin_two,
      Prod.mk.injEq, Fin.ext_iff, Fin.mk.injEq, Fin.val_zero, Fin.val_one, ne_eq, true_and,
      and_true, true_or, or_true, false_and, and_false, false_or, or_false, not_true_eq_false,
      not_false_eq_true] <;> omega

lemma ST_zero (h : 0 < N) : cnt (RS (Step (n := N)) (ST N 0)) = 1 := by
  refine (cnt_isolated (Step (n := N)) (S := ST N 0) (S1 := SA N 0)
    ((0 : Fin 2), (⟨0, h⟩ : Fin N)) ?_ ?_).trans AN_zero
  all_goals
    simp only [Step, SA, SB, ST, SE, Prod.forall, Fin.forall_iff, Fin.forall_fin_two,
      Prod.mk.injEq, Fin.ext_iff, Fin.mk.injEq, Fin.val_zero, Fin.val_one, ne_eq, true_and,
      and_true, true_or, or_true, false_and, and_false, false_or, or_false, not_true_eq_false,
      not_false_eq_true] <;> omega

lemma ST_succ {j : ℕ} (h : j + 1 < N) :
    cnt (RS (Step (n := N)) (ST N (j + 1))) = AN N (j + 1) + BN N j := by
  refine cnt_leaf (Step (n := N)) (S := ST N (j + 1)) (S1 := SA N (j + 1)) (S2 := SB N j)
    ((0 : Fin 2), (⟨j + 1, h⟩ : Fin N)) ((0 : Fin 2), (⟨j, by omega⟩ : Fin N)) step_symm
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    simp only [Step, SA, SB, ST, SE, Prod.forall, Fin.forall_iff, Fin.forall_fin_two,
      Prod.mk.injEq, Fin.ext_iff, Fin.mk.injEq, Fin.val_zero, Fin.val_one, ne_eq, true_and,
      and_true, true_or, or_true, false_and, and_false, false_or, or_false, not_true_eq_false,
      not_false_eq_true] <;> omega

lemma AN_succ_succ {j : ℕ} (h : j + 2 ≤ N) : AN N (j + 2) = BN N (j + 1) + BN N j + AN N j := by
  have e1 : AN N (j + 2) = BN N (j + 1) + cnt (RS (Step (n := N)) (SE N j)) := by
    refine cnt_leaf (Step (n := N)) (S := SA N (j + 2)) (S1 := SB N (j + 1)) (S2 := SE N j)
      ((0 : Fin 2), (⟨j + 1, by omega⟩ : Fin N)) ((0 : Fin 2), (⟨j, by omega⟩ : Fin N))
      step_symm ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      simp only [Step, SA, SB, ST, SE, Prod.forall, Fin.forall_iff, Fin.forall_fin_two,
        Prod.mk.injEq, Fin.ext_iff, Fin.mk.injEq, Fin.val_zero, Fin.val_one, ne_eq, true_and,
        and_true, true_or, or_true, false_and, and_false, false_or, or_false, not_true_eq_false,
        not_false_eq_true] <;> omega
  have e2 : cnt (RS (Step (n := N)) (SE N j)) = BN N j + AN N j := by
    refine cnt_leaf (Step (n := N)) (S := SE N j) (S1 := SB N j) (S2 := SA N j)
      ((1 : Fin 2), (⟨j + 1, by omega⟩ : Fin N)) ((1 : Fin 2), (⟨j, by omega⟩ : Fin N))
      step_symm ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      simp only [Step, SA, SB, ST, SE, Prod.forall, Fin.forall_iff, Fin.forall_fin_two,
        Prod.mk.injEq, Fin.ext_iff, Fin.mk.injEq, Fin.val_zero, Fin.val_one, ne_eq, true_and,
        and_true, true_or, or_true, false_and, and_false, false_or, or_false, not_true_eq_false,
        not_false_eq_true] <;> omega
  omega

lemma BN_succ {k : ℕ} (h : k + 1 < N) :
    BN N (k + 1) = AN N (k + 1) + cnt (RS (Step (n := N)) (ST N k)) + BN N k + 2 * PN N k := by
  have hk : k < N := by omega
  have e : BN N (k + 1) = AN N (k + 1)
      + (cnt (RS (Step (n := N)) (ST N k))
        + cnt (RA (Step (n := N)) (SA N (k + 1)) (0, ⟨k, hk⟩) (1, ⟨k, hk⟩)))
      + (BN N k + cnt (RA (Step (n := N)) (SA N (k + 1)) (1, ⟨k, hk⟩) (0, ⟨k, hk⟩))) := by
    refine cnt_two (Step (n := N)) (S := SB N (k + 1)) (S1 := SA N (k + 1)) (S2 := ST N k)
      (S3 := SB N k) ((1 : Fin 2), (⟨k + 1, h⟩ : Fin N)) ((1 : Fin 2), (⟨k, hk⟩ : Fin N))
      ((0 : Fin 2), (⟨k, hk⟩ : Fin N)) step_symm ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      simp only [Step, SA, SB, ST, SE, Prod.forall, Fin.forall_iff, Fin.forall_fin_two,
        Prod.mk.injEq, Fin.ext_iff, Fin.mk.injEq, Fin.val_zero, Fin.val_one, ne_eq, true_and,
        and_true, true_or, or_true, false_and, and_false, false_or, or_false, not_true_eq_false,
        not_false_eq_true] <;> omega
  rw [cnt_arc_symm (Step (n := N)) ((1 : Fin 2), (⟨k, hk⟩ : Fin N))
    ((0 : Fin 2), (⟨k, hk⟩ : Fin N)) step_symm] at e
  unfold PN
  rw [dif_pos hk]
  omega

lemma PN_zero (h : 0 < N) : PN N 0 = 0 := by
  unfold PN
  rw [dif_pos h]
  refine cnt_arc_zero _ _ _ ?_ ?_
  all_goals
    simp only [Step, SA, SB, ST, SE, Prod.forall, Fin.forall_iff, Fin.forall_fin_two,
      Prod.mk.injEq, Fin.ext_iff, Fin.mk.injEq, Fin.val_zero, Fin.val_one, ne_eq, true_and,
      and_true, true_or, or_true, false_and, and_false, false_or, or_false, not_true_eq_false,
      not_false_eq_true] <;> omega

lemma PN_succ {j : ℕ} (h : j + 1 < N) : PN N (j + 1) = BN N j + PN N j := by
  have hj : j < N := by omega
  have e1 : cnt (RA (Step (n := N)) (SA N (j + 2)) (0, ⟨j + 1, h⟩) (1, ⟨j + 1, h⟩))
      = cnt (RA (Step (n := N)) (SB N (j + 1)) (0, ⟨j, hj⟩) (1, ⟨j + 1, h⟩)) := by
    refine cnt_arc_shift (Step (n := N)) (S := SA N (j + 2)) (S1 := SB N (j + 1))
      ((0 : Fin 2), (⟨j + 1, h⟩ : Fin N)) ((1 : Fin 2), (⟨j + 1, h⟩ : Fin N))
      ((0 : Fin 2), (⟨j, hj⟩ : Fin N)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      simp only [Step, SA, SB, ST, SE, Prod.forall, Fin.forall_iff, Fin.forall_fin_two,
        Prod.mk.injEq, Fin.ext_iff, Fin.mk.injEq, Fin.val_zero, Fin.val_one, ne_eq, true_and,
        and_true, true_or, or_true, false_and, and_false, false_or, or_false, not_true_eq_false,
        not_false_eq_true] <;> omega
  have e2 : cnt (RA (Step (n := N)) (SB N (j + 1)) (0, ⟨j, hj⟩) (1, ⟨j + 1, h⟩))
      = BN N j + cnt (RA (Step (n := N)) (SA N (j + 1)) (0, ⟨j, hj⟩) (1, ⟨j, hj⟩)) := by
    refine cnt_arc_step (Step (n := N)) (S := SB N (j + 1)) (S1 := SA N (j + 1)) (S2 := SB N j)
      ((0 : Fin 2), (⟨j, hj⟩ : Fin N)) ((1 : Fin 2), (⟨j + 1, h⟩ : Fin N))
      ((1 : Fin 2), (⟨j, hj⟩ : Fin N)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      simp only [Step, SA, SB, ST, SE, Prod.forall, Fin.forall_iff, Fin.forall_fin_two,
        Prod.mk.injEq, Fin.ext_iff, Fin.mk.injEq, Fin.val_zero, Fin.val_one, ne_eq, true_and,
        and_true, true_or, or_true, false_and, and_false, false_or, or_false, not_true_eq_false,
        not_false_eq_true] <;> omega
  unfold PN
  rw [dif_pos h, dif_pos hj, e1, e2]

/-- The sequence counts the admissible permutations of the whole array. -/
lemma a_eq_AN (N : ℕ) : a N = AN N N := by
  classical
  unfold a AN cnt
  congr 1
  ext σ
  rw [Finset.mem_filter, Finset.mem_filter]
  refine and_congr_right fun _ => forall_congr' fun p => ?_
  simp only [RS, SA]
  constructor
  · intro h
    exact Or.inr ⟨p.2.isLt, (σ p).2.isLt, h⟩
  · rintro (h | h)
    · rw [h]
      exact Or.inl rfl
    · exact h.2.2

end Array

section Transfer

/-- One step of the transfer recursion on the states `(A k, A (k + 1), B k, B (k + 1), P k)`. -/
def next (s : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (s.2.1, s.2.2.2.1 + s.2.2.1 + s.1, s.2.2.2.1,
    (s.2.2.2.1 + s.2.2.1 + s.1) + s.2.1 + s.2.2.1 + s.2.2.2.1 + 2 * (s.2.2.1 + s.2.2.2.2),
    s.2.2.1 + s.2.2.2.2)

/-- The states of the transfer recursion. They do not depend on the width of the array. -/
def st : ℕ → ℕ × ℕ × ℕ × ℕ × ℕ
  | 0 => (1, 1, 1, 3, 0)
  | k + 1 => next (st k)

/-- Inside the array with `N` columns, the counts follow the transfer recursion. -/
lemma counts_eq_st (N : ℕ) : ∀ k,
    (k ≤ N → AN N k = (st k).1) ∧ (k + 1 ≤ N → AN N (k + 1) = (st k).2.1) ∧
    (k < N → BN N k = (st k).2.2.1) ∧ (k + 1 < N → BN N (k + 1) = (st k).2.2.2.1) ∧
    (k < N → PN N k = (st k).2.2.2.2) := by
  intro k
  induction k with
  | zero =>
    refine ⟨fun _ => AN_zero, fun h => AN_one (by omega), fun h => BN_zero h, fun h => ?_,
      fun h => PN_zero h⟩
    have e1 := BN_succ h
    have e2 := AN_one (N := N) (by omega)
    have e3 := ST_zero (N := N) (by omega)
    have e4 := BN_zero (N := N) (by omega)
    have e5 := PN_zero (N := N) (by omega)
    simp only [st, Nat.zero_add] at *
    omega
  | succ k ih =>
    obtain ⟨ih1, ih2, ih3, ih4, ih5⟩ := ih
    simp only [st, next]
    refine ⟨fun h => ih2 h, fun h => ?_, fun h => ih4 h, fun h => ?_, fun h => ?_⟩
    · have e1 := AN_succ_succ (j := k) h
      have e2 := ih4 (by omega)
      have e3 := ih3 (by omega)
      have e4 := ih1 (by omega)
      simp only [Nat.add_assoc, Nat.reduceAdd] at *
      omega
    · have e1 := BN_succ h
      have e2 := AN_succ_succ (N := N) (j := k) (by omega)
      have e3 := ST_succ (N := N) (j := k) (by omega)
      have e4 := PN_succ (N := N) (j := k) (by omega)
      have e5 := ih1 (by omega)
      have e6 := ih2 (by omega)
      have e7 := ih3 (by omega)
      have e8 := ih4 (by omega)
      have e9 := ih5 (by omega)
      simp only [Nat.add_assoc, Nat.reduceAdd] at *
      omega
    · have e1 := PN_succ h
      have e2 := ih3 (by omega)
      have e3 := ih5 (by omega)
      omega

theorem a_eq (N : ℕ) : a N = (st N).1 := by
  rw [a_eq_AN]
  exact (counts_eq_st N N).1 le_rfl

theorem a_zero : a 0 = 1 := by
  rw [a_eq]
  rfl

theorem a_one : a 1 = 1 := by
  rw [a_eq]
  rfl

theorem a_two : a 2 = 5 := by
  rw [a_eq]
  rfl

theorem a_three : a 3 = 16 := by
  rw [a_eq]
  rfl

theorem a_rec (n : ℕ) : a (n + 4) + 4 * a (n + 1) = 4 * a (n + 3) + a n := by
  simp only [a_eq, st]
  generalize st n = s
  obtain ⟨x1, x2, x3, x4, x5⟩ := s
  simp only [next]
  omega

end Transfer

section Algebra

open PowerSeries

/-- The fifth term, from the recurrence. -/
lemma a_four : a 4 = 61 := by
  have h := a_rec 0
  simp only [zero_add, a_zero, a_one, a_three] at h
  omega

/-- The generating function: `A(x) (1 - x)(1 + x)(1 - 4x + x^2) = x (1 + x - 4x^2 + x^3)`. -/
theorem gf_identity :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
        ((1 - X) * (1 + X) * (1 - 4 * X + X ^ 2)) =
      X * (1 + X - 4 * X ^ 2 + X ^ 3) := by
  generalize hF : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = F
  have hl : F * ((1 - X) * (1 + X) * (1 - 4 * X + X ^ 2))
      = F - 4 • (F * X ^ 1) + 4 • (F * X ^ 3) - F * X ^ 4 := by ring
  have hr : (X * (1 + X - 4 * X ^ 2 + X ^ 3) : ℚ⟦X⟧) = X ^ 1 + X ^ 2 - 4 • X ^ 3 + X ^ 4 := by ring
  rw [hl, hr]
  subst hF
  ext n
  simp only [map_sub, map_add, map_nsmul, coeff_mul_X_pow', coeff_mk, coeff_X_pow]
  rcases n with _ | _ | _ | _ | _ | n
  · simp
  · simp [a_one]
  · simp [a_one, a_two]; norm_num
  · simp [a_two, a_three]; norm_num
  · simp [a_one, a_three, a_four]; norm_num
  · have h : (a (n + 1 + 4) : ℚ) + 4 * a (n + 1 + 1) = 4 * a (n + 1 + 3) + a (n + 1) := by
      exact_mod_cast a_rec (n + 1)
    simp
    linear_combination h

/-- The square of `√3`. -/
lemma sqrt_three_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

/-- A closed form for all `n`: `12 a(n) = (2 - √3)^(n+1) + (2 + √3)^(n+1) + 3 + 5 (-1)^n`. -/
theorem twelve_mul_a : ∀ n : ℕ, 12 * (a n : ℝ) =
    (2 - Real.sqrt 3) ^ (n + 1) + (2 + Real.sqrt 3) ^ (n + 1) + 3 + 5 * (-1) ^ n
  | 0 => by rw [a_zero]; norm_num
  | 1 => by rw [a_one]; linear_combination (-2 : ℝ) * sqrt_three_sq
  | 2 => by rw [a_two]; linear_combination (-12 : ℝ) * sqrt_three_sq
  | 3 => by rw [a_three]; linear_combination (-(2 * Real.sqrt 3 ^ 2 + 54)) * sqrt_three_sq
  | n + 4 => by
    have h0 := twelve_mul_a n
    have h1 := twelve_mul_a (n + 1)
    have h3 := twelve_mul_a (n + 3)
    have hr : (a (n + 4) : ℝ) + 4 * a (n + 1) = 4 * a (n + 3) + a n := by exact_mod_cast a_rec n
    have hx : (2 - Real.sqrt 3) ^ 2 - 4 * (2 - Real.sqrt 3) + 1 = 0 := by
      linear_combination sqrt_three_sq
    have hy : (2 + Real.sqrt 3) ^ 2 - 4 * (2 + Real.sqrt 3) + 1 = 0 := by
      linear_combination sqrt_three_sq
    linear_combination 12 * hr + 4 * h3 - 4 * h1 + h0
      - (2 - Real.sqrt 3) ^ (n + 1) * ((2 - Real.sqrt 3) ^ 2 - 1) * hx
      - (2 + Real.sqrt 3) ^ (n + 1) * ((2 + Real.sqrt 3) ^ 2 - 1) * hy

/-- The closed form for even `n`. -/
theorem closed_even (n : ℕ) (hn : Even n) : (a n : ℝ) =
    ((2 - Real.sqrt 3) ^ (n + 1) + (2 + Real.sqrt 3) ^ (n + 1) + 8) / 12 := by
  have h := twelve_mul_a n
  rw [hn.neg_one_pow] at h
  linarith

/-- The closed form for odd `n`. -/
theorem closed_odd (n : ℕ) (hn : Odd n) : (a n : ℝ) =
    (-2 + (2 - Real.sqrt 3) ^ (1 + n) + (2 + Real.sqrt 3) ^ (1 + n)) / 12 := by
  have h := twelve_mul_a n
  rw [hn.neg_one_pow] at h
  rw [add_comm 1 n]
  linarith

end Algebra

end OMA.A189450Proof

open OMA.S_oeis_a189450 OMA.A189450Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a189450.main :=
  ⟨gf_identity, fun n _ hn => closed_even n hn, fun n _ hn => closed_odd n hn⟩

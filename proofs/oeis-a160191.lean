import OMAStatements.S_oeis_a160191
import Mathlib

/-! Lucas residues have period twelve. Over each full period a residue's
occurrence count grows by a fixed amount; the residues six indices apart
have the same multiplicity. -/

namespace A160191Proof
open OMA.S_oeis_a160191

private theorem periodicPair (n : ℕ) :
    (lucasPair (n+12)).1 % 8 = (lucasPair n).1 % 8 ∧
    (lucasPair (n+12)).2 % 8 = (lucasPair n).2 % 8 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change (lucasPair (n+12)).2 % 8 = (lucasPair n).2 % 8 ∧
      ((lucasPair (n+12)).1 + (lucasPair (n+12)).2) % 8 =
        ((lucasPair n).1 + (lucasPair n).2) % 8
    exact ⟨ih.2, (Nat.ModEq.add ih.1 ih.2 : Nat.ModEq 8 _ _)⟩

private theorem freq (r n : ℕ) :
    earlierCount r (n+12) = earlierCount r n + earlierCount r 12 := by
  induction n with
  | zero => simp [earlierCount]
  | succ n ih =>
    change earlierCount r (n+12) + (if residue (n+12) = r then 1 else 0) =
      (earlierCount r n + (if residue n = r then 1 else 0)) + earlierCount r 12
    have hr : residue (n+12) = residue n := (periodicPair n).1
    rw [ih, hr]
    omega

private def drift (n : ℕ) := 8 * earlierCount (residue n) 12

private theorem shift (n : ℕ) : term (n+12) = term n + drift n := by
  unfold term drift
  rw [show residue (n+12) = residue n from (periodicPair n).1, freq (residue n) n]
  ring

private theorem driftPeriod (n : ℕ) : drift (n+12) = drift n := by
  simp only [drift, show residue (n+12) = residue n from (periodicPair n).1]

private theorem claims (n : ℕ) : drift (n+6) = drift n ∧
    term (n+12) + term n = 2 * term (n+6) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 12
    · interval_cases n <;> decide
    · obtain ⟨k, rfl⟩ : ∃ k, n = k+12 := ⟨n-12, by omega⟩
      obtain ⟨h1,h2⟩ := ih k (by omega)
      have eqn : k+12+6 = k+6+12 := by omega
      constructor
      · rwa [eqn, driftPeriod, driftPeriod]
      · rw [eqn, shift (k+12), driftPeriod, shift k, shift (k+6), h1]
        rw [shift k] at h2
        omega

end A160191Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a160191.main := by
  intro n
  have h := (A160191Proof.claims n).2
  omega

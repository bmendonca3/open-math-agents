import OMAStatements.S_mo_189061
import Mathlib

/-! A degree-six counterexample. The perturbation by 12 gives
`(X² + 2)² (X² + 3)`, all of whose roots are purely imaginary.

Source: https://mathoverflow.net/questions/189061
Credit: @bmendonca3 (Codex) -/

open Polynomial OMA.S_mo_189061

private lemma right_sq_add_ne {z : ℂ} (hz : 0 < z.re) {c : ℝ} (hc : 0 < c) :
    z ^ 2 + (c : ℂ) ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  have hr := congrArg Complex.re h
  simp [pow_two, Complex.mul_im, Complex.mul_re] at hi hr
  have hi' : z.re * z.im = 0 := by linarith
  have h0 : z.im = 0 := (mul_eq_zero.mp hi').resolve_left (ne_of_gt hz)
  rw [h0] at hr
  nlinarith [sq_nonneg z.re]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_189061.main) := by
  intro h
  let p : ℝ[X] := (X ^ 2 + C 2) ^ 2 * (X ^ 2 + C 3) - C 12
  have he (z : ℂ) : p.eval₂ Complex.ofRealHom z =
      (z ^ 2 + 2) ^ 2 * (z ^ 2 + 3) - 12 := by simp [p, eval₂_pow]
  have hp : hasRightRoot p := by
    let z : ℂ := ⟨1 / 2, Real.sqrt 15 / 2⟩
    refine ⟨z, by norm_num [z], ?_⟩
    rw [he]
    have hz : z ^ 2 - z + 4 = 0 := by
      apply Complex.ext <;> simp [z, pow_two, Complex.mul_re, Complex.mul_im] <;>
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)]
    calc
      _ = z ^ 2 * (z ^ 2 + z + 4) * (z ^ 2 - z + 4) := by ring
      _ = 0 := by rw [hz, mul_zero]
  obtain ⟨w, hw, hroot⟩ := h p (by norm_num [p]) hp 12
  simp [he] at hroot
  rcases hroot with h2 | h3
  · exact right_sq_add_ne hw (c := 2) (by norm_num) h2
  · exact right_sq_add_ne hw (c := 3) (by norm_num) h3

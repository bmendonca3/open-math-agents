import OMAStatements.S_oeis_a281733

/-! Move the division by p into a binomial identity. Lucas's theorem computes
the remaining binomial coefficient modulo p, and Fermat removes the power of 16. -/

theorem OMA.solution : type_of% @OMA.S_oeis_a281733.main := by
  intro p hp
  by_cases htwo : p = 2
  · subst p
    decide
  letI : Fact p.Prime := ⟨hp⟩
  have hp2 := hp.two_le
  have hp0 := hp.pos
  have hm : p - 1 < p := by omega
  have top : 3*p-1 = (p-1) + 2*p := by omega
  have modtop : (3*p-1) % p = p-1 := by rw [top]; simp [Nat.mod_eq_of_lt hm]
  have divtop : (3*p-1) / p = 2 := by rw [top, Nat.add_mul_div_right _ _ hp0, Nat.div_eq_of_lt hm]
  let A := (3*p-2).choose (2*p-1)
  let B := (3*p-1).choose (2*p)
  have hb : (3*p-1)*A = B*(2*p) := by
    simpa [A, B, show 3*p-2+1 = 3*p-1 by omega, show 2*p-1+1 = 2*p by omega] using
      Nat.add_one_mul_choose_eq (3*p-2) (2*p-1)
  have hn : ¬ p ∣ 3*p-1 := by
    intro hd
    have := Nat.mod_eq_zero_of_dvd hd
    omega
  have ha : p ∣ A := by
    apply (hp.dvd_mul.mp _).resolve_left hn
    rw [hb]
    exact dvd_mul_of_dvd_right (dvd_mul_left p 2) B
  let u := 16^(p-1)
  have hdiv := Nat.div_mul_cancel (dvd_mul_of_dvd_right ha u)
  change (((u*A/p : ℕ) : ℤ)) ≡ -2 [ZMOD (p : ℤ)]
  have hNat : (3*p-1)*(u*A/p) = 2*u*B := by
    apply Nat.eq_of_mul_eq_mul_right hp0
    calc
      _ = (3*p-1)*u*A := by rw [Nat.mul_assoc, hdiv]; ring
      _ = u*((3*p-1)*A) := by ring
      _ = _ := by rw [hb]; ring
  have luc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n:=3*p-1) (k:=2*p) (p:=p)
  have lucB : (B : ZMod p) = 1 := by
    have h : B ≡ 1 [MOD p] := by simpa [B, modtop, divtop, hp0] using luc
    simpa using (ZMod.natCast_eq_natCast_iff B 1 p).2 h
  have hu : (u : ZMod p) = 1 := by
    have hc : Nat.Coprime 16 p := by
      change Nat.Coprime (2^4) p
      exact (Nat.coprime_primes Nat.prime_two hp |>.2 (Ne.symm htwo)).pow_left 4
    simpa using (ZMod.natCast_eq_natCast_iff u 1 p).2 (Nat.ModEq.pow_card_sub_one_eq_one hp hc)
  have hx := congrArg (fun k : ℕ => (k : ZMod p)) hNat
  simp only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 3*p), Nat.cast_one,
    Nat.cast_ofNat, ZMod.natCast_self, mul_zero, zero_sub, neg_mul, one_mul, hu, lucB, mul_one] at hx
  apply (ZMod.intCast_eq_intCast_iff _ _ _).1
  simp only [Int.cast_natCast, Int.cast_neg, Int.cast_ofNat]
  linear_combination -hx

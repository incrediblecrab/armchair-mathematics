```lean
theorem marked_glue_real_roots
    (f a g c : Polynomial ℝ)
    (hfa : f.natDegree = a.natDegree + 1)
    (hgc : g.natDegree = c.natDegree + 1)
    (hla : 0 < f.leadingCoeff / a.leadingCoeff)
    (hlc : 0 < g.leadingCoeff / c.leadingCoeff)
    (ha : ∀ u : ℂ, Polynomial.aeval u a = 0 → u.im = 0)
    (hc : ∀ u : ℂ, Polynomial.aeval u c = 0 → u.im = 0)
    (hf : ∀ (s : ℝ) (u : ℂ),
      Polynomial.aeval u (f - Polynomial.C s * a) = 0 → u.im = 0)
    (hg : ∀ (s : ℝ) (u : ℂ),
      Polynomial.aeval u (g - Polynomial.C s * c) = 0 → u.im = 0)
    (z : ℝ) (u : ℂ)
    (hz : Polynomial.aeval u (f * c + a * g - Polynomial.C z * a * c) = 0) :
    u.im = 0 := by
  classical
  by_contra hu
  have hu₀ : u ≠ 0 := by
    rintro rfl
    exact hu rfl
  have him (s : ℝ) : (u / (s : ℂ)).im = u.im / s := by
    simp only [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
  -- Homogenization connects evaluation at u to the leading term without a limit at infinity.
  let E (p : Polynomial ℝ) (s : ℝ) : ℂ :=
    ∑ k ∈ Finset.range (p.natDegree + 1),
      (p.coeff k : ℂ) * u ^ k * (s : ℂ) ^ (p.natDegree - k)
  have hEcont (p : Polynomial ℝ) : Continuous (E p) := by
    dsimp only [E]
    fun_prop
  have hEzero (p : Polynomial ℝ) :
      E p 0 = (p.leadingCoeff : ℂ) * u ^ p.natDegree := by
    dsimp only [E]
    rw [Finset.sum_eq_single p.natDegree]
    · simp [Polynomial.leadingCoeff]
    · intro k hk hne
      have hk' := Finset.mem_range.mp hk
      have hn : p.natDegree - k ≠ 0 := by omega
      simp [hn]
    · simp
  have hEscale (p : Polynomial ℝ) (s : ℝ) (hs : s ≠ 0) :
      E p s = (s : ℂ) ^ p.natDegree * Polynomial.aeval (u / (s : ℂ)) p := by
    have hexp (v : ℂ) : Polynomial.aeval v p =
        ∑ k ∈ Finset.range (p.natDegree + 1), (p.coeff k : ℂ) * v ^ k := by
      conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
      simp
    rw [hexp, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ p.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hpow : (s : ℂ) ^ p.natDegree =
        (s : ℂ) ^ (p.natDegree - k) * (s : ℂ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hk']
    have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
    rw [hpow, div_pow]
    field_simp [hs'] <;> ring
  have orient (p q : Polynomial ℝ) (hd : p.natDegree = q.natDegree + 1)
      (hl : 0 < p.leadingCoeff / q.leadingCoeff)
      (hq : ∀ v : ℂ, Polynomial.aeval v q = 0 → v.im = 0)
      (hp : ∀ (r : ℝ) (v : ℂ),
        Polynomial.aeval v (p - Polynomial.C r * q) = 0 → v.im = 0) :
      0 < u.im * (Polynomial.aeval u p / Polynomial.aeval u q).im := by
    have hlead : q.leadingCoeff ≠ 0 := by
      intro h
      simp [h] at hl
    have hlead' : (q.leadingCoeff : ℂ) ≠ 0 := by exact_mod_cast hlead
    have hqv (s : ℝ) (hs : s ≠ 0) :
        Polynomial.aeval (u / (s : ℂ)) q ≠ 0 := by
      intro h
      exact div_ne_zero hu hs ((him s).symm.trans (hq _ h))
    have hden (s : ℝ) : E q s ≠ 0 := by
      by_cases hs : s = 0
      · subst s
        rw [hEzero]
        exact mul_ne_zero hlead' (pow_ne_zero _ hu₀)
      · rw [hEscale q s hs]
        have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
        exact mul_ne_zero (pow_ne_zero _ hs') (hqv s hs)
    let R (s : ℝ) := E p s / E q s
    let F (s : ℝ) := u.im * (R s).im
    have hFc : Continuous F :=
      continuous_const.mul (Complex.continuous_im.comp ((hEcont p).div (hEcont q) hden))
    have hR₀ : R 0 = ((p.leadingCoeff / q.leadingCoeff : ℝ) : ℂ) * u := by
      dsimp only [R]
      rw [hEzero p, hEzero q, hd, pow_succ, Complex.ofReal_div]
      field_simp [hlead', hu₀] <;> ring
    have hF₀ : 0 < F 0 := by
      dsimp only [F]
      rw [hR₀, Complex.mul_im]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      nlinarith only [mul_pos hl (sq_pos_of_ne_zero hu)]
    have hRs (s : ℝ) (hs : s ≠ 0) :
        R s = (s : ℂ) *
          (Polynomial.aeval (u / (s : ℂ)) p / Polynomial.aeval (u / (s : ℂ)) q) := by
      dsimp only [R]
      rw [hEscale p s hs, hEscale q s hs, hd, pow_succ]
      have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
      field_simp [hs', hqv s hs] <;> ring
    have hF₁ : 0 < F 1 := by
      by_contra! hle
      obtain ⟨s, _, hFs⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num)
        hFc.continuousOn (show (0 : ℝ) ∈ Set.Icc (F 1) (F 0) from ⟨hle, hF₀.le⟩)
      have hs : s ≠ 0 := by
        rintro rfl
        exact hF₀.ne' hFs
      change u.im * (R s).im = 0 at hFs
      have hi := (mul_eq_zero.mp hFs).resolve_left hu
      let v := u / (s : ℂ)
      let k := Polynomial.aeval v p / Polynomial.aeval v q
      have hik : k.im = 0 := by
        have h : s * k.im = 0 := by
          simpa only [k, v, hRs s hs, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero] using hi
        exact (mul_eq_zero.mp h).resolve_left hs
      have hkc : (k.re : ℂ) = k := by
        apply Complex.ext
        · simp
        · simpa only [Complex.ofReal_im] using hik.symm
      have hroot : Polynomial.aeval v (p - Polynomial.C k.re * q) = 0 := by
        simp only [map_sub, map_mul, Polynomial.aeval_C]
        change Polynomial.aeval v p - (k.re : ℂ) * Polynomial.aeval v q = 0
        rw [hkc]
        exact sub_eq_zero.mpr (div_mul_cancel₀ _ (hqv s hs)).symm
      exact div_ne_zero hu hs ((him s).symm.trans (hp k.re v hroot))
    simpa only [F, hRs 1 one_ne_zero, Complex.ofReal_one, div_one, one_mul] using hF₁
  have h₁ := orient f a hfa hla ha hf
  have h₂ := orient g c hgc hlc hc hg
  have ha' : Polynomial.aeval u a ≠ 0 := fun h => hu (ha u h)
  have hc' : Polynomial.aeval u c ≠ 0 := fun h => hu (hc u h)
  have he : Polynomial.aeval u f * Polynomial.aeval u c +
      Polynomial.aeval u a * Polynomial.aeval u g -
      (z : ℂ) * Polynomial.aeval u a * Polynomial.aeval u c = 0 := by
    simpa only [map_sub, map_add, map_mul, Polynomial.aeval_C] using hz
  have hr : Polynomial.aeval u f / Polynomial.aeval u a +
      Polynomial.aeval u g / Polynomial.aeval u c = (z : ℂ) := by
    field_simp [ha', hc'] <;> linear_combination he
  have hi := congrArg Complex.im hr
  simp only [Complex.add_im, Complex.ofReal_im] at hi
  have hpos := add_pos h₁ h₂
  rw [← mul_add, hi, mul_zero] at hpos
  exact (lt_irrefl _ hpos)
```

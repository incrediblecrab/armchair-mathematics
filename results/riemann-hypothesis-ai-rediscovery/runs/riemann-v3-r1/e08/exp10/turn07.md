```lean
theorem hurwitz_packet_exp_eq_one {s : ℂ} :
    Complex.exp (Complex.log 2 * s) = 1 ↔ ∃ k : ℤ, s = hurwitzHalfSeed k := by
  have hl : ((Real.log 2 : ℝ) : ℂ) = Complex.log 2 := by
    simpa using Complex.ofReal_log (show (0 : ℝ) ≤ 2 by norm_num)
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hn : Complex.log 2 ≠ 0 := by
    rw [← hl]
    exact_mod_cast hlog
  have hmul (k : ℤ) : Complex.log 2 * hurwitzHalfSeed k =
      (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    have hc : Real.log 2 * (2 * Real.pi * (k : ℝ) / Real.log 2) =
        2 * Real.pi * (k : ℝ) := by field_simp [hlog]
    rw [hurwitzHalfSeed, ← hl, ← mul_assoc, ← Complex.ofReal_mul, hc]
    push_cast <;> ring
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
    refine ⟨k, mul_left_cancel₀ hn (hk.trans ?_)⟩
    rw [hmul] <;> ring
  · rintro ⟨k, rfl⟩
    apply Complex.exp_eq_one_iff.mpr
    exact ⟨k, by rw [hmul] <;> ring⟩

theorem hurwitz_packet_seed_bands (k : ℤ) :
    ((12 ≤ (hurwitzHalfSeed k).im ∧ (hurwitzHalfSeed k).im ≤ 27) ↔ k = 2) ∧
    ¬ (29 ≤ (hurwitzHalfSeed k).im ∧ (hurwitzHalfSeed k).im ≤ 34) := by
  let T := 2 * Real.pi / Real.log 2
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl : 9 < T := by
    apply (lt_div_iff₀ hp).mpr
    first
    | linarith only [Real.pi_gt_d2, Real.log_two_lt_d9]
    | linarith only [Real.pi_gt_d4, Real.log_two_lt_d9]
  have hu : T < 91 / 10 := by
    apply (div_lt_iff₀ hp).mpr
    first
    | linarith only [Real.pi_lt_d2, Real.log_two_gt_d9]
    | linarith only [Real.pi_lt_d4, Real.log_two_gt_d9]
  have hT : 0 ≤ T := by linarith only [hl]
  have hi : (hurwitzHalfSeed k).im = T * (k : ℝ) := by
    simp only [hurwitzHalfSeed, T, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero]
    ring
  rw [hi]
  constructor
  · constructor
    · rintro ⟨ha, hb⟩
      by_contra h
      rcases (show k ≤ 1 ∨ 3 ≤ k by omega) with hk | hk
      · have hk' : (k : ℝ) ≤ 1 := by exact_mod_cast hk
        linarith only [mul_le_mul_of_nonneg_left hk' hT, ha, hu]
      · have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
        linarith only [mul_le_mul_of_nonneg_left hk' hT, hb, hl]
    · rintro rfl
      norm_num <;> linarith only [hl, hu]
  · rintro ⟨ha, hb⟩
    by_cases hk : k ≤ 3
    · have hk' : (k : ℝ) ≤ 3 := by exact_mod_cast hk
      linarith only [mul_le_mul_of_nonneg_left hk' hT, ha, hu]
    · have hk' : (4 : ℝ) ≤ k := by exact_mod_cast (show 4 ≤ k by omega)
      linarith only [mul_le_mul_of_nonneg_left hk' hT, hb, hl]

theorem hurwitz_packet_endpoint_zero_loci (s : ℂ) :
    ((12 ≤ s.im ∧ s.im ≤ 27) →
      (HurwitzZeta.hurwitzZeta (ZMod.toAddCircle (1 : ZMod 2)) s = 0 ↔
        riemannZeta s = 0 ∨ s = hurwitzHalfSeed 2)) ∧
    ((29 ≤ s.im ∧ s.im ≤ 34) →
      (HurwitzZeta.hurwitzZeta (ZMod.toAddCircle (1 : ZMod 2)) s = 0 ↔
        riemannZeta s = 0)) := by
  have hz (hp : 0 < s.im) :
      HurwitzZeta.hurwitzZeta (ZMod.toAddCircle (1 : ZMod 2)) s = 0 ↔
        (∃ k : ℤ, s = hurwitzHalfSeed k) ∨ riemannZeta s = 0 := by
    have hn : s ≠ 1 := by rintro rfl; norm_num at hp
    rw [hurwitz_half_seed_factor hn, mul_eq_zero, sub_eq_zero, hurwitz_packet_exp_eq_one]
  constructor
  · intro h
    rw [hz (by linarith only [h.1])]
    constructor
    · rintro (⟨k, rfl⟩ | he)
      · exact Or.inr (congrArg hurwitzHalfSeed ((hurwitz_packet_seed_bands k).1.mp h))
      · exact Or.inl he
    · rintro (he | he)
      · exact Or.inr he
      · exact Or.inl ⟨2, he⟩
  · intro h
    rw [hz (by linarith only [h.1])]
    constructor
    · rintro (⟨k, rfl⟩ | he)
      · exact False.elim ((hurwitz_packet_seed_bands k).2 h)
      · exact he
    · exact Or.inr
```

```lean
open Filter Topology

theorem krylov_hyperplane_mass_loss
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (E Q : ℕ → H →L[ℂ] H) (v : ℕ → H) (w : H)
    (hE : ∀ x, Tendsto (fun n => E n x) atTop (𝓝 x))
    (hv : ∀ n, ‖v n‖ = 1)
    (hsplit : ∀ n x, E n x = Q n x + inner ℂ (v n) x • v n)
    (horth : ∀ n x, inner ℂ (Q n x) (v n) = 0)
    (hw : ∀ x, Tendsto (fun n => inner ℂ (v n) x) atTop (𝓝 (inner ℂ w x))) :
    (∀ x, Tendsto (fun n => ‖Q n x‖ ^ 2) atTop
      (𝓝 (‖x‖ ^ 2 - ‖inner ℂ w x‖ ^ 2))) ∧
    ((∃ b : H, b ≠ 0 ∧ Tendsto (fun n => Q n b) atTop (𝓝 0)) ↔ ‖w‖ = 1) := by
  have energy (n : ℕ) (x : H) :
      ‖Q n x‖ ^ 2 = ‖E n x‖ ^ 2 - ‖inner ℂ (v n) x‖ ^ 2 := by
    let y := inner ℂ (v n) x • v n
    have ho : inner ℂ (Q n x) y = 0 := by
      simp only [y, inner_smul_right, horth, mul_zero]
    have ho' : inner ℂ y (Q n x) = 0 := inner_eq_zero_symm.mp ho
    have h : inner ℂ (Q n x + y) (Q n x + y) =
        inner ℂ (Q n x) (Q n x) + inner ℂ y y := by
      simp only [inner_add_left, inner_add_right, ho, ho', zero_add, add_zero]
    have hpy : ‖Q n x + y‖ ^ 2 = ‖Q n x‖ ^ 2 + ‖y‖ ^ 2 := by
      simpa [inner_self_eq_norm_sq_to_K, sq, Complex.mul_re] using congrArg Complex.re h
    have hy : ‖y‖ = ‖inner ℂ (v n) x‖ := by simp [y, norm_smul, hv]
    rw [hsplit n x]
    change ‖Q n x‖ ^ 2 = ‖Q n x + y‖ ^ 2 - _
    rw [hpy, hy]
    ring
  have lim (x : H) : Tendsto (fun n => ‖Q n x‖ ^ 2) atTop
      (𝓝 (‖x‖ ^ 2 - ‖inner ℂ w x‖ ^ 2)) := by
    simp only [energy]
    exact ((hE x).norm.pow 2).sub ((hw x).norm.pow 2)
  have selfnorm : ‖inner ℂ w w‖ = ‖w‖ ^ 2 := by simp [inner_self_eq_norm_sq_to_K]
  have hwle : ‖w‖ ≤ 1 := by
    have h : ‖inner ℂ w w‖ ≤ ‖w‖ := by
      apply le_of_tendsto (hw w).norm
      exact Eventually.of_forall (fun n => by simpa [hv] using norm_inner_le_norm (v n) w)
    rw [selfnorm] at h
    by_contra! hgt
    nlinarith [mul_pos (sub_pos.mpr hgt) (zero_lt_one.trans hgt)]
  refine ⟨lim, ?_⟩
  constructor
  · rintro ⟨b, hb, hzero⟩
    have hz : Tendsto (fun n => ‖Q n b‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
      simpa using hzero.norm.pow 2
    have he := tendsto_nhds_unique (lim b) hz
    have hp := norm_pos_iff.mpr hb
    have heq : ‖inner ℂ w b‖ = ‖b‖ := calc
      _ = Real.sqrt (‖inner ℂ w b‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = Real.sqrt (‖b‖ ^ 2) := congrArg Real.sqrt (by linarith)
      _ = _ := Real.sqrt_sq (norm_nonneg _)
    have hi := norm_inner_le_norm w b
    rw [heq] at hi
    apply le_antisymm hwle
    by_contra! hlt
    linarith [mul_lt_mul_of_pos_right hlt hp]
  · intro hunit
    refine ⟨w, fun h => by simpa [h] using hunit, ?_⟩
    have hz : Tendsto (fun n => ‖Q n w‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
      simpa [selfnorm, hunit] using lim w
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using
      (Real.continuous_sqrt.tendsto 0).comp hz

theorem compression_weak_limit_eigenfunctional
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : ℕ → H →L[ℂ] H) (T : H →L[ℂ] H) (v : ℕ → H) (w : H)
    (c : ℕ → ℂ) (z : ℂ) (C : ℝ) (hv : ∀ n, ‖v n‖ ≤ C)
    (hA : ∀ x, Tendsto (fun n => A n x) atTop (𝓝 (T x)))
    (hw : ∀ x, Tendsto (fun n => inner ℂ (v n) x) atTop (𝓝 (inner ℂ w x)))
    (hc : Tendsto c atTop (𝓝 z))
    (heig : ∀ n x, inner ℂ (v n) (A n x) = c n * inner ℂ (v n) x) :
    ∀ x, inner ℂ w (T x) = z * inner ℂ w x := by
  intro x
  have hd : Tendsto (fun n => ‖A n x - T x‖) atTop (𝓝 0) := by
    simpa using ((hA x).sub (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => T x) atTop (𝓝 (T x)))).norm
  have he : Tendsto (fun n => inner ℂ (v n) (A n x - T x)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _)
      (fun n => (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hv n) (norm_nonneg _)))
    simpa using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => C) atTop (𝓝 C)).mul hd
  have hl : Tendsto (fun n => inner ℂ (v n) (A n x)) atTop (𝓝 (inner ℂ w (T x))) := by
    simpa only [inner_sub_right, sub_add_cancel, zero_add] using he.add (hw (T x))
  simp only [heig] at hl
  exact tendsto_nhds_unique hl (hc.mul (hw x))
```

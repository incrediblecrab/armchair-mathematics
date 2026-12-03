```lean
theorem cpow_neg_binomial_enclosure {a : ℝ} (ha : 1 ≤ a)
    (s : ℂ) (hs : 0 ≤ s.re) (K : ℕ) :
    let c : ℕ → ℂ := Nat.rec (motive := fun _ => ℂ) 1
      (fun k v => ((k : ℂ) - s) * v / ((k : ℂ) + 1))
    ‖(a : ℂ) ^ (-s) -
      ∑ j ∈ Finset.range (K + 1), c j * ((1 - 1 / a : ℝ) : ℂ) ^ j‖ ≤
      a * ‖(s - (K : ℂ)) * c K‖ * (1 - 1 / a) ^ (K + 1) := by
  intro c
  have hc0 : c 0 = 1 := rfl
  have hrec (k : ℕ) :
      (s - (k : ℂ)) * c k = -(((k : ℂ) + 1) * c (k + 1)) := by
    have hn : (k : ℂ) + 1 ≠ 0 := by
      exact_mod_cast (show k + 1 ≠ 0 by omega)
    change (s - (k : ℂ)) * c k =
      -(((k : ℂ) + 1) * (((k : ℂ) - s) * c k / ((k : ℂ) + 1)))
    field_simp [hn] <;> ring
  let t : ℝ := 1 - 1 / a
  let p (m : ℕ) (z : ℂ) := ∑ j ∈ Finset.range (m + 1), c j * z ^ j
  let B (z : ℂ) := Complex.exp (-s * Complex.log ((a : ℂ) * (1 - z)))
  have ha0 : 0 < a := by linarith
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
  have ht : 0 ≤ t := sub_nonneg.mpr ((div_le_iff₀ ha0).mpr (by simpa using ha))
  have ht1 : t < 1 := sub_lt_self _ (one_div_pos.mpr ha0)
  have hat : a * (1 - t) = 1 := by
    dsimp [t]
    field_simp [ha0.ne'] <;> ring
  have hax (x : ℝ) (hx : x ∈ Set.Icc 0 t) : 1 ≤ a * (1 - x) := calc
    1 = a * (1 - t) := hat.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_left hx.2 1) ha0.le
  have hbn (x : ℝ) (hx : x ∈ Set.Icc 0 t) : ‖B (x : ℂ)‖ ≤ 1 := by
    have he : (a : ℂ) * (1 - (x : ℂ)) = ((a * (1 - x) : ℝ) : ℂ) := by
      push_cast <;> rfl
    have hl := Complex.ofReal_log (show 0 ≤ a * (1 - x) by linarith [hax x hx])
    simp only [B, Complex.norm_exp, he, ← hl, Real.exp_le_one_iff]
    simpa [Complex.mul_re] using
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (Real.log_nonneg (hax x hx))
  have pbase (z : ℂ) : p 0 z = 1 := by simp [p, hc0]
  have pstep (m : ℕ) (z : ℂ) :
      p (m + 1) z = p m z + c (m + 1) * z ^ (m + 1) := Finset.sum_range_succ _ _
  -- In the derivative of B * p, the coefficient recurrence cancels every
  -- term but the last. B has norm at most one on the integration interval.
  have hd (x : ℝ) (hx : x ∈ Set.Icc 0 t) (m : ℕ) :
      HasDerivAt (fun z : ℂ => B z * p m z)
        (B x / (1 - (x : ℂ)) * ((s - (m : ℂ)) * c m) * (x : ℂ) ^ m) (x : ℂ) := by
    have hx0 : 0 < 1 - x := sub_pos.mpr (hx.2.trans_lt ht1)
    have hxc : (1 : ℂ) - (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
    have hslit : (a : ℂ) * (1 - (x : ℂ)) ∈ Complex.slitPlane := by
      exact Or.inl (by simpa [Complex.mul_re, Complex.sub_re] using mul_pos ha0 hx0)
    have hlin : HasDerivAt (fun z : ℂ => (a : ℂ) * (1 - z)) (-(a : ℂ)) (x : ℂ) := by
      simpa using
        (((hasDerivAt_const (x : ℂ) (1 : ℂ)).sub (hasDerivAt_id (x : ℂ))).const_mul (a : ℂ))
    have hlog := (Complex.hasDerivAt_log hslit).comp (x : ℂ) hlin
    have hb : HasDerivAt B (B x / (1 - (x : ℂ)) * s) (x : ℂ) := by
      convert (Complex.hasDerivAt_exp _).comp (x : ℂ) (hlog.const_mul (-s)) using 1 <;>
        dsimp only [B, Function.comp_apply] <;>
        field_simp [haC, hxc, mul_ne_zero haC hxc] <;> ring
    induction m with
    | zero =>
      simpa only [pbase, hc0, Nat.cast_zero, sub_zero, mul_one, pow_zero] using hb
    | succ k ih =>
      have hpw : HasDerivAt (fun z : ℂ => z ^ (k + 1))
          (((k : ℂ) + 1) * (x : ℂ) ^ k) (x : ℂ) := by
        first
        | simpa [Nat.cast_succ] using hasDerivAt_pow (k + 1) (x : ℂ)
        | simpa [Nat.cast_succ] using (hasDerivAt_id (x : ℂ)).pow (k + 1)
      convert ih.add ((hb.mul_const (c (k + 1))).mul hpw) using 1
      · funext z
        change B z * p (k + 1) z =
          B z * p k z + (B z * c (k + 1)) * z ^ (k + 1)
        rw [pstep]
        ring
      · simp only [hrec k, Nat.cast_succ, pow_succ (x : ℂ) k, Pi.mul_apply]
        field_simp [hxc] <;> ring
  have hdR (x : ℝ) (hx : x ∈ Set.Icc 0 t) :
      HasDerivWithinAt (fun y : ℝ => B y * p K y)
        (B x / (1 - (x : ℂ)) * ((s - (K : ℂ)) * c K) * (x : ℂ) ^ K)
        (Set.Icc 0 t) x := by
    apply HasDerivAt.hasDerivWithinAt
    have h := hd x hx K
    first | exact h.comp_ofReal | exact?
  have hbound (x : ℝ) (hx : x ∈ Set.Icc 0 t) :
      ‖B x / (1 - (x : ℂ)) * ((s - (K : ℂ)) * c K) * (x : ℂ) ^ K‖ ≤
        a * ‖(s - (K : ℂ)) * c K‖ * t ^ K := by
    have hx0 : 0 < 1 - x := sub_pos.mpr (hx.2.trans_lt ht1)
    have hden : ‖(1 : ℂ) - (x : ℂ)‖ = 1 - x := by
      rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast <;> rfl]
      simp [Real.norm_eq_abs, abs_of_pos hx0]
    have hfrac : ‖B x / (1 - (x : ℂ))‖ ≤ a := by
      rw [norm_div, hden, div_le_iff₀ hx0]
      exact (hbn x hx).trans (hax x hx)
    have hxn : ‖(x : ℂ)‖ = x := by simp [Real.norm_eq_abs, abs_of_nonneg hx.1]
    calc
      _ = ‖B x / (1 - (x : ℂ))‖ * ‖(s - (K : ℂ)) * c K‖ * x ^ K := by
        simp only [norm_mul, norm_pow, hxn]
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hfrac (norm_nonneg _))
        (pow_le_pow_left₀ hx.1 hx.2 K) (pow_nonneg hx.1 K) (by positivity)
  have H := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le hdR hbound
    (show t ∈ Set.Icc 0 t from ⟨ht, le_rfl⟩) (show (0 : ℝ) ∈ Set.Icc 0 t from ⟨le_rfl, ht⟩)
  have hB0 : B 0 = (a : ℂ) ^ (-s) := by simp [B, Complex.cpow_def, haC, mul_comm]
  have hatC : (a : ℂ) * (1 - (t : ℂ)) = 1 := by exact_mod_cast hat
  have hBt : B (t : ℂ) = 1 := by simp [B, hatC]
  have hp0 (m : ℕ) : p m 0 = 1 := by
    induction m with
    | zero => exact pbase 0
    | succ k ih => simp [pstep, ih]
  change ‖(a : ℂ) ^ (-s) - p K (t : ℂ)‖ ≤ a * ‖(s - (K : ℂ)) * c K‖ * t ^ (K + 1)
  simpa only [Complex.ofReal_zero, hB0, hBt, hp0, mul_one, one_mul, zero_sub,
    norm_neg, Real.norm_eq_abs, abs_of_nonneg ht, pow_succ t K, mul_assoc] using H
```

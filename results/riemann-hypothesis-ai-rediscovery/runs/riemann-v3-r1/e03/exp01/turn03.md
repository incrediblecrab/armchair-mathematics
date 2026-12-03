```lean
open MeasureTheory Set

theorem block_cpow_deriv {x : ℝ} (hx : 0 < x) (p : ℂ) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ p) (p * (x : ℂ) ^ (p - 1)) x := by
  have hx' : (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hx)
  suffices H : HasDerivAt (fun z : ℂ => z ^ p) (p * (x : ℂ) ^ (p - 1)) (x : ℂ) from
    H.comp_ofReal
  first
  | exact (Complex.hasStrictDerivAt_cpow_const hx' p).hasDerivAt
  | exact (Complex.hasStrictDerivAt_cpow_const p hx').hasDerivAt
  | exact (Complex.hasStrictDerivAt_cpow_const hx').hasDerivAt
  | simpa [mul_comm] using (hasDerivAt_id (x : ℂ)).cpow_const (c := p) hx'
  | apply HasStrictDerivAt.hasDerivAt; exact?
  | exact?

theorem block_double_integral {f g h : ℝ → ℂ} {a : ℝ}
    (hf : ∀ x ≥ a, HasDerivAt f (g x) x)
    (hg : ∀ x ≥ a, HasDerivAt g (h x) x)
    (hh : ∀ x ≥ a, ContinuousAt h x) :
    f a - 2 * f (a + 1) + f (a + 2) =
      ∫ x in a..a + 1, ∫ y in x..x + 1, h y := by
  have hmem {x y : ℝ} (hy : y ∈ uIcc x (x + 1)) : x ≤ y := by
    rw [uIcc_of_le (by linarith)] at hy
    exact hy.1
  have inner (x : ℝ) (hx : a ≤ x) :
      (∫ y in x..x + 1, h y) = g (x + 1) - g x := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · exact fun y hy => hg y (hx.trans (hmem hy))
    · apply ContinuousOn.intervalIntegrable
      exact fun y hy => (hh y (hx.trans (hmem hy))).continuousWithinAt
  have shift (x : ℝ) : HasDerivAt (fun t : ℝ => t + 1) 1 x := (hasDerivAt_id x).add_const 1
  have hd (x : ℝ) (hx : a ≤ x) :
      HasDerivAt (fun t => f (t + 1) - f t) (g (x + 1) - g x) x := by
    apply HasDerivAt.sub _ (hf x hx)
    simpa only [Function.comp_def, one_smul] using
      (hf (x + 1) (by linarith)).scomp x (shift x)
  have hc : ContinuousOn (fun x => g (x + 1) - g x) (uIcc a (a + 1)) := by
    intro x hx
    have H := hmem hx
    have H' := (hg (x + 1) (by linarith)).continuousAt.comp (shift x).continuousAt
    exact (H'.sub (hg x H).continuousAt).continuousWithinAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := a) (b := a + 1) (fun x hx => hd x (hmem hx)) hc.intervalIntegrable
  calc
    _ = (f ((a + 1) + 1) - f (a + 1)) - (f (a + 1) - f a) := by
      rw [show (a + 1) + 1 = a + 2 by ring]; ring
    _ = ∫ x in a..a + 1, (g (x + 1) - g x) := he.symm
    _ = _ := intervalIntegral.integral_congr (fun x hx => (inner x (hmem hx)).symm)

theorem block_double_integral_bound {a C : ℝ} {h : ℝ → ℂ}
    (H : ∀ y ≥ a, ‖h y‖ ≤ C) :
    ‖∫ x in a..a + 1, ∫ y in x..x + 1, h y‖ ≤ C := by
  have step {t : ℝ} {v : ℝ → ℂ} (hv : ∀ y ≥ t, ‖v y‖ ≤ C) :
      ‖∫ y in t..t + 1, v y‖ ≤ C := by
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := t) (b := t + 1) (f := v) (C := C) (fun y hy => hv y (by
        rw [uIoc_of_le (by linarith)] at hy
        exact hy.1.le))
    simpa using hi
  exact step (fun x hx => step (fun y hy => H y (hx.trans hy)))

theorem block_cpow_norm {a : ℝ} (ha : 1 ≤ a) (s : ℂ) (hs : 0 ≤ s.re + 2) :
    ‖(a : ℂ) ^ (-s) - 2 * ((a + 1 : ℝ) : ℂ) ^ (-s) +
      ((a + 2 : ℝ) : ℂ) ^ (-s)‖ ≤ ‖s * (s + 1)‖ * a ^ (-s.re - 2) := by
  let f := fun t : ℝ => (t : ℂ) ^ (-s)
  let g := fun t : ℝ => (-s) * (t : ℂ) ^ (-s - 1)
  let h := fun t : ℝ => (s * (s + 1)) * (t : ℂ) ^ (-s - 2)
  have pos (x : ℝ) (hx : a ≤ x) : 0 < x := by linarith
  have hf (x : ℝ) (hx : a ≤ x) : HasDerivAt f (g x) x := block_cpow_deriv (pos x hx) _
  have hg (x : ℝ) (hx : a ≤ x) : HasDerivAt g (h x) x := by
    have hd := (block_cpow_deriv (pos x hx) (-s - 1)).const_mul (-s)
    convert hd using 1 <;> dsimp [h, g] <;> ring_nf
  have hh (x : ℝ) (hx : a ≤ x) : ContinuousAt h x :=
    continuousAt_const.mul (block_cpow_deriv (pos x hx) (-s - 2)).continuousAt
  change ‖f a - 2 * f (a + 1) + f (a + 2)‖ ≤ _
  rw [block_double_integral hf hg hh]
  apply block_double_integral_bound
  intro y hy
  dsimp only [h]
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (pos y hy)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simp only [Complex.sub_re, Complex.neg_re, Complex.ofNat_re]
  exact Real.rpow_le_rpow_of_nonpos (pos a le_rfl) hy (by linarith)

theorem block_tail_step {x : ℝ} (hx : 0 < x) :
    6 * (x + 4) ^ (-5 / 2 : ℝ) ≤ x ^ (-3 / 2 : ℝ) - (x + 4) ^ (-3 / 2 : ℝ) := by
  let f := fun t : ℝ => t ^ (-3 / 2 : ℝ)
  let g := fun t : ℝ => (-3 / 2 : ℝ) * t ^ (-5 / 2 : ℝ)
  have hd (t : ℝ) (ht : x ≤ t) : HasDerivAt f (g t) t := by
    simpa only [f, g, show (-3 / 2 : ℝ) - 1 = -5 / 2 by norm_num] using
      (Real.hasDerivAt_rpow_const (p := (-3 / 2 : ℝ)) (Or.inl (ne_of_gt (hx.trans_le ht))))
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f g
    (show x < x + 4 by linarith) (fun t ht => (hd t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => hd t ht.1.le)
  dsimp only [f, g] at he
  rw [show x + 4 - x = 4 by ring] at he
  have hm := Real.rpow_le_rpow_of_nonpos (hx.trans ht.1) ht.2.le
    (show (-5 / 2 : ℝ) ≤ 0 by norm_num)
  linarith
```

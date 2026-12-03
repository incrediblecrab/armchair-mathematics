```lean
open MeasureTheory Complex
open scoped BigOperators Interval

set_option maxHeartbeats 1600000 in
theorem pole_cleared_zeta_truncation_bound {s : ℂ} (hs : 0 < s.re)
    {N M : ℕ} (hN : 0 < N) (hNM : N ≤ M) :
    ‖(s - 1) * (∑ n ∈ Finset.Ico N M, (n : ℂ) ^ (-s)) +
        (M : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)‖ ≤
      (‖s - 1‖ * ‖s‖ / s.re) *
        ((N : ℝ) ^ (-s.re) - (M : ℝ) ^ (-s.re)) := by
  let H : ℝ → ℂ := fun x => (x : ℂ) ^ (1 - s)
  let F : ℝ → ℂ := fun x => (1 - s) * (x : ℂ) ^ (-s)
  let D : ℝ → ℂ := fun x => (1 - s) * ((-s) * (x : ℂ) ^ (-s - 1))
  let B : ℝ → ℝ := fun x => -(‖s - 1‖ * ‖s‖ / s.re) * x ^ (-s.re)
  have hp (z : ℂ) {x : ℝ} (hx : 0 < x) :
      HasDerivAt (fun y : ℝ => (y : ℂ) ^ z) (z * (x : ℂ) ^ (z - 1)) x := by
    have hx₀ : x ≠ 0 := hx.ne'
    have hxℂ : (x : ℂ) ≠ 0 := by exact_mod_cast hx₀
    have hsl : (x : ℂ) ∈ Complex.slitPlane := Or.inl hx
    first
    | apply hasDerivAt_ofReal_cpow_const <;> solve_by_elim [Or.inl, Or.inr]
    | apply HasStrictDerivAt.hasDerivAt
      apply hasStrictDerivAt_ofReal_cpow_const <;> solve_by_elim [Or.inl, Or.inr]
    | have hz : HasDerivAt (fun w : ℂ => w ^ z) (z * (x : ℂ) ^ (z - 1)) (x : ℂ) := by
        first
        | apply hasDerivAt_cpow_const <;> solve_by_elim [Or.inl, Or.inr]
        | apply HasStrictDerivAt.hasDerivAt
          apply hasStrictDerivAt_cpow_const <;> solve_by_elim [Or.inl, Or.inr]
        | rw [mul_comm z]
          apply HasStrictDerivAt.hasDerivAt
          apply hasStrictDerivAt_cpow_const <;> solve_by_elim [Or.inl, Or.inr]
        | simpa [mul_comm] using ((hasDerivAt_id (x : ℂ)).cpow_const z hsl)
        | rw [← mul_one (z * (x : ℂ) ^ (z - 1))]
          exact (hasDerivAt_id (x : ℂ)).cpow_const hsl
        | apply HasStrictDerivAt.hasDerivAt
          exact?
      first
      | exact hz.comp_ofReal
      | simpa using
          (((hz.hasFDerivAt.restrictScalars ℝ).comp x
            Complex.ofRealCLM.hasFDerivAt).hasDerivAt)
  have hH {x : ℝ} (hx : 0 < x) : HasDerivAt H (F x) x := by
    simpa only [H, F, show (1 - s) - 1 = -s by ring] using hp (1 - s) hx
  have hF {x : ℝ} (hx : 0 < x) : HasDerivAt F (D x) x :=
    (hp (-s) hx).const_mul (1 - s)
  have hB {x : ℝ} (hx : 0 < x) : HasDerivAt B ‖D x‖ x := by
    have hr : HasDerivAt (fun y : ℝ => y ^ (-s.re))
        ((-s.re) * x ^ (-s.re - 1)) x := by
      apply Real.hasDerivAt_rpow_const
      exact Or.inl hx.ne'
    have hn : ‖(x : ℂ) ^ (-s - 1)‖ = x ^ (-s.re - 1) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx] <;> simp
    have hv : ‖D x‖ = (-(‖s - 1‖ * ‖s‖ / s.re)) *
        ((-s.re) * x ^ (-s.re - 1)) := by
      simp only [D, norm_mul, norm_neg, norm_sub_rev (1 : ℂ) s, hn]
      field_simp [hs.ne'] <;> ring
    rw [hv]
    exact hr.const_mul _
  have hpos {a b x : ℝ} (ha : 0 < a) (hab : a ≤ b) (hx : x ∈ Set.uIcc a b) :
      0 < x := by
    rw [Set.uIcc_of_le hab] at hx
    exact ha.trans_le hx.1
  have hnormInt (g : ℝ → ℂ) {a b : ℝ} (hab : a ≤ b) :
      ‖∫ x in a..b, g x‖ ≤ ∫ x in a..b, ‖g x‖ := by
    simp only [intervalIntegral.integral_of_le hab]
    exact norm_integral_le_integral_norm _
  have hosc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
      ‖F b - F a‖ ≤ B b - B a := by
    have hc : ContinuousOn D (Set.uIcc a b) := by
      intro x hx
      exact (continuousAt_const.mul (continuousAt_const.mul
        (hp (-s - 1) (hpos ha hab hx)).continuousAt)).continuousWithinAt
    have hi : IntervalIntegrable D volume a b := hc.intervalIntegrable
    have hf : (∫ x in a..b, D x) = F b - F a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx => hF (hpos ha hab hx)) hi
    have hb : (∫ x in a..b, ‖D x‖) = B b - B a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx => hB (hpos ha hab hx)) hi.norm
    rw [← hf, ← hb]
    exact hnormInt D hab
  have hcell (a : ℝ) (ha : 0 < a) :
      ‖H (a + 1) - H a - F a‖ ≤ B (a + 1) - B a := by
    have hab : a ≤ a + 1 := by linarith
    have hc : ContinuousOn F (Set.uIcc a (a + 1)) :=
      fun x hx => (hF (hpos ha hab hx)).continuousAt.continuousWithinAt
    have hi : IntervalIntegrable F volume a (a + 1) := hc.intervalIntegrable
    have he : (∫ x in a..a + 1, F x) = H (a + 1) - H a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx => hH (hpos ha hab hx)) hi
    have herr : (∫ x in a..a + 1, F x - F a) = H (a + 1) - H a - F a := by
      rw [intervalIntegral.integral_sub hi intervalIntegrable_const, he,
        intervalIntegral.integral_const, show a + 1 - a = 1 by ring, one_smul]
    rw [← herr]
    calc
      _ ≤ ∫ x in a..a + 1, ‖F x - F a‖ := hnormInt _ hab
      _ ≤ ∫ _ in a..a + 1, (B (a + 1) - B a) := by
        apply intervalIntegral.integral_mono_on hab
          (hi.sub intervalIntegrable_const).norm intervalIntegrable_const
        intro x hx
        have h₁ := hosc ha hx.1
        have h₂ := hosc (ha.trans_le hx.1) hx.2
        linarith only [h₁, h₂, norm_nonneg (F (a + 1) - F x)]
      _ = _ := by simp [intervalIntegral.integral_const]
  have hsum :
      ‖H M - H N - ∑ n ∈ Finset.Ico N M, F n‖ ≤ B M - B N := by
    induction M, hNM using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hm' : 0 < (m : ℝ) := by exact_mod_cast hN.trans_le hm
      rw [Finset.sum_Ico_succ_top hm, Nat.cast_succ]
      calc
        _ = ‖(H m - H N - ∑ n ∈ Finset.Ico N m, F n) +
              (H ((m : ℝ) + 1) - H m - F m)‖ := by congr 1 <;> abel
        _ ≤ _ := norm_add_le _ _
        _ ≤ (B m - B N) + (B ((m : ℝ) + 1) - B m) :=
          add_le_add ih (hcell _ hm')
        _ = _ := by ring
  calc
    _ = ‖H M - H N - ∑ n ∈ Finset.Ico N M, F n‖ := by
      simp only [H, F, Complex.ofReal_natCast, ← Finset.mul_sum]
      congr 1 <;> ring
    _ ≤ _ := hsum
    _ = _ := by dsimp [B]; ring
```

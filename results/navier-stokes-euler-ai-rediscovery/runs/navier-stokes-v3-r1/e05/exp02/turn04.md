```lean
namespace DyadicRestart

noncomputable def heatAtom (ν r a x : ℝ) : ℝ :=
  (r * a) * Real.exp (-(ν * r^2 * x))

private theorem exp_integral_bound {c : ℝ} (hc : 0 < c) (h : ℝ) :
    (∫ x in (0 : ℝ)..h, Real.exp (-(c * x))) ≤ 1 / c := by
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => -Real.exp (-(c*y)) / c)
      (Real.exp (-(c*x))) x := by
    have hh := (((hasDerivAt_id x).const_mul c).neg.exp.neg.div_const c)
    convert hh using 1 <;> dsimp <;> field_simp [hc.ne'] <;> ring
  have hi : IntervalIntegrable (fun y : ℝ => Real.exp (-(c*y))) volume 0 h :=
    Continuous.intervalIntegrable (by fun_prop) ..
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hi,
    ← sub_div, div_le_div_iff_of_pos_right hc]
  simp only [mul_zero, neg_zero, Real.exp_zero]
  linarith [Real.exp_pos (-(c*h))]

theorem integrated_pair {ν r s a b : ℝ} (hν : 0 < ν)
    (hr : 0 < r) (hs : 0 < s) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : ℝ) :
    (∫ x in (0 : ℝ)..h, heatAtom ν r a x * heatAtom ν s b x) ≤
      (r*s / (r^2+s^2)) * a * b / ν := by
  have he (x : ℝ) : heatAtom ν r a x * heatAtom ν s b x =
      ((r*a)*(s*b)) * Real.exp (-(ν*(r^2+s^2)*x)) := by
    unfold heatAtom
    rw [show -(ν*(r^2+s^2)*x) = -(ν*r^2*x) + -(ν*s^2*x) by ring, Real.exp_add]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul]
  calc
    _ ≤ ((r*a)*(s*b)) * (1 / (ν*(r^2+s^2))) :=
      mul_le_mul_of_nonneg_left (exp_integral_bound (by positivity) h) (by positivity)
    _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring

theorem integrated_finite {ν : ℝ} (hν : 0 < ν) (r a : ℕ → ℝ)
    (hr : ∀ j, 0 < r j) (ha : ∀ j, 0 ≤ a j) (n : ℕ) (h : ℝ) :
    (∫ x in (0 : ℝ)..h, (∑ j ∈ Finset.range n, heatAtom ν (r j) (a j) x)^2) ≤
      ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
        (r j*r k / ((r j)^2+(r k)^2)) * a j * a k / ν := by
  have he (x : ℝ) : (∑ j ∈ Finset.range n, heatAtom ν (r j) (a j) x)^2 =
      ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
        heatAtom ν (r j) (a j) x * heatAtom ν (r k) (a k) x := by
    rw [pow_two, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_le_sum
    intro j _
    rw [intervalIntegral.integral_finsetSum]
    · exact Finset.sum_le_sum fun k _ => integrated_pair hν (hr j) (hr k) (ha j) (ha k) h
    · intro k _
      exact Continuous.intervalIntegrable (by unfold heatAtom; fun_prop) ..
  · intro j _
    exact Continuous.intervalIntegrable (by unfold heatAtom; fun_prop) ..

theorem bounded_mass_shell {a b : ℕ → ℝ} {ν B : ℝ}
    (hB : 0 < B) (hb : Summable b) (hBsum : (∑' j, b j) ≤ B)
    (ha : ∀ j, 0 ≤ a j) (hab : ∀ j, a j ≤ 2 * b j)
    (hS : ν ^ 2 / 96 < ∑' j, (a j) ^ 2) :
    ∃ j, ν ^ 2 / (384 * B) < b j := by
  by_contra! hsmall
  let c := ν ^ 2 / (384 * B)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hle (j : ℕ) : (a j) ^ 2 ≤ (4 * c) * b j := calc
    (a j) ^ 2 = a j * a j := pow_two _
    _ ≤ (2 * c) * a j := mul_le_mul_of_nonneg_right
      ((hab j).trans (mul_le_mul_of_nonneg_left (hsmall j) (by norm_num))) (ha j)
    _ ≤ (2 * c) * (2 * b j) := mul_le_mul_of_nonneg_left (hab j) (by positivity)
    _ = _ := by ring
  have hg : Summable (fun j => (4 * c) * b j) := hb.mul_left _
  have hs : Summable (fun j => (a j) ^ 2) :=
    Summable.of_nonneg_of_le (fun j => sq_nonneg (a j)) hle hg
  have hu : (∑' j, (4 * c) * b j) ≤ ν ^ 2 / 96 := by
    rw [tsum_mul_left]
    calc
      (4 * c) * (∑' j, b j) ≤ (4 * c) * B :=
        mul_le_mul_of_nonneg_left hBsum (by positivity)
      _ = _ := by
        dsimp [c]
        field_simp [hB.ne']
        <;> ring
  exact (not_lt_of_ge ((hs.tsum_le_tsum hle hg).trans hu)) hS

end DyadicRestart

#check intervalIntegral.integral_finsetSum
#check MeasureTheory.eLpNorm_mono_ae
#check MeasureTheory.lintegral_iSup
#check Summable.sum_le_tsum
#check ENNReal.ofReal_le_ofReal
#check intervalIntegral.integral_of_le
#check MeasureTheory.IntegrableOn
#check Continuous.integrableOn_Icc
```

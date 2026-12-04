```lean
namespace PeriodFour

open Set Filter Topology

noncomputable section

def F (s : ℂ) (x : ℝ) : ℂ := (x : ℂ) ^ (-s)
def block (s : ℂ) (a : ℝ) : ℂ :=
  F s a - 2 * F s (a + 1) + F s (a + 2)
def G (s : ℂ) : ℂ := ∑' k : ℕ, block s (4 * (k : ℝ) + 1)
def center (n : ℝ) : ℂ := 2 + (n : ℂ) * Complex.I

theorem finite_regroup (f : ℕ → ℂ) (N : ℕ) :
    (∑ j ∈ Finset.range (4*N), f (j+1)) -
        3*(∑ j ∈ Finset.range (2*N), f (2*(j+1))) +
        2*(∑ j ∈ Finset.range N, f (4*(j+1))) =
      ∑ k ∈ Finset.range N, (f (4*k+1) - 2*f (4*k+2) + f (4*k+3)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [show 4*(n+1) = 4*n+1+1+1+1 by omega, show 2*(n+1) = 2*n+1+1 by omega]
    simp only [Finset.sum_range_succ]
    rw [show 2*(2*n+1) = 4*n+2 by omega,
      show 2*(2*n+1+1) = 4*n+4 by omega, show 4*(n+1) = 4*n+4 by omega]
    linear_combination ih

private def f (s : ℂ) (n : ℕ) : ℂ := (n : ℂ)^(-s)
def q (s : ℂ) : ℂ := (2 : ℂ)^(-s)
def multiplier (s : ℂ) : ℂ := (1-q s)*(1-2*q s)

private theorem f_mul (s : ℂ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    f s (m*n) = f s m * f s n := by
  have H (k : ℕ) (hk : 0 < k) : f s k = Complex.exp (((Real.log (k : ℝ) : ℝ) : ℂ) * (-s)) := by
    rw [f, Complex.cpow_def_of_ne_zero (by exact_mod_cast hk.ne'),
      Complex.ofReal_log (Nat.cast_nonneg k)]
    simp
  rw [H _ (Nat.mul_pos hm hn), H _ hm, H _ hn, Nat.cast_mul,
    Real.log_mul (by exact_mod_cast hm.ne') (by exact_mod_cast hn.ne'),
    Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem stretch (c : ℕ) (hc : 0 < c) : Tendsto (fun n : ℕ => c*n) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro b
  refine ⟨b, fun n hn => hn.trans ?_⟩
  simpa using Nat.mul_le_mul_right n (show 1 ≤ c from hc)

theorem identity_of_dirichlet_limit {s Z : ℂ}
    (hZ : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, f s (j+1)) atTop (𝓝 Z))
    (hB : Summable (fun k : ℕ => block s (4*(k : ℝ)+1))) :
    G s = multiplier s * Z := by
  let P := fun n : ℕ => ∑ j ∈ Finset.range n, f s (j+1)
  have he (n : ℕ) :
      ∑ k ∈ Finset.range n, block s (4*(k : ℝ)+1) =
        P (4*n) - 3*(q s * P (2*n)) + 2*((q s * q s)*P n) := by
    have h₁ (k : ℕ) : block s (4*(k : ℝ)+1) =
        f s (4*k+1) - 2*f s (4*k+2) + f s (4*k+3) := by
      unfold block F f
      push_cast
      congr 1 <;> congr 1 <;> first | rfl | ring_nf
    have h₂ (j : ℕ) : f s (2*(j+1)) = q s * f s (j+1) := by
      simpa [f, q] using f_mul s (m := 2) (n := j+1) (by decide) (by omega)
    have h₄ (j : ℕ) : f s (4*(j+1)) = (q s * q s) * f s (j+1) := by
      rw [show 4*(j+1) = 2*(2*(j+1)) by omega, f_mul s (by decide) (by omega), h₂]
      simp [q, f, mul_assoc]
    simp_rw [h₁]
    rw [← finite_regroup]
    simp_rw [h₂, h₄]
    simp only [P, Finset.mul_sum]
  have hL : Tendsto (fun n => P (4*n) - 3*(q s * P (2*n)) + 2*((q s*q s)*P n))
      atTop (𝓝 (Z - 3*(q s*Z) + 2*((q s*q s)*Z))) :=
    ((hZ.comp (stretch 4 (by decide))).sub
      (((hZ.comp (stretch 2 (by decide))).const_mul (q s)).const_mul 3)).add
        ((hZ.const_mul (q s*q s)).const_mul 2)
  have hL' := hL.congr (fun n => (he n).symm)
  calc
    G s = _ := tendsto_nhds_unique hB.hasSum.tendsto_sum_nat hL'
    _ = _ := by unfold multiplier; ring

private theorem inv_sq_step (k : ℕ) :
    (1 : ℝ)/((k:ℝ)+3)^2 ≤ 1/((k:ℝ)+2) - 1/((k:ℝ)+3) := by
  have ha : 0 < (k : ℝ)+2 := by positivity
  have hb : 0 < (k : ℝ)+3 := by positivity
  field_simp
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

private theorem norm_center_term (t : ℝ) {j : ℕ} (hj : 0 < j) :
    ‖f (center t) j‖ = 1/(j : ℝ)^2 := by
  have he : (center t).re = 2 := by simp [center]
  have h : ‖((j : ℝ) : ℂ)^(-(center t))‖ = (j : ℝ)^(-((center t).re)) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hj), Complex.neg_re]
  simpa [f, he, Real.rpow_neg (Nat.cast_nonneg j), one_div] using h

private theorem center_partial (t : ℝ) (n : ℕ) :
    ‖(∑ j ∈ Finset.range n, f (center t) (j+3))‖ ≤ 1/2 - 1/((n:ℝ)+2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    refine (norm_add_le _ _).trans ?_
    have hn := norm_center_term t (j := n+3) (by omega)
    push_cast at hn
    rw [hn, show (n : ℝ)+1+2 = (n:ℝ)+3 by ring]
    linarith [inv_sq_step n]

theorem center_lower_of_dirichlet_limit {t : ℝ} {Z : ℂ}
    (hZ : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, f (center t) (j+1)) atTop (𝓝 Z)) :
    1/4 ≤ ‖Z‖ := by
  let P := fun n : ℕ => ∑ j ∈ Finset.range n, f (center t) (j+1)
  have he (n : ℕ) : P (n+2) = 1 + f (center t) 2 +
      ∑ j ∈ Finset.range n, f (center t) (j+3) := by
    unfold P
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp [f]
    ring
  have hb (n : ℕ) : 1/4 ≤ ‖P (n+2)‖ := by
    have hz : (1 : ℂ) = P (n+2) - (f (center t) 2 +
        ∑ j ∈ Finset.range n, f (center t) (j+3)) := by rw [he]; ring
    have ht := norm_sub_le (P (n+2)) (f (center t) 2 +
        ∑ j ∈ Finset.range n, f (center t) (j+3))
    rw [← hz, norm_one] at ht
    have h₂ : ‖f (center t) 2‖ = 1/4 := by
      convert norm_center_term t (j := 2) (by decide) using 1 <;> norm_num
    have ht' := norm_add_le (f (center t) 2) (∑ j ∈ Finset.range n, f (center t) (j+3))
    linarith [center_partial t n, show 0 ≤ 1/((n:ℝ)+2) by positivity]
  have hT : Tendsto (fun n : ℕ => n+2) atTop atTop :=
    tendsto_atTop_atTop.mpr (fun b => ⟨b, fun n hn => by omega⟩)
  exact ge_of_tendsto (hZ.comp hT).norm (Eventually.of_forall hb)

theorem center_product_lower {t : ℝ} {Z : ℂ} (hZ : 1/4 ≤ ‖Z‖) :
    3/32 ≤ ‖multiplier (center t) * Z‖ := by
  have hq : ‖q (center t)‖ = 1/4 := by
    simpa [f, q] using norm_center_term t (j := 2) (by decide)
  have h₁ : 3/4 ≤ ‖1-q (center t)‖ := by
    have h := norm_add_le (1-q (center t)) (q (center t))
    rw [sub_add_cancel, norm_one, hq] at h
    linarith
  have h₂ : 1/2 ≤ ‖1-2*q (center t)‖ := by
    have h := norm_add_le (1-2*q (center t)) (2*q (center t))
    rw [sub_add_cancel, norm_one, norm_mul, hq] at h
    norm_num at h
    linarith
  unfold multiplier
  rw [norm_mul, norm_mul]
  calc
    (3/32 : ℝ) = (3/4)*(1/2)*(1/4) := by norm_num
    _ ≤ _ := mul_le_mul (mul_le_mul h₁ h₂ (by norm_num) (norm_nonneg _)) hZ
      (by norm_num) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

end
end PeriodFour

#check riemannZeta_def_of_one_lt_re
#check zeta_eq_tsum_one_div_nat_cpow
#check Complex.summable_one_div_nat_cpow
#check Complex.summable_nat_cpow
#check summable_nat_add_iff
#check Complex.cpow_neg
#check Complex.differentiableOn_tsum_of_summable_norm
#check differentiableOn_tsum_of_summable_norm
#check AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
#check differentiableAt_riemannZeta
```

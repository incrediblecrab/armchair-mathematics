```lean
namespace GrowingDisk

open Filter Topology
noncomputable section

def X (s : ℂ) : ℂ := 1 + s * (s - 1) * completedRiemannZeta₀ s

theorem analyticAt_X (s : ℂ) : AnalyticAt ℂ X s := by
  apply Differentiable.analyticAt
  unfold X
  have hd := differentiable_completedZeta₀
  fun_prop

theorem X_eq_zeta {s : ℂ} (hp : 0 < s.re) (h1 : s ≠ 1) :
    X s = (s * (s - 1) * s.Gammaℝ) * riemannZeta s := by
  have h0 : s ≠ 0 := by rintro rfl; simp at hp
  have hn : 1 - s ≠ 0 := sub_ne_zero.mpr h1.symm
  have hG := Gammaℝ_ne_zero_of_re_pos hp
  rw [X, riemannZeta_def_of_ne_zero h0, completedRiemannZeta_eq]
  field_simp [h0, hn, hG] <;> ring

theorem X_two_ne : X 2 ≠ 0 := by
  have hp : 0 < (2 : ℂ).re := by change (0 : ℝ) < 2; norm_num
  have h1 : (2 : ℂ) ≠ 1 := by norm_num
  rw [X_eq_zeta hp h1]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr h1))
    (Gammaℝ_ne_zero_of_re_pos hp))
    (riemannZeta_ne_zero_of_one_le_re (by change (1 : ℝ) ≤ 2; norm_num))

theorem order_X {z : ℂ} (hz : 0 < z.re) (hz1 : z ≠ 1) :
    analyticOrderAt X z = analyticOrderAt riemannZeta z := by
  let U := {w : ℂ | 0 < w.re} ∩ ({1} : Set ℂ)ᶜ
  have hu : U ∈ 𝓝 z :=
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      isClosed_singleton.isOpen_compl).mem_nhds ⟨hz, hz1⟩
  let F := fun w : ℂ => w * (w-1) * w.Gammaℝ
  have hg : AnalyticAt ℂ Complex.Gammaℝ z := by
    apply DifferentiableOn.analyticAt (s := U) _ hu
    intro w hw
    have hw0 : 0 < w.re := hw.1
    have ha (n : ℕ) : w / 2 ≠ -(n : ℂ) := by
      intro he
      have hh := congrArg Complex.re he
      norm_num [Complex.div_re, Complex.normSq_apply] at hh
      linarith [Nat.cast_nonneg (α := ℝ) n]
    apply DifferentiableAt.differentiableWithinAt
    first
    | exact differentiableAt_Gammaℝ_of_re_pos hw0
    | exact differentiableAt_Gammaℝ hw0
    | unfold Complex.Gammaℝ
      apply DifferentiableAt.mul
      · fun_prop (disch := first | positivity | norm_cast; exact Real.pi_ne_zero)
      · apply DifferentiableAt.comp w _ (by fun_prop : DifferentiableAt ℂ (fun v : ℂ => v/2) w)
        first | exact Complex.differentiableAt_Gamma ha | exact Complex.differentiableAt_Gamma _ ha
    | exact?
  have hf : AnalyticAt ℂ F z :=
    (analyticAt_id.mul (analyticAt_id.sub analyticAt_const)).mul hg
  have hf0 : F z ≠ 0 := by
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz
    exact mul_ne_zero (mul_ne_zero hz0 (sub_ne_zero.mpr hz1)) (Gammaℝ_ne_zero_of_re_pos hz)
  have hζ : AnalyticAt ℂ riemannZeta z := by
    apply DifferentiableOn.analyticAt (s := U) _ hu
    exact fun w hw => (differentiableAt_riemannZeta (show w ≠ 1 from hw.2)).differentiableWithinAt
  have hloc : X =ᶠ[𝓝 z] F * riemannZeta := by
    filter_upwards [hu] with w hw
    exact X_eq_zeta hw.1 hw.2
  rw [analyticOrderAt_congr hloc, analyticOrderAt_mul hf hζ,
    analyticOrderAt_eq_zero.mpr (Or.inr hf0), zero_add]

theorem divisor_X {K : Set ℂ} {z : ℂ} (hz : z ∈ K) :
    MeromorphicOn.divisor X K z = ((analyticOrderAt X z).toNat : ℤ) := by
  have hm : MeromorphicOn X K := fun w _ => (analyticAt_X w).meromorphicAt
  rw [MeromorphicOn.divisor_apply hm hz, (analyticAt_X z).meromorphicOrderAt_eq]
  cases analyticOrderAt X z using ENat.recTopCoe <;> rfl

theorem inner_radius {T R : ℝ} (hTR : T + 2 ≤ R) {z : ℂ}
    (hz : z ∈ nontrivialZerosUpTo T) : ‖(2 : ℂ)-z‖ ≤ R := by
  obtain ⟨⟨_, hr, hr'⟩, hi, hi'⟩ := hz
  have H := Complex.norm_le_abs_re_add_abs_im (2-z)
  rw [Complex.sub_re, Complex.sub_im, show (2 : ℂ).re = 2 from rfl,
    show (2 : ℂ).im = 0 from rfl, zero_sub, abs_neg, abs_of_pos hi,
    abs_of_nonneg (by linarith : 0 ≤ 2-z.re)] at H
  linarith

theorem growing_disk_jensen {T R : ℝ} (hR : 0 < R) (hTR : T+2 ≤ R) :
    (zeroCount T : ℝ) * Real.log 2 + Real.log ‖X 2‖ ≤
      Real.circleAverage (fun z => Real.log ‖X z‖) 2 (2*R) := by
  classical
  let K := Metric.closedBall (2 : ℂ) |2*R|
  let D := MeromorphicOn.divisor X K
  have hcomp : IsCompact K := isCompact_closedBall _ _
  have hfin : (Function.support (D : ℂ → ℤ)).Finite := by
    first | exact D.finiteSupport hcomp | exact D.finite_support hcomp | exact?
  have hwithin : Function.support (D : ℂ → ℤ) ⊆ K := by
    first | exact D.supportWithin | exact D.support_subset | exact?
  let A := hfin.toFinset
  let n := (nontrivialZerosUpTo T).indicator zetaZeroOrder
  let q := fun z : ℂ => (D z : ℝ) * Real.log (2*R*‖(2 : ℂ)-z‖⁻¹)
  have hrad : |2*R| = 2*R := abs_of_pos (by positivity)
  have hdist (z : ℂ) : z ∈ K ↔ ‖(2 : ℂ)-z‖ ≤ 2*R := by
    rw [← dist_eq_norm, dist_comm]
    simp [K, Metric.mem_closedBall, hrad]
  have hD (z : ℂ) (hz : z ∈ nontrivialZerosUpTo T) : D z = (zetaZeroOrder z : ℤ) := by
    have hr := inner_radius hTR hz
    have h1 : z ≠ 1 := by
      intro he
      have hh := hz.1.2.2
      simp [he] at hh
    rw [show D z = _ from divisor_X ((hdist z).mpr (by linarith)),
      order_X hz.1.2.1 h1]
    rfl
  have hnA : Function.support n ⊆ (A : Set ℂ) := by
    intro z hz
    change n z ≠ 0 at hz
    by_cases hm : z ∈ nontrivialZerosUpTo T
    · apply hfin.mem_toFinset.mpr
      change D z ≠ 0
      rw [hD z hm]
      exact_mod_cast (show zetaZeroOrder z ≠ 0 by simpa [n, hm] using hz)
    · simp [n, hm] at hz
  have hqA : Function.support q ⊆ (A : Set ℂ) := by
    intro z hz
    apply hfin.mem_toFinset.mpr
    change D z ≠ 0
    intro h0
    exact hz (by simp [q, h0])
  have hN : zeroCount T = ∑ z ∈ A, n z := by
    rw [zeroCount, finsum_mem_def]
    exact finsum_eq_sum_of_support_subset _ hnA
  have hJ := (show AnalyticOnNhd ℂ X K from fun z _ => analyticAt_X z).circleAverage_log_norm
    (c := (2 : ℂ)) (R := 2*R) X_two_ne
  rw [hJ]
  apply add_le_add_right
  change _ ≤ ∑ᶠ z, q z
  rw [finsum_eq_sum_of_support_subset _ hqA, hN, Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro z hzA
  have hzK := hwithin (hfin.mem_toFinset.mp hzA)
  have hzD : 0 ≤ (D z : ℝ) := by
    have h := divisor_X hzK
    change 0 ≤ ((MeromorphicOn.divisor X K z : ℤ) : ℝ)
    rw [h]
    positivity
  by_cases hm : z ∈ nontrivialZerosUpTo T
  · have hr := inner_radius hTR hm
    have hn0 : 0 < ‖(2 : ℂ)-z‖ := by
      apply norm_pos_iff.mpr
      intro he
      have hh := hm.1.2.2
      rw [← sub_eq_zero.mp he] at hh
      norm_num at hh
    have hw : (2 : ℝ) ≤ 2*R*‖(2 : ℂ)-z‖⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hn0]
      linarith
    simp only [n, Set.indicator_of_mem hm, q, hD z hm, Int.cast_natCast]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hw) (Nat.cast_nonneg _)
  · simp only [n, Set.indicator_of_notMem hm, Nat.cast_zero, zero_mul, q]
    apply mul_nonneg hzD
    by_cases h0 : (2 : ℂ)-z = 0
    · simp [h0]
    · apply Real.log_nonneg
      rw [← div_eq_mul_inv, le_div_iff₀ (norm_pos_iff.mpr h0), one_mul]
      exact (hdist z).mp hzK

example (c : ℂ) (r : ℝ) :
    CircleIntegrable (fun z => Real.log ‖X z‖) c r := by
  have h : MeromorphicOn X (Metric.sphere c |r|) := fun z _ => (analyticAt_X z).meromorphicAt
  first | exact h.circleIntegrable_log_norm | exact?

example (s : ℂ) (h : completedRiemannZeta₀ s = 0) : completedRiemannZeta₀ s = 0 := by
  unfold completedRiemannZeta₀ HurwitzZeta.completedHurwitzZetaEven₀ WeakFEPair.Λ₀
    WeakFEPair.f_modif mellin at h
  dsimp only [HurwitzZeta.hurwitzEvenFEPair] at h
  trace_state
  exact h

#check Complex.differentiableAt_Gammaℝ
#check Complex.differentiableAt_Gamma
#check finsum_eq_sum_of_support_subset
#check MeasureTheory.Real.volume_Ioi
#check Real.circleAverage_const

end
end GrowingDisk
```

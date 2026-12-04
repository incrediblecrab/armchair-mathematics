```lean
open Metric

theorem notP_forces_exponential_reciprocal_jet_cost (hn : ¬ P) :
    ∃ w : ℂ, 0 < ‖w‖ ∧ ‖w‖ < 1 ∧ liXiPull w = 0 ∧
      ∀ R : ℝ, ‖w‖ < R → R < 1 → ∃ M : ℝ, 0 ≤ M ∧
        ∀ (n : ℕ) (b : ℕ → ℂ),
          (∀ k < n, iteratedDeriv k (fun z : ℂ =>
            1 - liXiPull z * (∑ j ∈ Finset.range n, b j * z ^ j)) 0 = 0) →
          1 - ‖w‖ / R ≤
            (1 + M * (∑ j ∈ Finset.range n, ‖b j‖ * R ^ j)) * (‖w‖ / R) ^ n := by
  obtain ⟨s, hl, hu, hz⟩ := counterexample_in_right_strip.mp hn
  have hs : s ≠ 0 := by rintro rfl; norm_num at hl
  have h1 : s ≠ 1 := by rintro rfl; norm_num at hu
  let w : ℂ := 1 - s⁻¹
  have hcoord : (1 - w)⁻¹ = s := by simp [w]
  have hwpos : 0 < ‖w‖ := by
    apply norm_pos_iff.mpr
    intro he
    exact h1 (by simpa [he] using hcoord.symm)
  have hwlt : ‖w‖ < 1 := by
    rw [show w = (s - 1) / s by dsimp [w]; field_simp [hs],
      norm_div, div_lt_one (norm_pos_iff.mpr hs)]
    by_contra! hle
    have hsq := pow_le_pow_left₀ (norm_nonneg s) hle 2
    rw [Complex.sq_norm, Complex.sq_norm] at hsq
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, sub_zero] at hsq
    nlinarith
  have hwzero : liXiPull w = 0 := by
    change cayleyFilledXi ((1 - w)⁻¹) = 0
    rw [hcoord]
    exact (cayleyFilledXi_eq_zero_iff hl h1).mpr hz
  refine ⟨w, hwpos, hwlt, hwzero, ?_⟩
  intro R hwR hR
  have hRpos : 0 < R := hwpos.trans hwR
  have hd (z : ℂ) (hz' : z ∈ closedBall (0 : ℂ) R) :
      DifferentiableAt ℂ liXiPull z := by
    have hnz : (1 : ℂ) - z ≠ 0 := by
      intro he
      have hb := mem_closedBall.mp hz'
      rw [← sub_eq_zero.mp he, dist_zero_right, norm_one] at hb
      exact (not_lt_of_ge hb) hR
    have hi : DifferentiableAt ℂ (fun u : ℂ => (1 - u)⁻¹) z := by
      fun_prop (disch := assumption)
    exact (cayleyFilledXi_entire ((1 - z)⁻¹)).comp z hi
  have hcont : ContinuousOn (fun z : ℂ => ‖liXiPull z‖) (closedBall 0 R) :=
    fun z hz' => (hd z hz').continuousAt.norm.continuousWithinAt
  have hbdd : BddAbove ((fun z : ℂ => ‖liXiPull z‖) '' closedBall 0 R) := by
    first
    | exact (isCompact_closedBall (0 : ℂ) R).bddAbove_image hcont
    | exact ((isCompact_closedBall (0 : ℂ) R).image_of_continuousOn hcont).bddAbove
  obtain ⟨M, hM⟩ := hbdd
  refine ⟨max 0 M, le_max_left _ _, ?_⟩
  intro n b hjet
  let T (z : ℂ) := ∑ j ∈ Finset.range n, b j * z ^ j
  let B := ∑ j ∈ Finset.range n, ‖b j‖ * R ^ j
  let D := 1 + max 0 M * B
  let f (z : ℂ) := 1 - liXiPull z * T z
  have hT (z : ℂ) (hz' : z ∈ sphere (0 : ℂ) R) : ‖T z‖ ≤ B := by
    have he : ‖z‖ = R := by simpa using mem_sphere.mp hz'
    calc
      ‖T z‖ ≤ ∑ j ∈ Finset.range n, ‖b j * z ^ j‖ := norm_sum_le _ _
      _ = B := by simp only [B, norm_mul, norm_pow, he]
  have hdf (z : ℂ) (hz' : z ∈ closedBall (0 : ℂ) R) : DifferentiableAt ℂ f z := by
    have ht : DifferentiableAt ℂ T z := by dsimp only [T]; fun_prop
    have hx := hd z hz'
    dsimp only [f]
    fun_prop
  have hf : DiffContOnCl ℂ f (ball 0 R) :=
    ⟨fun z hz' => (hdf z (ball_subset_closedBall hz')).differentiableWithinAt,
     fun z hz' => (hdf z ((closure_minimal ball_subset_closedBall isClosed_closedBall)
       hz')).continuousAt.continuousWithinAt⟩
  have hbound (z : ℂ) (hz' : z ∈ sphere (0 : ℂ) R) : ‖f z‖ ≤ D := by
    have hzc : z ∈ closedBall (0 : ℂ) R := mem_closedBall.mpr (mem_sphere.mp hz').le
    have hx : ‖liXiPull z‖ ≤ max 0 M :=
      (show ‖liXiPull z‖ ≤ M from hM ⟨z, hzc, rfl⟩).trans (le_max_right _ _)
    calc
      ‖f z‖ ≤ ‖(1 : ℂ)‖ + ‖liXiPull z * T z‖ := norm_sub_le _ _
      _ ≤ D := by
        rw [norm_one, norm_mul]
        exact add_le_add (le_refl (1 : ℝ))
          (mul_le_mul hx (hT z hz') (norm_nonneg _) (le_max_left _ _))
  let q := ‖w‖ / R
  have hq0 : 0 ≤ q := div_nonneg hwpos.le hRpos.le
  have hq1 : q < 1 := (div_lt_one hRpos).mpr hwR
  let a (j : ℕ) := ((j.factorial : ℂ)⁻¹ * iteratedDeriv j f 0) * w ^ j
  have ha (j : ℕ) : ‖a j‖ ≤ D * q ^ j := by
    have H := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hRpos hf hbound
    have hc : ‖(j.factorial : ℂ)⁻¹ * iteratedDeriv j f 0‖ ≤ D / R ^ j := by
      rw [show (j.factorial : ℂ)⁻¹ * iteratedDeriv j f 0 =
            iteratedDeriv j f 0 / (j.factorial : ℂ) by ring,
        norm_div, Complex.norm_natCast, div_le_iff₀ (show 0 < (j.factorial : ℝ) by positivity)]
      simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using H
    calc
      ‖a j‖ = ‖(j.factorial : ℂ)⁻¹ * iteratedDeriv j f 0‖ * ‖w‖ ^ j := by
        simp only [a, norm_mul, norm_pow]
      _ ≤ D / R ^ j * ‖w‖ ^ j :=
        mul_le_mul_of_nonneg_right hc (pow_nonneg hwpos.le _)
      _ = D * q ^ j := by dsimp only [q]; rw [div_pow]; ring
  have hg := hasSum_geometric_of_lt_one hq0 hq1
  have hsum : Summable (fun j => ‖a j‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ha (hg.mul_left D).summable
  have hwball : w ∈ ball (0 : ℂ) R := mem_ball.mpr (by simpa using hwR)
  have hall : ∑' j, a j = f w := by
    simpa only [a, sub_zero] using
      (Complex.taylorSeries_eq_on_ball' hwball hf.differentiableOn)
  have hprefix : ∑ j ∈ Finset.range n, a j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have he : iteratedDeriv j f 0 = 0 := hjet j (Finset.mem_range.mp hj)
    simp only [a, he, mul_zero, zero_mul]
  have htail : ∑' j : ℕ, a (j + n) = 1 := by
    have he := hsum.of_norm.sum_add_tsum_nat_add n
    rw [hprefix, zero_add, hall] at he
    simpa only [f, hwzero, zero_mul, sub_zero] using he
  have ht (j : ℕ) : ‖a (j + n)‖ ≤ (D * q ^ n) * q ^ j :=
    (ha _).trans_eq (by rw [pow_add]; ring)
  have hgeom := hg.mul_left (D * q ^ n)
  have hsn := Summable.of_nonneg_of_le (fun j : ℕ => norm_nonneg (a (j + n))) ht
    hgeom.summable
  have hin : (1 : ℝ) ≤ (D * q ^ n) * (1 - q)⁻¹ := calc
    (1 : ℝ) = ‖∑' j : ℕ, a (j + n)‖ := by rw [htail, norm_one]
    _ ≤ ∑' j : ℕ, ‖a (j + n)‖ := norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' j : ℕ, (D * q ^ n) * q ^ j := hsn.tsum_le_tsum ht hgeom.summable
    _ = _ := hgeom.tsum_eq
  rw [← div_eq_mul_inv] at hin
  change 1 - q ≤ D * q ^ n
  simpa only [one_mul] using (le_div_iff₀ (sub_pos.mpr hq1)).mp hin
```

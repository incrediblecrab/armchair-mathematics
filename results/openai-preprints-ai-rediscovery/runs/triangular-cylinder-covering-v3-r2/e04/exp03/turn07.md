```lean
open MeasureTheory Set
open scoped ENNReal

theorem trace_disk_cap_bound (μ : Measure VoxelPlane) (a d q M : ℝ)
    (hd : 0 < d) (hd' : d ≤ 2*a) (hq : 0 ≤ q) (hqd : 2*a*d ≤ q^2)
    (hM : 0 ≤ M)
    (hdisk : ∀ᵐ z ∂μ, (z 0)^2 + (z 1)^2 ≤ a^2)
    (hx : μ.map (fun z : VoxelPlane => z 0) = volume.restrict (Icc (-a) a))
    (hdom : μ ≤ ENNReal.ofReal M • volume) :
    1 ≤ 2*M*q := by
  let L : VoxelPlane := ![a-d, -q]
  let U : VoxelPlane := ![a, q]
  let S := (fun z : VoxelPlane => z 0) ⁻¹' Icc (a-d) a
  have ha : 0 ≤ a := by linarith
  have hsub : Icc (a-d) a ⊆ Icc (-a) a := by
    intro x h
    exact ⟨by linarith [h.1], h.2⟩
  have hS : μ S = ENNReal.ofReal d := by
    calc
      μ S = (μ.map (fun z : VoxelPlane => z 0)) (Icc (a-d) a) :=
        (Measure.map_apply (by fun_prop : Measurable (fun z : VoxelPlane => z 0))
          measurableSet_Icc).symm
      _ = _ := by
        rw [hx, Measure.restrict_apply measurableSet_Icc, inter_eq_left.mpr hsub,
          Real.volume_Icc, show a - (a-d) = d by ring]
  have hle : μ S ≤ μ (Icc L U) := by
    apply measure_mono_ae
    filter_upwards [hdisk] with z hz
    intro hzS
    change a-d ≤ z 0 ∧ z 0 ≤ a at hzS
    have hy : (z 1)^2 ≤ q^2 := by
      nlinarith only [hz, hqd, sq_nonneg (z 0-a), mul_le_mul_of_nonneg_left hzS.1 ha]
    have hy' : -q ≤ z 1 ∧ z 1 ≤ q :=
      abs_le.mp (by simpa only [abs_of_nonneg hq] using sq_le_sq.mp hy)
    constructor
    · intro i
      fin_cases i
      · exact hzS.1
      · exact hy'.1
    · intro i
      fin_cases i
      · exact hzS.2
      · exact hy'.2
  have hvol : volume (Icc L U) = ENNReal.ofReal d * ENNReal.ofReal (2*q) := by
    simp [Real.volume_Icc_pi, Fin.prod_univ_two, L, U,
      show a - (a-d) = d by ring, show q - -q = 2*q by ring, two_mul]
  have H : ENNReal.ofReal d ≤ ENNReal.ofReal M * (ENNReal.ofReal d * ENNReal.ofReal (2*q)) := by
    calc
      ENNReal.ofReal d = μ S := hS.symm
      _ ≤ μ (Icc L U) := hle
      _ ≤ (ENNReal.ofReal M • (volume : Measure VoxelPlane)) (Icc L U) := hdom _
      _ = _ := by rw [Measure.smul_apply, smul_eq_mul, hvol]
  rw [← ENNReal.ofReal_mul hd.le, ← ENNReal.ofReal_mul hM] at H
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top H
  rw [ENNReal.toReal_ofReal hd.le, ENNReal.toReal_ofReal (by positivity)] at hr
  by_contra! h
  nlinarith only [hr, mul_lt_mul_of_pos_right h hd]

theorem trace_no_bounded_disk_density (μ : Measure VoxelPlane) (a : ℝ) (ha : 0 < a)
    (hdisk : ∀ᵐ z ∂μ, (z 0)^2 + (z 1)^2 ≤ a^2)
    (hx : μ.map (fun z : VoxelPlane => z 0) = volume.restrict (Icc (-a) a))
    (M : ℝ) (hM : 0 ≤ M) :
    ¬ μ ≤ ENNReal.ofReal M • volume := by
  intro hdom
  let q : ℝ := 1/(4*(M+1))
  let d : ℝ := min a (q^2/(2*a))
  have hq : 0 < q := by dsimp [q]; positivity
  have hd : 0 < d := lt_min ha (by positivity)
  have hd' : d ≤ 2*a := (min_le_left _ _).trans (by linarith)
  have hqd : 2*a*d ≤ q^2 := by
    have h : d ≤ q^2/(2*a) := min_le_right _ _
    simpa only [mul_comm d] using (le_div_iff₀ (by positivity : 0 < 2*a)).mp h
  have H := trace_disk_cap_bound μ a d q M hd hd' hq.le hqd hM hdisk hx hdom
  have he : q*(4*(M+1)) = 1 := div_mul_cancel₀ _ (by positivity : 4*(M+1) ≠ 0)
  nlinarith only [he, H, hq]
```

```lean
open scoped ENNReal

namespace RoundLift

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Four := Plane × Plane

noncomputable def disk (t : ℝ) : Set Plane := {y | ‖y‖ ^ 2 ≤ t}
noncomputable def energy (z : Four) : ℝ := ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2
noncomputable def shell (r : ℝ) : Set Four := {z | r < energy z ∧ energy z ≤ 1}
noncomputable def diskArea : ℝ := (volume (disk 1)).toReal

private theorem disk_one : disk 1 = Metric.closedBall 0 1 := by
  ext y
  change ‖y‖ ^ 2 ≤ 1 ↔ dist y 0 ≤ 1
  rw [dist_zero_right]
  constructor
  · intro h
    nlinarith [sq_nonneg (‖y‖ - 1)]
  · intro h
    simpa using pow_le_pow_left₀ (norm_nonneg y) h 2

private theorem disk_fin : volume (disk 1) ≠ ⊤ := by
  rw [disk_one]
  exact (isCompact_closedBall (0 : Plane) 1).measure_lt_top.ne

private theorem diskArea_pos : 0 < diskArea := by
  apply ENNReal.toReal_pos _ disk_fin
  rw [disk_one]
  have h : 0 < volume (Metric.ball (0 : Plane) 1) := by
    first
    | exact Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)
    | exact?
  exact (h.trans_le (measure_mono Metric.ball_subset_closedBall)).ne'

private theorem disk_meas (t : ℝ) : MeasurableSet (disk t) :=
  measurableSet_le (by fun_prop : Measurable (fun y : Plane => ‖y‖ ^ 2)) measurable_const

private theorem disk_volume (t : ℝ) :
    volume (disk t) = ENNReal.ofReal (t * diskArea) := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have he : disk t = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y hy =>
        ht.not_ge ((sq_nonneg ‖y‖).trans hy)
    rw [he, measure_empty, ENNReal.ofReal_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg ht.le diskArea_pos.le)]
  · have he : disk 0 = {0} := by
      ext y
      change ‖y‖ ^ 2 ≤ 0 ↔ y = 0
      constructor
      · intro h
        by_contra hn
        exact (sq_pos_of_pos (norm_pos_iff.mpr hn)).not_ge h
      · rintro rfl
        simp
    simp [he]
  · have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    let L : Plane →ₗ[ℝ] Plane := Real.sqrt t • LinearMap.id
    have hdet : LinearMap.det L = t := by
      simp [L, Plane, LinearMap.det_smul, Real.sq_sqrt ht.le]
    have himg : L '' disk 1 = disk t := by
      ext y
      constructor
      · rintro ⟨w, hw, rfl⟩
        change ‖Real.sqrt t • w‖ ^ 2 ≤ t
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_pow, Real.sq_sqrt ht.le]
        change ‖w‖ ^ 2 ≤ 1 at hw
        simpa using mul_le_mul_of_nonneg_left hw ht.le
      · intro hy
        refine ⟨(Real.sqrt t)⁻¹ • y, ?_, ?_⟩
        · change ‖(Real.sqrt t)⁻¹ • y‖ ^ 2 ≤ 1
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), mul_pow,
            inv_pow, Real.sq_sqrt ht.le]
          change ‖y‖ ^ 2 ≤ t at hy
          simpa [ht.ne'] using mul_le_mul_of_nonneg_left hy (inv_pos.mpr ht).le
        · change Real.sqrt t • ((Real.sqrt t)⁻¹ • y) = y
          simp [smul_smul, hs.ne']
    rw [← himg, Measure.addHaar_image_linearMap volume L, hdet, abs_of_pos ht,
      ENNReal.ofReal_mul ht.le, diskArea, ENNReal.ofReal_toReal disk_fin]

private theorem shell_fiber {r : ℝ} (hr : r ≤ 1) (x : Plane) :
    volume (Prod.mk x ⁻¹' shell r) =
      ENNReal.ofReal (min (1-r) (1-‖x‖^2) * diskArea) := by
  have he : Prod.mk x ⁻¹' shell r = disk (1-‖x‖^2) \ disk (r-‖x‖^2) := by
    ext y
    change (r < ‖x‖^2 + ‖y‖^2 ∧ ‖x‖^2 + ‖y‖^2 ≤ 1) ↔
      (‖y‖^2 ≤ 1-‖x‖^2 ∧ ¬ ‖y‖^2 ≤ r-‖x‖^2)
    rw [not_le]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  have hsub : disk (r-‖x‖^2) ⊆ disk (1-‖x‖^2) :=
    fun _ hy => le_trans hy (sub_le_sub_right hr _)
  have hfin : volume (disk (r-‖x‖^2)) ≠ ⊤ := by
    rw [disk_volume]
    exact ENNReal.ofReal_ne_top
  rw [he, measure_diff hsub (disk_meas _) hfin, disk_volume, disk_volume]
  by_cases hx : ‖x‖^2 ≤ r
  · rw [min_eq_left (by linarith : 1-r ≤ 1-‖x‖^2),
      ← ENNReal.ofReal_sub (mul_nonneg (sub_nonneg.mpr hx) diskArea_pos.le)]
    congr 1
    ring
  · rw [min_eq_right (by linarith : 1-‖x‖^2 ≤ 1-r),
      ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
        (by linarith : r-‖x‖^2 ≤ 0) diskArea_pos.le), tsub_zero]

theorem projected_shell_mass {r : ℝ} (hr : r ≤ 1) (S : Set Plane)
    (hS : MeasurableSet S) :
    volume (Prod.fst ⁻¹' S ∩ shell r) =
      ∫⁻ x in S, ENNReal.ofReal (min (1-r) (1-‖x‖^2) * diskArea) := by
  have hm : Measurable energy := by unfold energy; fun_prop
  have hs : MeasurableSet (shell r) :=
    (measurableSet_lt measurable_const hm).inter (measurableSet_le hm measurable_const)
  change (volume.prod volume) (Prod.fst ⁻¹' S ∩ shell r) = _
  rw [Measure.prod_apply ((measurable_fst hS).inter hs), ← lintegral_indicator hS]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ S
  · have h : Prod.mk x ⁻¹' (Prod.fst ⁻¹' S ∩ shell r) = Prod.mk x ⁻¹' shell r := by
      ext y
      change (x ∈ S ∧ (x,y) ∈ shell r) ↔ _
      simp [hx]
    rw [h, shell_fiber hr, Set.indicator_of_mem hx]
  · have h : Prod.mk x ⁻¹' (Prod.fst ⁻¹' S ∩ shell r) = ∅ := by
      ext y
      change (x ∈ S ∧ (x,y) ∈ shell r) ↔ False
      simp [hx]
    rw [h, measure_empty, Set.indicator_of_notMem hx]

private theorem shell_bounds {r : ℝ} (hr : r ≤ 1) (S : Set Plane)
    (hS : MeasurableSet S) :
    volume (disk r) * ENNReal.ofReal ((1-r)*diskArea) ≤ volume (shell r) ∧
    volume (Prod.fst ⁻¹' S ∩ shell r) ≤ volume S * ENNReal.ofReal ((1-r)*diskArea) := by
  constructor
  · have h : volume (Prod.fst ⁻¹' disk r ∩ shell r) =
        volume (disk r) * ENNReal.ofReal ((1-r)*diskArea) := by
      rw [projected_shell_mass hr _ (disk_meas r)]
      calc
        _ = ∫⁻ _ : Plane in disk r, ENNReal.ofReal ((1-r)*diskArea) := by
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_mem (μ := (volume : Measure Plane)) (disk_meas r)] with x hx
          change ‖x‖^2 ≤ r at hx
          rw [min_eq_left (by linarith : 1-r ≤ 1-‖x‖^2)]
        _ = _ := by simp [mul_comm]
    rw [← h]
    exact measure_mono Set.inter_subset_right
  · rw [projected_shell_mass hr S hS]
    calc
      _ ≤ ∫⁻ _ : Plane in S, ENNReal.ofReal ((1-r)*diskArea) := by
        apply lintegral_mono
        intro x
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (min_le_left _ _) diskArea_pos.le)
      _ = _ := by simp [mul_comm]

private theorem invariant_volume (e : Four ≃ₗ[ℝ] Four)
    (he : ∀ z, energy (e z) = energy z) (U : Set Four) :
    volume (e '' U) = volume U := by
  let X := {z : Four | energy z ≤ 1}
  have hlo : disk (1/2) ×ˢ disk (1/2) ⊆ X := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change ‖x‖^2 ≤ 1/2 at hx
    change ‖y‖^2 ≤ 1/2 at hy
    change ‖x‖^2 + ‖y‖^2 ≤ 1
    linarith
  have hhi : X ⊆ disk 1 ×ˢ disk 1 := by
    rintro ⟨x,y⟩ hx
    change ‖x‖^2 + ‖y‖^2 ≤ 1 at hx
    change ‖x‖^2 ≤ 1 ∧ ‖y‖^2 ≤ 1
    constructor <;> nlinarith only [hx, sq_nonneg ‖x‖, sq_nonneg ‖y‖]
  have prodvol (A B : Set Plane) : volume (A ×ˢ B) = volume A * volume B := by
    change (volume.prod volume) (A ×ˢ B) = _
    rw [Measure.prod_prod]
  have hh : 0 < volume (disk (1/2)) := by
    rw [disk_volume, ENNReal.ofReal_pos]
    exact mul_pos (by norm_num) diskArea_pos
  have hl := measure_mono (μ := volume) hlo
  have hu := measure_mono (μ := volume) hhi
  rw [prodvol] at hl hu
  have hpos : 0 < (volume X).toReal := ENNReal.toReal_pos
    ((mul_pos hh hh).trans_le hl).ne' (hu.trans_lt
      (ENNReal.mul_lt_top disk_fin.lt_top disk_fin.lt_top)).ne
  have him : e '' X = X := by
    apply Set.Subset.antisymm
    · rintro w ⟨z,hz,rfl⟩
      change energy (e z) ≤ 1
      rwa [he]
    · intro w hw
      refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      change energy (e.symm w) ≤ 1
      rw [← he (e.symm w), e.apply_symm_apply]
      exact hw
  let J := ENNReal.ofReal |LinearMap.det e.toLinearMap|
  have scale (V : Set Four) : volume (e '' V) = J * volume V :=
    Measure.addHaar_image_linearMap volume e.toLinearMap V
  have h := scale X
  rw [him] at h
  have hh' := congrArg ENNReal.toReal h
  change (volume X).toReal = (J * volume X).toReal at hh'
  rw [ENNReal.toReal_mul] at hh'
  have hone : J.toReal = 1 := by
    apply mul_right_cancel₀ hpos.ne'
    simpa only [one_mul] using hh'.symm
  have hj : J = 1 := by
    calc
      J = ENNReal.ofReal J.toReal := (ENNReal.ofReal_toReal ENNReal.ofReal_ne_top).symm
      _ = 1 := by rw [hone]; simp
  rw [scale, hj, one_mul]

/-- Every finite cover of the Euclidean four-ball by inverse images of arbitrary
measurable planar sets under orthogonal coordinate projections costs a whole disk. -/
theorem four_ball_projection_cover {m : ℕ} (T : Fin m → Four ≃ₗ[ℝ] Four)
    (hT : ∀ i z, energy (T i z) = energy z)
    (S : Fin m → Set Plane) (hS : ∀ i, MeasurableSet (S i))
    (hc : ∀ z : Four, energy z ≤ 1 → ∃ i, (T i z).1 ∈ S i) :
    volume (disk 1) ≤ ∑ i, volume (S i) := by
  classical
  by_contra! hbad
  have hfin : (∑ i, volume (S i)) ≠ ⊤ := (hbad.trans disk_fin.lt_top).ne
  let w := (∑ i, volume (S i)).toReal
  have hw : w < diskArea := (ENNReal.toReal_lt_toReal hfin disk_fin).mpr hbad
  have hw0 : 0 ≤ w := ENNReal.toReal_nonneg
  let r := (1+w/diskArea)/2
  have hr0 : 0 < r := by
    dsimp only [r]
    linarith only [div_nonneg hw0 diskArea_pos.le]
  have hr1 : r < 1 := by
    dsimp only [r]
    linarith only [(div_lt_one diskArea_pos).mpr hw]
  let k := ENNReal.ofReal ((1-r)*diskArea)
  have hk : 0 < k.toReal := by
    dsimp only [k]
    rw [ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hr1.le) diskArea_pos.le)]
    exact mul_pos (sub_pos.mpr hr1) diskArea_pos
  let V := fun i : Fin m => Prod.fst ⁻¹' S i ∩ shell r
  have hcover : shell r ⊆ ⋃ i, T i ⁻¹' V i := by
    intro z hz
    obtain ⟨i,hi⟩ := hc z hz.2
    refine Set.mem_iUnion.mpr ⟨i, hi, ?_⟩
    change r < energy (T i z) ∧ energy (T i z) ≤ 1
    rw [hT]
    exact hz
  have he (i : Fin m) : volume (T i ⁻¹' V i) = volume (V i) := by
    calc
      _ = volume (T i '' (T i ⁻¹' V i)) :=
        (invariant_volume (T i) (hT i) _).symm
      _ = _ := by rw [(T i).surjective.image_preimage]
  have H : volume (disk r) * k ≤ (∑ i, volume (S i)) * k := by
    calc
      _ ≤ volume (shell r) := (shell_bounds hr1.le ∅ MeasurableSet.empty).1
      _ ≤ volume (⋃ i, T i ⁻¹' V i) := measure_mono hcover
      _ ≤ ∑ i, volume (T i ⁻¹' V i) := by
        simpa only [tsum_fintype] using
          (measure_iUnion_le (μ := volume) (fun i => T i ⁻¹' V i))
      _ = ∑ i, volume (V i) := Finset.sum_congr rfl fun i _ => he i
      _ ≤ ∑ i, volume (S i) * k :=
        Finset.sum_le_sum fun i _ => (shell_bounds hr1.le (S i) (hS i)).2
      _ = _ := (Finset.sum_mul ..).symm
  have H' := ENNReal.toReal_mono (ENNReal.mul_lt_top hfin.lt_top
    (show k < ⊤ from ENNReal.ofReal_lt_top)).ne H
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul] at H'
  have hlim := le_of_mul_le_mul_right H' hk
  rw [disk_volume, ENNReal.toReal_ofReal (mul_nonneg hr0.le diskArea_pos.le)] at hlim
  change r*diskArea ≤ w at hlim
  dsimp only [r] at hlim
  linarith only [hlim, div_mul_cancel₀ w diskArea_pos.ne', hw]

end RoundLift
```

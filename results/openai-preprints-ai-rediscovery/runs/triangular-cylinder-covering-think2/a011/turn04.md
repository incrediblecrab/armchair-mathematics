```lean
open scoped ENNReal Pointwise

noncomputable def tetraOverlapBody (e : Space ≃ₗ[ℝ] (Fin 3 → ℝ)) : Set Space :=
  {x | (∀ i, 0 ≤ e x i) ∧ 0 ≤ 1 - ∑ i, e x i}

noncomputable def tetraOverlapRate (e : Space ≃ₗ[ℝ] (Fin 3 → ℝ)) (v : Space) : ℝ :=
  (∑ i, max (e v i) 0) + max (-(∑ i, e v i)) 0

private theorem tetraOverlap_hinge (a r y : ℝ) (hr : 0 < r) :
    (0 ≤ max a 0 + r*y ∧ 0 ≤ max a 0 + r*y - a) ↔ 0 ≤ y := by
  constructor
  · intro h
    have hmul : 0 ≤ r*y := by
      rcases le_total a 0 with ha | ha
      · simpa only [max_eq_right ha, zero_add] using h.1
      · have H := h.2
        rw [max_eq_left ha] at H
        linarith only [H]
    by_contra! hn
    exact (not_lt_of_ge hmul) (mul_neg_of_pos_of_neg hr hn)
  · intro hy
    have h₁ := le_max_left a 0
    have h₂ := le_max_right a 0
    have h₃ := mul_nonneg hr.le hy
    constructor <;> linarith only [h₁, h₂, h₃]

private theorem tetraOverlap_scale_volume (s : Set Space) {r : ℝ} (hr : 0 < r) :
    volume (r • s) = ENNReal.ofReal (r^3) * volume s := by
  have hd : Module.finrank ℝ Space = 3 := by simp [Space]
  simpa [hd, abs_pow, abs_of_pos hr, Real.norm_eq_abs, ENNReal.ofReal_pow hr.le] using
    (Measure.addHaar_smul (volume : Measure Space) r s)

private theorem tetraOverlap_volume (e : Space ≃ₗ[ℝ] (Fin 3 → ℝ)) (v : Space)
    (hv : tetraOverlapRate e v < 1) :
    volume (tetraOverlapBody e ∩ (fun z : Space => z-v) ⁻¹' tetraOverlapBody e) =
      ENNReal.ofReal ((1-tetraOverlapRate e v)^3) * volume (tetraOverlapBody e) := by
  let p : Fin 3 → ℝ := fun i => max (e v i) 0
  let q := e.symm p
  let r := 1 - tetraOverlapRate e v
  let T := tetraOverlapBody e
  let C := T ∩ (fun z : Space => z-v) ⁻¹' T
  have hr : 0 < r := sub_pos.mpr hv
  have hrdef : r = 1 - ((∑ i, p i) + max (-(∑ i, e v i)) 0) := rfl
  have hpoint (x : Space) : q + r • x ∈ C ↔ x ∈ T := by
    have h₁ (i : Fin 3) : e (q + r • x) i = p i + r * e x i := by
      simp [q, smul_eq_mul]
    have h₂ (i : Fin 3) : e (q + r • x - v) i = p i + r * e x i - e v i := by
      rw [map_sub]
      change e (q + r • x) i - e v i = _
      rw [h₁]
    have hs₁ : 1 - ∑ i, e (q + r • x) i =
        max (-(∑ i, e v i)) 0 + r * (1 - ∑ i, e x i) := by
      simp_rw [h₁]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith only [hrdef]
    have hs₂ : 1 - ∑ i, e (q + r • x - v) i =
        max (-(∑ i, e v i)) 0 + r * (1 - ∑ i, e x i) - (-(∑ i, e v i)) := by
      simp_rw [h₂]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith only [hrdef]
    change (((∀ i, 0 ≤ e (q + r • x) i) ∧ 0 ≤ 1 - ∑ i, e (q + r • x) i) ∧
      (∀ i, 0 ≤ e (q + r • x - v) i) ∧ 0 ≤ 1 - ∑ i, e (q + r • x - v) i) ↔
      (∀ i, 0 ≤ e x i) ∧ 0 ≤ 1 - ∑ i, e x i
    rw [hs₁, hs₂]
    simp only [h₁, h₂]
    constructor
    · rintro ⟨⟨h, s⟩, k, t⟩
      exact ⟨fun i => (tetraOverlap_hinge (e v i) r (e x i) hr).1 ⟨h i, k i⟩,
        (tetraOverlap_hinge _ r _ hr).1 ⟨s,t⟩⟩
    · rintro ⟨h,s⟩
      have H (i : Fin 3) := (tetraOverlap_hinge (e v i) r (e x i) hr).2 (h i)
      have S := (tetraOverlap_hinge (-(∑ i, e v i)) r _ hr).2 s
      exact ⟨⟨fun i => (H i).1, S.1⟩, fun i => (H i).2, S.2⟩
  have hset : (fun z : Space => q+z) ⁻¹' C = r • T := by
    ext z
    constructor
    · intro hz
      have he : r • (r⁻¹ • z) = z := by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      refine ⟨r⁻¹ • z, (hpoint _).1 ?_, he⟩
      rw [he]
      exact hz
    · rintro ⟨x,hx,rfl⟩
      exact (hpoint x).2 hx
  have hF (i : Fin 3) : Continuous (fun x : Space => e x i) :=
    (continuous_apply i).comp e.toLinearMap.continuous_of_finiteDimensional
  have hsum : Measurable (fun x : Space => ∑ i : Fin 3, e x i) :=
    Finset.measurable_sum Finset.univ fun i _ => (hF i).measurable
  have hsub : Measurable (fun x : Space => (1 : ℝ) - ∑ i : Fin 3, e x i) :=
    (show Measurable (fun _ : Space => (1 : ℝ)) from measurable_const).sub hsum
  have hT : MeasurableSet T := by
    change MeasurableSet ({x : Space | ∀ i, 0 ≤ e x i} ∩ {x | 0 ≤ 1 - ∑ i, e x i})
    apply MeasurableSet.inter
    · rw [show {x : Space | ∀ i, 0 ≤ e x i} = ⋂ i, {x : Space | 0 ≤ e x i} by
            ext; simp]
      exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (hF i).measurable
    · exact measurableSet_le (show Measurable (fun _ : Space => (0 : ℝ)) from measurable_const) hsub
  have hC : MeasurableSet C := hT.inter (hT.preimage (measurable_id.sub measurable_const))
  have hp : MeasurePreserving (fun z : Space => q + z) volume volume :=
    measurePreserving_add_left volume q
  calc
    volume C = volume ((fun z : Space => q+z) ⁻¹' C) := by
      rw [← Measure.map_apply hp.measurable hC, hp.map_eq]
    _ = volume (r • T) := by rw [hset]
    _ = _ := tetraOverlap_scale_volume T hr

private theorem tetraOverlap_rate_smul (e : Space ≃ₗ[ℝ] (Fin 3 → ℝ))
    (u : Space) (t : ℝ) (ht : 0 ≤ t) :
    tetraOverlapRate e (t • u) = t * tetraOverlapRate e u := by
  have hm (x : ℝ) : max (t*x) 0 = t * max x 0 := by
    rcases le_total x 0 with hx | hx
    · rw [max_eq_right hx, max_eq_right (mul_nonpos_of_nonneg_of_nonpos ht hx), mul_zero]
    · rw [max_eq_left hx, max_eq_left (mul_nonneg ht hx)]
  unfold tetraOverlapRate
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, hm, ← Finset.mul_sum, ← mul_neg, mul_add]

theorem tetraOverlap_direction_certificate
    (e : Space ≃ₗ[ℝ] (Fin 3 → ℝ)) (u : Space) (hu : ‖u‖ = 1) (D : ℝ)
    (hD : ∀ x ∈ tetraOverlapBody e, ∀ y ∈ tetraOverlapBody e, ‖x-y‖ ≤ D) :
    1 ≤ D * tetraOverlapRate e u ∧
    ∀ t : ℝ, 0 ≤ t → t * tetraOverlapRate e u < 1 →
      volume (tetraOverlapBody e ∩ (fun z : Space => z - t • u) ⁻¹' tetraOverlapBody e) =
        ENNReal.ofReal ((1-t*tetraOverlapRate e u)^3) * volume (tetraOverlapBody e) := by
  constructor
  · let p : Fin 3 → ℝ := fun i => max (e u i) 0
    let n : Fin 3 → ℝ := fun i => p i - e u i
    let M := tetraOverlapRate e u
    have hp (i) : 0 ≤ p i := le_max_right _ _
    have hn (i) : 0 ≤ n i := sub_nonneg.mpr (le_max_left _ _)
    have hps : ∑ i, p i ≤ M := le_add_of_nonneg_right (le_max_right _ _)
    have hns : ∑ i, n i ≤ M := by
      dsimp only [n]
      rw [Finset.sum_sub_distrib]
      change _ ≤ (∑ i, p i) + max (-(∑ i, e u i)) 0
      linarith only [le_max_left (-(∑ i, e u i)) 0]
    have hM : 0 < M := by
      by_contra! hz
      have he : e u = 0 := by
        funext i
        have h₁ : p i ≤ 0 := (Finset.single_le_sum (f := p) (fun j _ => hp j)
          (Finset.mem_univ i)).trans (hps.trans hz)
        have h₂ : n i ≤ 0 := (Finset.single_le_sum (f := n) (fun j _ => hn j)
          (Finset.mem_univ i)).trans (hns.trans hz)
        change e u i = 0
        have h₃ := hn i
        change p i - e u i ≤ 0 at h₂
        change 0 ≤ p i - e u i at h₃
        linarith only [h₁,h₂,h₃,hp i]
      have hzero : u = 0 := e.injective (he.trans e.map_zero.symm)
      simp [hzero] at hu
    have hmem (a : Fin 3 → ℝ) (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i ≤ M) :
        M⁻¹ • e.symm a ∈ tetraOverlapBody e := by
      change (∀ i, 0 ≤ e (M⁻¹ • e.symm a) i) ∧ 0 ≤ 1 - ∑ i, e (M⁻¹ • e.symm a) i
      simp only [map_smul, LinearEquiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul]
      constructor
      · exact fun i => mul_nonneg (inv_pos.mpr hM).le (ha i)
      · rw [← Finset.mul_sum]
        exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hs (inv_pos.mpr hM).le).trans_eq
          (inv_mul_cancel₀ hM.ne'))
    have heq : e.symm p - e.symm n = u := by
      apply e.injective
      rw [map_sub, e.apply_symm_apply, e.apply_symm_apply]
      funext i
      change p i - (p i - e u i) = e u i
      ring
    have h := hD _ (hmem p hp hps) _ (hmem n hn hns)
    rw [← smul_sub, heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM),
      hu, mul_one] at h
    exact (inv_mul_cancel₀ hM.ne').symm.trans_le (mul_le_mul_of_nonneg_right h hM.le)
  · intro t ht h
    have he := tetraOverlap_rate_smul e u t ht
    simpa only [he] using tetraOverlap_volume e (t • u) (by rwa [he])

/-- A diametral chord realizes the least translation rate on the unit sphere. -/
theorem tetraOverlap_least_direction_rate
    (e : Space ≃ₗ[ℝ] (Fin 3 → ℝ)) {D : ℝ} (hpos : 0 < D)
    (hD : ∀ x ∈ tetraOverlapBody e, ∀ y ∈ tetraOverlapBody e, ‖x-y‖ ≤ D)
    {x y : Space} (hx : x ∈ tetraOverlapBody e) (hy : y ∈ tetraOverlapBody e)
    (hxy : ‖x-y‖ = D) :
    IsLeast {a : ℝ | ∃ u : Space, ‖u‖ = 1 ∧ a = tetraOverlapRate e u} (1/D) := by
  have hlo (u : Space) (hu : ‖u‖ = 1) : 1/D ≤ tetraOverlapRate e u := by
    apply (div_le_iff₀ hpos).2
    rw [mul_comm (tetraOverlapRate e u) D]
    exact (tetraOverlap_direction_certificate e u hu D hD).1
  change (∀ i, 0 ≤ e x i) ∧ 0 ≤ 1 - ∑ i, e x i at hx
  change (∀ i, 0 ≤ e y i) ∧ 0 ≤ 1 - ∑ i, e y i at hy
  have hp : (∑ i, max (e x i - e y i) 0) ≤ ∑ i, e x i :=
    Finset.sum_le_sum fun i _ => max_le (sub_le_self _ (hy.1 i)) (hx.1 i)
  have hn : max (-((∑ i, e x i) - ∑ i, e y i)) 0 ≤ 1 - ∑ i, e x i :=
    max_le (by linarith only [hy.2]) hx.2
  have hv : tetraOverlapRate e (x-y) ≤ 1 := by
    unfold tetraOverlapRate
    simp only [map_sub, Pi.sub_apply, Finset.sum_sub_distrib]
    linarith only [hp, hn]
  let u := D⁻¹ • (x-y)
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), hxy,
      inv_mul_cancel₀ hpos.ne']
  have hup : tetraOverlapRate e u ≤ 1/D := by
    change tetraOverlapRate e (D⁻¹ • (x-y)) ≤ 1/D
    rw [tetraOverlap_rate_smul e _ _ (inv_pos.mpr hpos).le, one_div]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hv (inv_pos.mpr hpos).le
  constructor
  · exact ⟨u, hu, le_antisymm (hlo u hu) hup⟩
  · rintro a ⟨v, hunit, rfl⟩
    exact hlo v hunit
```

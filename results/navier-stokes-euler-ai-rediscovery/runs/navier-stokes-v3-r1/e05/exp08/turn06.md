```lean
namespace WindowMoments

open scoped RealInnerProductSpace Topology
open InnerProductSpace MeasureTheory Filter Set

abbrev X := EuclideanSpace ℝ (Fin 3)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {q w : Ω → X}

theorem cross_integrable (hq : AEStronglyMeasurable q μ)
    (hw : AEStronglyMeasurable w μ) (hi : Integrable (fun z => ‖q z‖ * ‖w z‖) μ)
    (n : X) : Integrable (fun z => ⟪q z, n⟫_ℝ • w z) μ := by
  apply (hi.mul_const ‖n‖).mono'
  · fun_prop
  · filter_upwards with z
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ (‖q z‖ * ‖n‖) * ‖w z‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
      _ = _ := by ring

noncomputable def crossMap (hq : AEStronglyMeasurable q μ)
    (hw : AEStronglyMeasurable w μ) (hi : Integrable (fun z => ‖q z‖ * ‖w z‖) μ) :
    X →ₗ[ℝ] X where
  toFun n := ∫ z, ⟪q z, n⟫_ℝ • w z ∂μ
  map_add' n m := by
    simp only [inner_add_right, add_smul]
    exact integral_add (cross_integrable hq hw hi n) (cross_integrable hq hw hi m)
  map_smul' c n := by
    simp only [real_inner_smul_right, mul_smul, RingHom.id_apply]
    exact integral_smul c _

theorem stress_pair (hw : AEStronglyMeasurable w μ)
    (hi : Integrable (fun z => ‖w z‖ * ‖w z‖) μ) (n m : X) :
    ⟪m, (crossMap hw hw hi) n⟫_ℝ = ∫ z, ⟪w z,n⟫_ℝ * ⟪w z,m⟫_ℝ ∂μ := by
  calc
    _ = ∫ z, ⟪m, ⟪w z,n⟫_ℝ • w z⟫_ℝ ∂μ :=
      ((innerSL ℝ m).integral_comp_comm (cross_integrable hw hw hi n)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with z
      rw [real_inner_smul_right]
      exact congrArg (fun t : ℝ => ⟪w z,n⟫_ℝ * t) (real_inner_comm _ _)

theorem stress_symmetric (hw : AEStronglyMeasurable w μ)
    (hi : Integrable (fun z => ‖w z‖ * ‖w z‖) μ) :
    (crossMap hw hw hi).IsSymmetric := by
  intro n m
  calc
    ⟪(crossMap hw hw hi) n,m⟫_ℝ = ⟪m,(crossMap hw hw hi) n⟫_ℝ := real_inner_comm _ _
    _ = _ := stress_pair hw hi n m
    _ = ∫ z, ⟪w z,m⟫_ℝ * ⟪w z,n⟫_ℝ ∂μ := by
      apply integral_congr_ae
      filter_upwards with z
      exact mul_comm _ _
    _ = _ := (stress_pair hw hi m n).symm

theorem weighted_cross_limit (hq : AEStronglyMeasurable q μ)
    (hw : AEStronglyMeasurable w μ) (hi : Integrable (fun z => ‖q z‖ * ‖w z‖) μ)
    (n : X) (k : ℝ → Ω → ℝ)
    (hm : ∀ r, AEStronglyMeasurable (k r) μ)
    (hb : ∀ r, ∀ᵐ z ∂μ, |k r z| ≤ 1)
    (hl : ∀ᵐ z ∂μ, Tendsto (fun r => k r z) (𝓝 0) (𝓝 1)) :
    Tendsto (fun r => ∫ z, k r z • (⟪q z, n⟫_ℝ • w z) ∂μ)
      (𝓝 0) (𝓝 (crossMap hq hw hi n)) := by
  let g : Ω → X := fun z => ⟪q z, n⟫_ℝ • w z
  have hg : Integrable g μ := cross_integrable hq hw hi n
  change Tendsto (fun r => ∫ z, k r z • g z ∂μ) (𝓝 0) (𝓝 (∫ z, g z ∂μ))
  apply tendsto_integral_filter_of_dominated_convergence (fun z => ‖g z‖)
  · exact Eventually.of_forall fun r => (hm r).smul hg.aestronglyMeasurable
  · apply Eventually.of_forall
    intro r
    filter_upwards [hb r] with z hz
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) hz
  · exact hg.norm
  · filter_upwards [hl] with z hz
    simpa only [one_smul] using hz.smul
      (show Tendsto (fun _ : ℝ => g z) (𝓝 0) (𝓝 (g z)) from tendsto_const_nhds)

noncomputable def sineRay (v : X → X) (n : X) (r : ℝ) : X :=
  ∫ x, Real.sin (r * ⟪x,n⟫_ℝ) • v x

noncomputable def moment {v : X → X} (hv : AEStronglyMeasurable v volume)
    (hi : Integrable (fun x => ‖x‖ * ‖v x‖)) : X →ₗ[ℝ] X :=
  crossMap (q := id) continuous_id.aestronglyMeasurable hv hi

theorem sineRay_limit {v : X → X} (hv : AEStronglyMeasurable v volume)
    (hi : Integrable (fun x => ‖x‖ * ‖v x‖)) (n : X) :
    Tendsto (fun r : ℝ => r⁻¹ • sineRay v n r) (𝓝[>] 0) (𝓝 (moment hv hi n)) := by
  let k := fun (r : ℝ) (x : X) => Real.sinc (r * ⟪x,n⟫_ℝ)
  have hm (r : ℝ) : AEStronglyMeasurable (k r) volume :=
    (Real.continuous_sinc.comp (by fun_prop : Continuous (fun x : X => r * ⟪x,n⟫_ℝ))).aestronglyMeasurable
  have hb (r : ℝ) : ∀ᵐ x ∂volume, |k r x| ≤ 1 :=
    Eventually.of_forall fun x => Real.abs_sinc_le_one _
  have hl : ∀ᵐ x ∂volume, Tendsto (fun r => k r x) (𝓝 0) (𝓝 1) := by
    filter_upwards with x
    have hc := Real.continuous_sinc.comp
      (by fun_prop : Continuous (fun r : ℝ => r * ⟪x,n⟫_ℝ))
    simpa [k, Function.comp_def] using hc.tendsto (0 : ℝ)
  have H := weighted_cross_limit (q := id) continuous_id.aestronglyMeasurable hv hi n k hm hb hl
  apply (H.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [(self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)] with r hr
  have hr' : r ≠ 0 := (mem_Ioi.mp hr).ne'
  rw [sineRay, ← integral_smul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [id_eq, k, smul_smul]
  congr 1
  by_cases h : ⟪x,n⟫_ℝ = 0
  · simp [h]
  · rw [Real.sinc_of_ne_zero (mul_ne_zero hr' h)]
    field_simp [hr', h] <;> ring

noncomputable def perp (n z : X) := z - ⟪z,n⟫_ℝ • n

noncomputable def stressRay (μ : Measure Ω) (y w : Ω → X) (d : Ω → ℝ)
    (n : X) (r : ℝ) : X :=
  ∫ z, (Real.exp (-d z * r^2) * Real.cos (r * ⟪y z,n⟫_ℝ)) •
    (⟪w z,n⟫_ℝ • w z) ∂μ

theorem stressRay_limit {y : Ω → X} {d : Ω → ℝ} (hy : AEStronglyMeasurable y μ)
    (hd : AEStronglyMeasurable d μ) (hd0 : ∀ᵐ z ∂μ, 0 ≤ d z)
    (hw : AEStronglyMeasurable w μ) (hi : Integrable (fun z => ‖w z‖ * ‖w z‖) μ)
    (n : X) : Tendsto (stressRay μ y w d n) (𝓝 0) (𝓝 (crossMap hw hw hi n)) := by
  apply weighted_cross_limit hw hw hi
  · intro r
    apply AEStronglyMeasurable.mul
    · apply Real.continuous_exp.comp_aestronglyMeasurable
      exact hd.neg.mul aestronglyMeasurable_const
    · apply Real.continuous_cos.comp_aestronglyMeasurable
      exact aestronglyMeasurable_const.mul (hy.inner aestronglyMeasurable_const)
  · intro r
    filter_upwards [hd0] with z hz
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp (-d z * r^2) * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le
      _ ≤ 1 := by rw [mul_one, Real.exp_le_one_iff]; exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) (sq_nonneg _)
  · filter_upwards with z
    have hc : Continuous (fun r : ℝ => Real.exp (-d z * r^2) * Real.cos (r * ⟪y z,n⟫_ℝ)) := by fun_prop
    simpa using hc.tendsto (0 : ℝ)

theorem scalar_of_linear_projection (S L : X →ₗ[ℝ] X) (hs : S.IsSymmetric)
    (h : ∀ n : X, ‖n‖ = 1 → L n = perp n (S n)) :
    S = (LinearMap.trace ℝ X S / 3) • LinearMap.id := by
  have hd : Module.finrank ℝ X = 3 := by norm_num [X]
  let b := hs.eigenvectorBasis hd
  have hev (j : Fin 3) : S (b j) = hs.eigenvalues hd j • b j :=
    hs.apply_eigenvectorBasis hd j
  have hb (j : Fin 3) : ‖b j‖ = 1 := b.orthonormal.norm_eq_one j
  have hL : L = 0 := by
    apply b.toBasis.ext
    intro j
    change L (b j) = 0
    rw [h _ (hb j), perp, hev, real_inner_smul_left, real_inner_self_eq_norm_sq, hb]
    simp
  have line (x : X) : ∃ c : ℝ, S x = c • x := by
    by_cases hx : x = 0
    · exact ⟨0, by simp [hx]⟩
    have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    let n := ‖x‖⁻¹ • x
    have hn : ‖n‖ = 1 := by simp [n, norm_smul, hr]
    have hxn : ‖x‖ • n = x := by simp [n, smul_smul, hr]
    have hp := h n hn
    rw [hL] at hp
    have hSn : S n = ⟪S n,n⟫_ℝ • n := sub_eq_zero.mp hp.symm
    refine ⟨⟪S n,n⟫_ℝ, ?_⟩
    calc
      S x = S (‖x‖ • n) := congrArg S hxn.symm
      _ = ‖x‖ • S n := map_smul S _ _
      _ = ‖x‖ • (⟪S n,n⟫_ℝ • n) := congrArg (fun z : X => ‖x‖ • z) hSn
      _ = _ := by rw [smul_comm ‖x‖, hxn]
  let u : X := ∑ j, b j
  obtain ⟨c, hc⟩ := line u
  have hu (j : Fin 3) : ⟪u,b j⟫_ℝ = 1 := by
    simp [u, sum_inner, orthonormal_iff_ite.mp b.orthonormal]
  have hec (j : Fin 3) : c = hs.eigenvalues hd j := by
    have eq := hs u (b j)
    simpa only [hc, hev, real_inner_smul_left, real_inner_smul_right, hu, mul_one] using eq
  have hSc : S = c • LinearMap.id := by
    apply b.toBasis.ext
    intro j
    change S (b j) = c • b j
    rw [hev, ← hec]
  have ht : LinearMap.trace ℝ X S = c * 3 := by simp [hSc, LinearMap.trace_id, hd]
  rw [ht, show c * 3 / 3 = c by ring]
  exact hSc

theorem two_slice_isotropy {a b : X → X} {y : Ω → X} {d : Ω → ℝ} (D : ℝ)
    (ha : AEStronglyMeasurable a volume) (ha1 : Integrable (fun x => ‖x‖ * ‖a x‖))
    (hb : AEStronglyMeasurable b volume) (hb1 : Integrable (fun x => ‖x‖ * ‖b x‖))
    (hy : AEStronglyMeasurable y μ) (hd : AEStronglyMeasurable d μ)
    (hd0 : ∀ᵐ z ∂μ, 0 ≤ d z) (hw : AEStronglyMeasurable w μ)
    (hi : Integrable (fun z => ‖w z‖ * ‖w z‖) μ)
    (heq : ∀ n : X, ‖n‖ = 1 → ∀ r : ℝ, 0 < r →
      sineRay b n r = Real.exp (-D*r^2) • sineRay a n r +
        r • perp n (stressRay μ y w d n r)) :
    crossMap hw hw hi = (LinearMap.trace ℝ X (crossMap hw hw hi) / 3) • LinearMap.id := by
  apply scalar_of_linear_projection _ (moment hb hb1 - moment ha ha1) (stress_symmetric hw hi)
  intro n hn
  have hc : Continuous (fun r : ℝ => Real.exp (-D * r^2)) := by fun_prop
  have he : Tendsto (fun r : ℝ => Real.exp (-D * r^2)) (𝓝[>] 0) (𝓝 1) := by
    simpa using (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hl := (sineRay_limit hb hb1 n).sub (he.smul (sineRay_limit ha ha1 n))
  rw [one_smul] at hl
  apply tendsto_nhds_unique hl
  have hp : Continuous (perp n) := by unfold perp; fun_prop
  have H := (hp.tendsto _).comp ((stressRay_limit hy hd hd0 hw hi n).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  apply H.congr'
  filter_upwards [(self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)] with r hr
  have hr' := mem_Ioi.mp hr
  simp only [Function.comp_apply, heq n hn r hr', smul_add,
    smul_comm r⁻¹ (Real.exp _), smul_smul r⁻¹ r, inv_mul_cancel₀ hr'.ne', one_smul,
    add_sub_cancel_left] <;> abel

end WindowMoments
```

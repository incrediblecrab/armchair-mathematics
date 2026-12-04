```lean
private theorem xray_rotate_axis (v u : Space) (hv : ‖v‖ = 1) (hu : ‖u‖ = 1) :
    ∃ R : Space ≃ₗᵢ[ℝ] Space, R v = u := by
  classical
  let w := v - u
  by_cases hw : w = 0
  · exact ⟨LinearIsometryEquiv.refl ℝ Space, sub_eq_zero.mp hw⟩
  have hs : 0 < ‖w‖ ^ 2 := pow_pos (norm_pos_iff.mpr hw) 2
  let a (x : Space) := 2 * inner ℝ w x / ‖w‖ ^ 2
  have ha (x : Space) : a x * ‖w‖ ^ 2 = 2 * inner ℝ w x :=
    div_mul_cancel₀ _ hs.ne'
  let L : Space →ₗ[ℝ] Space :=
    { toFun := fun x => x - a x • w
      map_add' := by
        intro x y
        have h : a (x + y) = a x + a y := by
          simp only [a, inner_add_right]
          ring
        rw [h, add_smul]
        abel
      map_smul' := by
        intro r x
        have h : a (r • x) = r * a x := by
          simp only [a, real_inner_smul_right]
          ring
        change r • x - a (r • x) • w = r • (x - a x • w)
        rw [h, smul_sub, smul_smul] }
  have hnorm (x : Space) : ‖L x‖ = ‖x‖ := by
    change ‖x - a x • w‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm x w,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    linear_combination a x * (ha x)
  let I : Space →ₗᵢ[ℝ] Space := ⟨L, hnorm⟩
  have hsur : Function.Surjective I := by
    change Function.Surjective L
    first
    | exact (FiniteDimensional.injective_iff_surjective L).mp I.injective
    | have hneg (x : Space) : a (L x) = -a x := by
        change 2 * inner ℝ w (x - a x • w) / ‖w‖ ^ 2 = -a x
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, ha,
          div_eq_iff hs.ne']
        linarith only [ha x]
      intro x
      refine ⟨L x, ?_⟩
      change x - a x • w - a (L x) • w = x
      rw [hneg, neg_smul]
      abel
  have hav : a v = 1 := by
    apply (div_eq_iff hs.ne').mpr
    dsimp only [w]
    rw [inner_sub_left, real_inner_self_eq_norm_sq, norm_sub_sq_real,
      real_inner_comm u v, hv, hu]
    ring
  refine ⟨LinearIsometryEquiv.ofSurjective I hsur, ?_⟩
  change v - a v • w = u
  simp [hav, w]

theorem xray_transport_frame
    (v : Space) (hv : ‖v‖ = 1)
    (Q₀ : EuclideanSpace ℝ (Fin 2) → Space) (hQ₀ : Isometry Q₀)
    (hp₀ : ∀ x, inner ℝ v (Q₀ x) = 0)
    (hF₀ : MeasurePreserving
      (fun z : EuclideanSpace ℝ (Fin 2) × ℝ => Q₀ z.1 + z.2 • v)
      ((Measure.euclideanHausdorffMeasure 2).prod volume) volume)
    (u : Space) (hu : ‖u‖ = 1) :
    ∃ Q : EuclideanSpace ℝ (Fin 2) → Space, Isometry Q ∧
      (∀ x, inner ℝ u (Q x) = 0) ∧
      MeasurePreserving (fun z : EuclideanSpace ℝ (Fin 2) × ℝ => Q z.1 + z.2 • u)
        ((Measure.euclideanHausdorffMeasure 2).prod volume) volume := by
  obtain ⟨R, hRv⟩ := xray_rotate_axis v u hv hu
  have hR : MeasurePreserving R (volume : Measure Space) volume := by
    first
    | exact R.measurePreserving
    | refine ⟨R.continuous.measurable, ?_⟩
      ext B hB
      rw [Measure.map_apply R.continuous.measurable hB,
        ← EuclideanSpace.euclideanHausdorffMeasure_eq_volume 3]
      calc
        _ = Measure.euclideanHausdorffMeasure 3 (R '' (R ⁻¹' B)) :=
          (R.isometry.euclideanHausdorffMeasure_image _).symm
        _ = _ := by rw [Set.image_preimage_eq _ R.surjective]
  refine ⟨fun x => R (Q₀ x), R.isometry.comp hQ₀, ?_, ?_⟩
  · intro x
    rw [← hRv]
    simpa using hp₀ x
  · simpa only [Function.comp_def, map_add, map_smul, hRv] using hR.comp hF₀

theorem xray_frame_of_coordinate_volume
    (hcoord : MeasurePreserving
      (fun z : EuclideanSpace ℝ (Fin 2) × ℝ =>
        WithLp.toLp 2 (Fin.cons z.2 (WithLp.ofLp z.1) : Fin 3 → ℝ))
      (volume.prod volume) volume)
    (u : Space) (hu : ‖u‖ = 1) :
    ∃ Q : EuclideanSpace ℝ (Fin 2) → Space, Isometry Q ∧
      (∀ x, inner ℝ u (Q x) = 0) ∧
      MeasurePreserving (fun z : EuclideanSpace ℝ (Fin 2) × ℝ => Q z.1 + z.2 • u)
        ((Measure.euclideanHausdorffMeasure 2).prod volume) volume := by
  let v : Space := EuclideanSpace.single 0 1
  let Q : EuclideanSpace ℝ (Fin 2) → Space := fun x =>
    WithLp.toLp 2 (Fin.cons 0 (WithLp.ofLp x) : Fin 3 → ℝ)
  apply xray_transport_frame v _ Q _ _ _ u hu
  · simp [v]
  · apply isometry_iff_dist_eq.mpr
    intro x y
    simp [Q, EuclideanSpace.dist_eq, Fin.sum_univ_succ]
  · intro x
    first
    | simpa [Q, v]
    | simpa [Q, v, EuclideanSpace.inner_single_left]
    | simp [Q, v, PiLp.inner_apply, Fin.sum_univ_succ]
  · have he (z : EuclideanSpace ℝ (Fin 2) × ℝ) :
        Q z.1 + z.2 • v = WithLp.toLp 2 (Fin.cons z.2 (WithLp.ofLp z.1) : Fin 3 → ℝ) := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [Q, v, EuclideanSpace.single_apply]
    simp only [he, EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
    exact hcoord

#check MeasurableEquiv.piFinSuccAbove
#find MeasurePreserving (MeasurableEquiv.piFinSuccAbove _ _) _ _
#check MeasurableEquiv.toLp
#find MeasurePreserving (MeasurableEquiv.toLp _ _) _ _
#find MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) volume volume
#find MeasurePreserving (WithLp.toLp 2 : (Fin 3 → ℝ) → Space) volume volume
#check MeasurePreserving.prod
#check MeasureTheory.measurePreserving_swap
```

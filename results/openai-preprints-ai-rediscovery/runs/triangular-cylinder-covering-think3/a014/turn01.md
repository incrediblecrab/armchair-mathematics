```lean
open scoped ENNReal

private theorem liftRows_orthonormal_shadow
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : inner ℝ a b = 0) :
    (fun x : E => (inner ℝ a x, inner ℝ b x)) '' Metric.closedBall 0 1 =
      {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 ≤ 1} := by
  have haa : inner ℝ a a = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have hbb : inner ℝ b b = 1 := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  have hba : inner ℝ b a = 0 := (real_inner_comm b a).trans hab
  have hcomb (u v : ℝ) : ‖u • a + v • b‖ ^ 2 = u ^ 2 + v ^ 2 := by
    rw [norm_add_sq_real]
    simp [norm_smul, Real.norm_eq_abs, ha, hb, real_inner_smul_left,
      real_inner_smul_right, hab, sq_abs]
  ext w
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hx
    let u := inner ℝ a x
    let v := inner ℝ b x
    have hdot : inner ℝ (u • a + v • b) x = u ^ 2 + v ^ 2 := by
      simp only [inner_add_left, real_inner_smul_left, u, v, pow_two]
    have h := norm_sub_sq_real (u • a + v • b) x
    rw [hcomb, hdot] at h
    change u ^ 2 + v ^ 2 ≤ 1
    nlinarith only [h, sq_nonneg ‖u • a + v • b - x‖,
      pow_le_pow_left₀ (norm_nonneg x) hx' 2]
  · rcases w with ⟨u, v⟩
    intro hw
    change u ^ 2 + v ^ 2 ≤ 1 at hw
    refine ⟨u • a + v • b, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      nlinarith only [hcomb u v, hw, norm_nonneg (u • a + v • b)]
    · simp [inner_add_right, real_inner_smul_right, haa, hbb, hab, hba]

/-- An orthonormal two-row marginal bound prices every rank-two shadow of
the lifted ball by its actual area, without a separate Jacobian hypothesis. -/
theorem liftRows_price_by_actual_shadow
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    (μ : Measure E)
    (hμ : ∀ a b : E, ‖a‖ = 1 → ‖b‖ = 1 → inner ℝ a b = 0 →
      ∀ U : Set (ℝ × ℝ), MeasurableSet U →
        μ ((fun x : E => (inner ℝ a x, inner ℝ b x)) ⁻¹' U) *
          volume {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 ≤ 1} ≤ volume U)
    (p q : E) (hp : p ≠ 0) (hq : ∀ t : ℝ, q ≠ t • p)
    (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) :
    μ ((fun x : E => (inner ℝ p x, inner ℝ q x)) ⁻¹' S) *
      volume ((fun x : E => (inner ℝ p x, inner ℝ q x)) ''
        Metric.closedBall 0 1) ≤ volume S := by
  classical
  have unitNorm (w : E) (hw : w ≠ 0) : ‖‖w‖⁻¹ • w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
      inv_mul_cancel₀ (norm_pos_iff.mpr hw).ne']
  let a := ‖p‖⁻¹ • p
  have ha : ‖a‖ = 1 := unitNorm p hp
  have hp0 := (norm_pos_iff.mpr hp).ne'
  have hpa : ‖p‖ • a = p := by simp [a, smul_smul, hp0]
  let d := inner ℝ a q
  let z := q - d • a
  have haz : inner ℝ a z = 0 := by
    simp [z, d, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, ha]
  have hz : z ≠ 0 := by
    intro he
    have he' : q = d • a := sub_eq_zero.mp he
    exact hq (d * ‖p‖⁻¹) (by simpa only [a, smul_smul] using he')
  let b := ‖z‖⁻¹ • z
  have hb : ‖b‖ = 1 := unitNorm z hz
  have hz0 := (norm_pos_iff.mpr hz).ne'
  have hab : inner ℝ a b = 0 := by simp [b, real_inner_smul_right, haz]
  have hzb : ‖z‖ • b = z := by simp [b, smul_smul, hz0]
  have hqb : d • a + ‖z‖ • b = q := by rw [hzb]; dsimp only [z]; abel
  let T : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun w => (‖p‖ * w.1, d * w.1 + ‖z‖ * w.2)
      invFun := fun w => (w.1 / ‖p‖, (w.2 - d * (w.1 / ‖p‖)) / ‖z‖)
      left_inv := by
        rintro ⟨u, v⟩
        apply Prod.ext <;> dsimp <;> field_simp [hp0, hz0] <;> ring
      right_inv := by
        rintro ⟨u, v⟩
        apply Prod.ext <;> dsimp <;> field_simp [hp0, hz0] <;> ring
      map_add' := by
        rintro ⟨u, v⟩ ⟨s, t⟩
        apply Prod.ext <;> dsimp <;> ring
      map_smul' := by
        rintro r ⟨u, v⟩
        apply Prod.ext <;> dsimp <;> simp [smul_eq_mul] <;> ring }
  let f := fun x : E => (inner ℝ a x, inner ℝ b x)
  let D := {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 ≤ 1}
  have hrows : (fun x : E => (inner ℝ p x, inner ℝ q x)) = T ∘ f := by
    funext x
    apply Prod.ext
    · simpa only [real_inner_smul_left] using
        (congrArg (fun w : E => inner ℝ w x) hpa).symm
    · simpa only [inner_add_left, real_inner_smul_left] using
        (congrArg (fun w : E => inner ℝ w x) hqb).symm
  have hball : f '' Metric.closedBall 0 1 = D :=
    liftRows_orthonormal_shadow ha hb hab
  let J := ENNReal.ofReal |LinearMap.det T.toLinearMap|
  have hscale (U : Set (ℝ × ℝ)) : volume (T '' U) = J * volume U := by
    change volume (T.toLinearMap '' U) =
      ENNReal.ofReal |LinearMap.det T.toLinearMap| * volume U
    first
    | exact Measure.addHaar_image_linearMap volume T.toLinearMap U
    | exact?
  have hpre : MeasurableSet (T ⁻¹' S) :=
    T.toLinearMap.continuous_of_finiteDimensional.measurable hS
  have H := hμ a b ha hb hab (T ⁻¹' S) hpre
  change μ (f ⁻¹' (T ⁻¹' S)) * volume D ≤ volume (T ⁻¹' S) at H
  rw [hrows, Set.image_comp, hball, hscale]
  calc
    _ = J * (μ (f ⁻¹' (T ⁻¹' S)) * volume D) := by
      change μ (f ⁻¹' (T ⁻¹' S)) * (J * volume D) = _
      ac_rfl
    _ ≤ J * volume (T ⁻¹' S) := mul_le_mul_left' H J
    _ = volume S := by rw [← hscale, T.surjective.image_preimage S]
```

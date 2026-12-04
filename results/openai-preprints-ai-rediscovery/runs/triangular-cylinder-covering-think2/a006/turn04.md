```lean
open scoped ENNReal
local notation "RepairPlane" => EuclideanSpace ℝ (Fin 2)

set_option maxHeartbeats 1600000

theorem obliqueIntercept_cylinder_of_gram
    (u : Space) (hu : ‖u‖ = 1) (F : RepairPlane →ₗ[ℝ] Space)
    (M : RepairPlane ≃ₗ[ℝ] RepairPlane)
    (hM : ∀ p, ‖M p‖ ^ 2 = ‖F p‖ ^ 2 - (inner ℝ u (F p)) ^ 2)
    (B : Set RepairPlane) (hB : MeasurableSet B) (hfin : volume B ≠ ⊤) :
    ∃ c : Cylinder, c.axis = u ∧
      c.carrier = {z | ∃ p ∈ B, ∃ r : ℝ, z = F p + r • u} ∧
      area c.base = |LinearMap.det M.toLinearMap| * (volume B).toReal := by
  classical
  let T (p : RepairPlane) := projection u (F p)
  have hnorm (p : RepairPlane) : ‖T p‖ = ‖M p‖ := by
    have hs : ‖T p‖ ^ 2 = ‖F p‖ ^ 2 - (inner ℝ u (F p)) ^ 2 := by
      simp only [T, projection, norm_sub_sq_real, norm_smul, hu, mul_one,
        Real.norm_eq_abs, sq_abs, real_inner_smul_right, real_inner_comm (F p) u]
      ring
    simpa only [Real.sqrt_sq (norm_nonneg _)] using
      congrArg Real.sqrt (hs.trans (hM p).symm)
  have hsub (p q : RepairPlane) : T (p - q) = T p - T q := by
    simp only [T, projection, map_sub, inner_sub_right, sub_smul]
    abel
  let j (p : RepairPlane) := T (M.symm p)
  have hj : Isometry j := by
    apply Isometry.of_dist_eq
    intro x y
    change dist (T (M.symm x)) (T (M.symm y)) = dist x y
    simp only [dist_eq_norm, ← hsub, hnorm, map_sub, M.apply_symm_apply]
  let W := M '' B
  have mW : MeasurableSet W := by
    have he : W = M.symm ⁻¹' B := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        change M.symm (M q) ∈ B
        simpa using hq
      · intro hp
        exact ⟨M.symm p, hp, M.apply_symm_apply p⟩
    rw [he]
    exact hB.preimage M.symm.toLinearMap.continuous_of_finiteDimensional.measurable
  have mBase : MeasurableSet (j '' W) :=
    hj.isClosedEmbedding.measurableEmbedding.measurableSet_image' mW
  have hplane (s : Set RepairPlane) :
      Measure.euclideanHausdorffMeasure 2 (j '' s) = volume s := by
    calc
      _ = Measure.euclideanHausdorffMeasure 2 s := hj.euclideanHausdorffMeasure_image s
      _ = _ := by
        have hd : Module.finrank ℝ RepairPlane = 2 := by simp
        have he : (Measure.euclideanHausdorffMeasure (Module.finrank ℝ RepairPlane) :
            Measure RepairPlane) = volume :=
          InnerProductSpace.euclideanHausdorffMeasure_eq_volume
        rw [hd] at he
        rw [he]
  have hW : volume W = ENNReal.ofReal |LinearMap.det M.toLinearMap| * volume B := by
    change volume (M.toLinearMap '' B) = _
    exact Measure.addHaar_image_linearMap volume _ _
  have hbase : j '' W = T '' B := by
    ext z
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨p, hp, by simp [j]⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨M p, ⟨p, hp, rfl⟩, by simp [j]⟩
  let c : Cylinder := {
    axis := u
    unit_axis := hu
    base := j '' W
    perpendicular := by
      rw [hbase]
      rintro _ ⟨p, _, rfl⟩
      simp [T, projection, inner_sub_right, real_inner_smul_right, hu]
    measurable := mBase
    finite_area := by
      rw [hplane, hW]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin }
  refine ⟨c, rfl, ?_, ?_⟩
  · ext z
    change (∃ b ∈ j '' W, ∃ r : ℝ, z = b + r • u) ↔ _
    rw [hbase]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, r, rfl⟩
      refine ⟨p, hp, r - inner ℝ u (F p), ?_⟩
      simp only [T, projection, sub_smul]
      abel
    · rintro ⟨p, hp, r, rfl⟩
      refine ⟨T p, ⟨p, hp, rfl⟩, r + inner ℝ u (F p), ?_⟩
      simp only [T, projection, add_smul]
      abel
  · change (Measure.euclideanHausdorffMeasure 2 (j '' W)).toReal = _
    rw [hplane, hW, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]

private theorem obliqueIntercept_conjugate_det
    (e : RepairPlane ≃ₗ[ℝ] (Fin 2 → ℝ))
    (f : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) :
    LinearMap.det (e.symm.conj f) = LinearMap.det f := by
  classical
  first
  | exact LinearEquiv.det_conj _ _
  | exact LinearMap.det_conj _ _
  | let b := Pi.basisFun ℝ (Fin 2)
    have hm : LinearMap.toMatrix (b.map e.symm) (b.map e.symm) (e.symm.conj f) =
        LinearMap.toMatrix b b f := by
      ext i j
      simp only [LinearMap.toMatrix_apply] <;>
        change b.repr (e (e.symm (f (e (e.symm (b j)))))) i = b.repr (f (b j)) i <;>
        simp only [e.apply_symm_apply]
    calc
      _ = (LinearMap.toMatrix (b.map e.symm) (b.map e.symm) (e.symm.conj f)).det := by
        symm
        apply LinearMap.det_toMatrix
      _ = (LinearMap.toMatrix b b f).det := congrArg Matrix.det hm
      _ = _ := by apply LinearMap.det_toMatrix

private theorem obliqueIntercept_gram_factor (a b c d : ℝ)
    (hc : c ≠ 0) (hd : d ≠ 0) (dd : d^2 = b^2 + c^2) (da : d^2 + a^2 = 1) :
    ∃ M : RepairPlane ≃ₗ[ℝ] RepairPlane, LinearMap.det M.toLinearMap = c ∧
      ∀ p : RepairPlane, (M p 0)^2 + (M p 1)^2 =
        (p 0)^2 + (p 1)^2 - (a*p 0 + b*p 1)^2 := by
  classical
  let e : RepairPlane ≃ₗ[ℝ] (Fin 2 → ℝ) := {
    toFun := fun x i => x i
    invFun := fun x => WithLp.toLp 2 x
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let N : Matrix (Fin 2) (Fin 2) ℝ := !![d, -(a*b/d); 0, c/d]
  let L : RepairPlane →ₗ[ℝ] RepairPlane := e.symm.conj N.toLin'
  have evalL (p : RepairPlane) :
      (fun i => L p i) = N.mulVec (fun i => p i) := by
    change e (e.symm (N.toLin' (e p))) = _
    rw [e.apply_symm_apply] <;> first | rfl | exact Matrix.toLin'_apply _ _
  have coords (p : RepairPlane) :
      L p 0 = d*p 0 - (a*b/d)*p 1 ∧ L p 1 = (c/d)*p 1 := by
    constructor
    · simpa [N, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, sub_eq_add_neg]
        using congrFun (evalL p) 0
    · simpa [N, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
        using congrFun (evalL p) 1
  have hdet : LinearMap.det L = c := by
    calc
      _ = LinearMap.det N.toLin' := obliqueIntercept_conjugate_det e N.toLin'
      _ = N.det := by first | apply Matrix.det_toLin' | simpa | exact?
      _ = c := by
        rw [Matrix.det_fin_two]
        change d*(c/d) - (-(a*b/d))*0 = c
        field_simp [hd] <;> ring
  have bij : Function.Bijective L := by
    constructor
    · intro x y h
      have H₀ : L x 0 = L y 0 := congrArg (fun v : RepairPlane => v 0) h
      have H₁ : L x 1 = L y 1 := congrArg (fun v : RepairPlane => v 1) h
      rw [(coords x).2, (coords y).2] at H₁
      have hy : x 1 = y 1 := mul_left_cancel₀ (div_ne_zero hc hd) H₁
      rw [(coords x).1, (coords y).1, hy] at H₀
      have hx : x 0 = y 0 := mul_left_cancel₀ hd (show d*x 0 = d*y 0 by linarith only [H₀])
      apply e.injective
      funext i
      fin_cases i
      · exact hx
      · exact hy
    · intro y
      let x : RepairPlane :=
        WithLp.toLp 2 ![(y 0 + (a*b/d)*((d/c)*y 1))/d, (d/c)*y 1]
      refine ⟨x, e.injective ?_⟩
      funext i
      fin_cases i
      · change L x 0 = y 0
        rw [(coords x).1]
        change d*((y 0 + (a*b/d)*((d/c)*y 1))/d) - (a*b/d)*((d/c)*y 1) = y 0
        field_simp [hd, hc] <;> ring
      · change L x 1 = y 1
        rw [(coords x).2]
        change (c/d)*((d/c)*y 1) = y 1
        field_simp [hd, hc] <;> ring
  let M := LinearEquiv.ofBijective L bij
  refine ⟨M, hdet, ?_⟩
  intro p
  change (L p 0)^2 + (L p 1)^2 = _
  rw [(coords p).1, (coords p).2]
  have poly :
      (d^2*p 0-a*b*p 1)^2 + (c*p 1)^2 =
        d^2*((p 0)^2+(p 1)^2-(a*p 0+b*p 1)^2) := by
    linear_combination (d^2*(p 0)^2+b^2*(p 1)^2)*da - (p 1)^2*dd
  calc
    _ = ((d^2*p 0-a*b*p 1)^2 + (c*p 1)^2)/d^2 := by field_simp [hd] <;> ring
    _ = _ := by rw [poly] <;> field_simp [hd] <;> ring

theorem obliqueIntercept_horizontal_cylinder
    (u : Space) (hu : ‖u‖ = 1) (hz : u 2 ≠ 0)
    (B : Set RepairPlane) (hB : MeasurableSet B) (hfin : volume B ≠ ⊤) :
    ∃ C : Cylinder, C.axis = u ∧
      C.carrier = {z | ∃ p ∈ B, ∃ r : ℝ,
        z = (WithLp.toLp 2 ![p 0, p 1, (0 : ℝ)] : Space) + r • u} ∧
      area C.base = |u 2| * (volume B).toReal := by
  classical
  let F : RepairPlane →ₗ[ℝ] Space := {
    toFun := fun p => WithLp.toLp 2 ![p 0, p 1, (0 : ℝ)]
    map_add' := by
      intro x y
      ext i
      fin_cases i <;> first | rfl | change (0 : ℝ) = 0 + 0; ring
    map_smul' := by
      intro t x
      ext i
      fin_cases i <;> first | rfl | change (0 : ℝ) = t * 0; ring }
  have F0 (p : RepairPlane) : F p 0 = p 0 := rfl
  have F1 (p : RepairPlane) : F p 1 = p 1 := rfl
  have F2 (p : RepairPlane) : F p 2 = 0 := rfl
  have dot3 (v w : Space) :
      inner ℝ v w = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := by
    first
    | change (∑ i : Fin 3, w i * v i) = _
    | change (∑ i : Fin 3, v i * w i) = _
    simp [Fin.sum_univ_succ] <;> ring
  have norm2 (v : RepairPlane) : ‖v‖^2 = (v 0)^2 + (v 1)^2 := by
    rw [← real_inner_self_eq_norm_sq]
    change (∑ i : Fin 2, v i * v i) = _
    simp [Fin.sum_univ_succ, pow_two]
  let a := u 0
  let b := u 1
  let c := u 2
  have hc : c ≠ 0 := hz
  have hunit : a^2 + b^2 + c^2 = 1 := by
    have H := dot3 u u
    rw [real_inner_self_eq_norm_sq, hu] at H
    dsimp only [a,b,c]
    nlinarith only [H]
  let d := Real.sqrt (b^2 + c^2)
  have hp : 0 < b^2 + c^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hc)
  have hd : 0 < d := Real.sqrt_pos.mpr hp
  have dd : d^2 = b^2 + c^2 := Real.sq_sqrt hp.le
  have da : d^2 + a^2 = 1 := by linarith only [hunit, dd]
  obtain ⟨M, hdet, hm⟩ := obliqueIntercept_gram_factor a b c d hc hd.ne' dd da
  have gram (p : RepairPlane) : ‖M p‖^2 = ‖F p‖^2 - (inner ℝ u (F p))^2 := by
    have hf : ‖F p‖^2 = (p 0)^2 + (p 1)^2 := by
      rw [← real_inner_self_eq_norm_sq, dot3, F0, F1, F2]
      ring
    have hi : inner ℝ u (F p) = a*p 0 + b*p 1 := by
      rw [dot3, F0, F1, F2]
      dsimp only [a,b]
      ring
    rw [norm2, hf, hi, hm]
  obtain ⟨C, haxis, hcarrier, harea⟩ :=
    obliqueIntercept_cylinder_of_gram u hu F M gram B hB hfin
  exact ⟨C, haxis, hcarrier, by simpa only [hdet] using harea⟩

/-- Sufficient certificate for a counterexample in a single affine chart.
The membership tests use unnormalized slope vectors, so rational slopes and
polygonal intercept sets require no square roots in the coverage test. -/
theorem obliqueIntercept_slope_certificate
    {K : Set Space} (hK : IsConvexBody K) {m : ℕ}
    (v : Fin m → Space) (hv : ∀ i, v i 2 = 1)
    (B : Fin m → Set RepairPlane) (hB : ∀ i, MeasurableSet (B i))
    (hfin : ∀ i, volume (B i) ≠ ⊤)
    (hcover : ∀ z ∈ K, ∃ i : Fin m,
      (WithLp.toLp 2 ![z 0 - z 2 * v i 0, z 1 - z 2 * v i 1] : RepairPlane) ∈ B i)
    (hbudget : (∑ i, (volume (B i)).toReal / ‖v i‖) < minShadowArea K / 2) :
    ¬ P := by
  classical
  have hn (i : Fin m) : ‖v i‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    intro he
    have h := hv i
    rw [he] at h
    exact (zero_ne_one : (0 : ℝ) ≠ 1) h
  let u (i : Fin m) : Space := ‖v i‖⁻¹ • v i
  have hu (i : Fin m) : ‖u i‖ = 1 := by
    simp only [u, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (hn i)]
  have hz (i : Fin m) : u i 2 = ‖v i‖⁻¹ := by
    change ‖v i‖⁻¹ * v i 2 = _
    rw [hv i, mul_one]
  choose C haxis hcarrier harea using fun i =>
    obliqueIntercept_horizontal_cylinder (u i) (hu i) (by rw [hz]; exact inv_ne_zero (hn i))
      (B i) (hB i) (hfin i)
  have hc : Covers K C := by
    intro z hk
    obtain ⟨i, hi⟩ := hcover z hk
    refine ⟨i, ?_⟩
    rw [hcarrier i]
    refine ⟨_, hi, z 2 * ‖v i‖, ?_⟩
    have hr : (z 2 * ‖v i‖) • u i = z 2 • v i := by
      simp only [u, smul_smul, mul_assoc, mul_inv_cancel₀ (hn i), mul_one]
    rw [hr]
    ext j
    fin_cases j
    · change z 0 = (z 0 - z 2 * v i 0) + z 2 * v i 0
      ring
    · change z 1 = (z 1 - z 2 * v i 1) + z 2 * v i 1
      ring
    · change z 2 = 0 + z 2 * v i 2
      rw [hv i, mul_one, zero_add]
  have cost : totalArea C = ∑ i, (volume (B i)).toReal / ‖v i‖ := by
    unfold totalArea
    apply Finset.sum_congr rfl
    intro i _
    rw [harea i, hz i, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), div_eq_mul_inv]
    exact mul_comm _ _
  intro hP
  have h := hP K hK m C hc
  rw [cost] at h
  exact (not_lt_of_ge h) hbudget
```

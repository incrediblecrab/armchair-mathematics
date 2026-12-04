```lean
open scoped ENNReal

theorem triangle_sheet_affine_image_le
    (F : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) (w : Fin 2 → ℝ)
    {A B : Set (Fin 2 → ℝ)} (hB : MeasurableSet B)
    (h : ∀ x ∈ A, w + F x ∈ B) :
    ENNReal.ofReal |LinearMap.det F| * volume A ≤ volume B := by
  calc
    _ = volume (F '' A) := (Measure.addHaar_image_linearMap volume F A).symm
    _ ≤ volume ((fun y => w + y) ⁻¹' B) := by
      apply measure_mono
      rintro _ ⟨x, hx, rfl⟩
      exact h x hx
    _ = volume B :=
      (measurePreserving_add_left volume w).measure_preimage hB.nullMeasurableSet

theorem triangle_sheet_chart_cost {m : ℕ}
    (F : Fin m → (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
    (w : Fin m → Fin 2 → ℝ) (B : Fin m → Set (Fin 2 → ℝ))
    (hB : ∀ i, MeasurableSet (B i))
    (hc : ∀ x : Fin 2 → ℝ, (∀ j, 0 ≤ x j) → x 0 + x 1 ≤ 1 →
      ∃ i, w i + F i x ∈ B i)
    {d : ℝ} (hd : ∀ i, d ≤ |LinearMap.det (F i)|) :
    ENNReal.ofReal d ≤ 2 * ∑ i, volume (B i) := by
  classical
  let Q : Set (Fin 2 → ℝ) := Icc 0 1
  let T := Q ∩ {x : Fin 2 → ℝ | x 0 + x 1 ≤ 1}
  have hT : MeasurableSet T :=
    measurableSet_Icc.inter (measurableSet_le
      ((measurable_pi_apply 0).add (measurable_pi_apply 1)) measurable_const)
  have hQ : volume Q = 1 := by simp [Q, Real.volume_Icc_pi]
  let R := (fun x : Fin 2 → ℝ => 1 - x) ⁻¹' T
  have hR : volume R ≤ volume T := by
    let N := (-1 : ℝ) • (LinearMap.id : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
    have H := triangle_sheet_affine_image_le N 1 (A := R) hT (by
      intro x hx
      change 1 - x ∈ T at hx
      simpa [N, sub_eq_add_neg] using hx)
    simpa [N, LinearMap.det_smul, abs_pow] using H
  have hhalf : (1 : ℝ≥0∞) ≤ volume T + volume T := by
    have hsub : Q ⊆ T ∪ R := by
      intro x hx
      by_cases h : x 0 + x 1 ≤ 1
      · exact Or.inl ⟨hx, h⟩
      · right
        change 1 - x ∈ T
        refine ⟨⟨fun j => ?_, fun j => ?_⟩, ?_⟩
        · exact sub_nonneg.mpr (hx.2 j)
        · change 1 - x j ≤ 1
          have hj : 0 ≤ x j := hx.1 j
          linarith
        · change (1 - x 0) + (1 - x 1) ≤ 1
          linarith
    calc
      (1 : ℝ≥0∞) = volume Q := hQ.symm
      _ ≤ volume (T ∪ R) := measure_mono hsub
      _ ≤ volume T + volume R := measure_union_le _ _
      _ ≤ _ := add_le_add le_rfl hR
  let A (i : Fin m) := (fun x => w i + F i x) ⁻¹' B i
  have hpiece (i : Fin m) : ENNReal.ofReal d * volume (A i) ≤ volume (B i) := by
    calc
      _ ≤ ENNReal.ofReal |LinearMap.det (F i)| * volume (A i) := by
        gcongr <;> exact hd i
      _ ≤ _ := triangle_sheet_affine_image_le (F i) (w i) (hB i) (fun _ hx => hx)
  have hsub : T ⊆ ⋃ i, A i := fun x hx =>
    Set.mem_iUnion.mpr (hc x hx.1.1 hx.2)
  have hsum : volume T ≤ ∑ i, volume (A i) :=
    (measure_mono hsub).trans (by
      simpa only [tsum_fintype] using (measure_iUnion_le (μ := volume) A))
  have hcost : ENNReal.ofReal d * volume T ≤ ∑ i, volume (B i) := by
    calc
      _ ≤ ENNReal.ofReal d * (∑ i, volume (A i)) := by gcongr
      _ = ∑ i, ENNReal.ofReal d * volume (A i) := by rw [Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum fun i _ => hpiece i
  calc
    ENNReal.ofReal d = ENNReal.ofReal d * 1 := (mul_one _).symm
    _ ≤ ENNReal.ofReal d * (volume T + volume T) := by gcongr
    _ = ENNReal.ofReal d * volume T + ENNReal.ofReal d * volume T := mul_add _ _ _
    _ ≤ (∑ i, volume (B i)) + ∑ i, volume (B i) := add_le_add hcost hcost
    _ = _ := (two_mul _).symm

private theorem sheet_toLp_measurable :
    Measurable (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) := by
  first
  | exact (PiLp.volume_preserving_toLp (Fin 2)).measurable
  | fun_prop
  | exact?

theorem triangle_sheet_base_price (e : EuclideanSpace ℝ (Fin 2) → Space)
    (he : Isometry e) (c : Cylinder) :
    volume ((fun x : Fin 2 → ℝ => e (WithLp.toLp 2 x)) ⁻¹' c.base) ≤
      Measure.euclideanHausdorffMeasure 2 c.base := by
  let B := (fun x : Fin 2 → ℝ => e (WithLp.toLp 2 x)) ⁻¹' c.base
  have hB : MeasurableSet B :=
    c.measurable.preimage (he.continuous.measurable.comp sheet_toLp_measurable)
  have hid : (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → (Fin 2 → ℝ)) ⁻¹' B =
      e ⁻¹' c.base := by ext x; rfl
  calc
    volume B = volume (e ⁻¹' c.base) := by
      rw [← hid]
      exact ((PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
        hB.nullMeasurableSet).symm
    _ = Measure.euclideanHausdorffMeasure 2 (e ⁻¹' c.base) := by
      rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2]
    _ = Measure.euclideanHausdorffMeasure 2 (e '' (e ⁻¹' c.base)) :=
      (he.euclideanHausdorffMeasure_image _).symm
    _ ≤ _ := measure_mono (Set.image_preimage_subset _ _)

theorem triangle_sheet_physical_chart_bound {K : Set Space} {m : ℕ}
    {c : Fin m → Cylinder} (hc : Covers K c) (o p q : Space)
    (hT : ∀ x : Fin 2 → ℝ, (∀ j, 0 ≤ x j) → x 0 + x 1 ≤ 1 →
      o + x 0 • p + x 1 • q ∈ K)
    (e : Fin m → EuclideanSpace ℝ (Fin 2) → Space) (he : ∀ i, Isometry (e i))
    (F : Fin m → (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
    (hF : ∀ i (x : Fin 2 → ℝ), e i (WithLp.toLp 2 (F i x)) =
      projection (c i).axis (o + x 0 • p + x 1 • q))
    {d : ℝ} (hd : 0 ≤ d) (hdet : ∀ i, d ≤ |LinearMap.det (F i)|) :
    d / 2 ≤ totalArea c := by
  classical
  let B (i : Fin m) := (fun x : Fin 2 → ℝ => e i (WithLp.toLp 2 x)) ⁻¹' (c i).base
  have hB (i) : MeasurableSet (B i) :=
    (c i).measurable.preimage ((he i).continuous.measurable.comp sheet_toLp_measurable)
  have H := triangle_sheet_chart_cost F (fun _ => 0) B hB (by
    intro x hx hsum
    obtain ⟨i, hi⟩ := hc _ (hT x hx hsum)
    rw [quarterGrid_carrier_eq_preimage] at hi
    refine ⟨i, ?_⟩
    rw [zero_add]
    change e i (WithLp.toLp 2 (F i x)) ∈ (c i).base
    rw [hF]
    exact hi) hdet
  have hsum : ∑ i, Measure.euclideanHausdorffMeasure 2 (c i).base =
      ENNReal.ofReal (totalArea c) := by
    unfold totalArea
    rw [ENNReal.ofReal_sum_of_nonneg]
    · exact Finset.sum_congr rfl fun i _ =>
        (ENNReal.ofReal_toReal (c i).finite_area).symm
    · exact fun _ _ => ENNReal.toReal_nonneg
  have hprice : ∑ i, volume (B i) ≤ ENNReal.ofReal (totalArea c) := by
    rw [← hsum]
    exact Finset.sum_le_sum fun i _ => triangle_sheet_base_price (e i) (he i) (c i)
  have HH : ENNReal.ofReal d ≤ 2 * ENNReal.ofReal (totalArea c) :=
    H.trans (by simpa only [two_mul] using add_le_add hprice hprice)
  have ht : 0 ≤ totalArea c := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have Hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ENNReal.ofReal_ne_top) HH
  rw [ENNReal.toReal_ofReal hd, ENNReal.toReal_mul, ENNReal.toReal_ofReal ht] at Hreal
  norm_num at Hreal
  linarith

private theorem sheet_orthogonal_chart (o v z : Space)
    (hv : ‖v‖ = 1) (hz : ‖z‖ = 1) (hvz : inner ℝ v z = 0) :
    Isometry (fun x : EuclideanSpace ℝ (Fin 2) => o + (x 0 • v + x 1 • z)) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  change ‖(o + (x 0 • v + x 1 • z)) - (o + (y 0 • v + y 1 • z))‖ = ‖x-y‖
  rw [show (o + (x 0 • v + x 1 • z)) - (o + (y 0 • v + y 1 • z)) =
    (x 0-y 0) • v + (x 1-y 1) • z by module]
  have hl (s t : ℝ) : ‖s • v + t • z‖^2 = s^2+t^2 := by
    simp [norm_add_sq_real, norm_smul, real_inner_smul_left, real_inner_smul_right,
      hvz, hv, hz, Real.norm_eq_abs, sq_abs]
  have hr : ‖x-y‖^2 = (x 0-y 0)^2+(x 1-y 1)^2 := by
    rw [← real_inner_self_eq_norm_sq]
    first
    | change (∑ i : Fin 2, (x i - y i) * (x i - y i)) = _
      simp [Fin.sum_univ_succ, pow_two]
    | simp [PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_succ, pow_two] <;> ring
  calc
    _ = Real.sqrt (‖(x 0-y 0) • v + (x 1-y 1) • z‖^2) :=
      (Real.sqrt_sq (norm_nonneg _)).symm
    _ = _ := by rw [hl, ← hr, Real.sqrt_sq (norm_nonneg _)]

private theorem sheet_pair_chart (o a b : Space) {d : ℝ} (hd : 0 < d)
    (hg : d^2 ≤ ‖a‖^2 * ‖b‖^2 - (inner ℝ a b)^2) :
    ∃ (e : EuclideanSpace ℝ (Fin 2) → Space)
      (F : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)),
      Isometry e ∧ d ≤ |LinearMap.det F| ∧
        ∀ x : Fin 2 → ℝ, e (WithLp.toLp 2 (F x)) = o + (x 0 • a + x 1 • b) := by
  have ha : 0 < ‖a‖ := by
    by_contra! hn
    have h0 := norm_eq_zero.mp (le_antisymm hn (norm_nonneg a))
    have hbad : d^2 ≤ 0 := by simpa [h0] using hg
    exact (not_lt_of_ge hbad) (sq_pos_of_pos hd)
  let v := ‖a‖⁻¹ • a
  have hv : ‖v‖ = 1 := by
    simp [v, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), ha.ne']
  have hva : ‖a‖ • v = a := by simp [v, smul_smul, ha.ne']
  let t := inner ℝ v b
  let w := b - t • v
  have hvo : inner ℝ v w = 0 := by
    simp [w, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv, t]
  have hi : inner ℝ a b = ‖a‖ * t := by
    calc
      _ = inner ℝ (‖a‖ • v) b := by rw [hva]
      _ = _ := by rw [real_inner_smul_left]
  have hbw : ‖w‖^2 = ‖b‖^2 - t^2 := by
    have hr : inner ℝ b v = t := real_inner_comm _ _
    simp only [w, norm_sub_sq_real, real_inner_smul_right, hr, norm_smul, hv,
      mul_one, Real.norm_eq_abs, sq_abs]
    ring
  have hg' : d^2 ≤ (‖a‖*‖w‖)^2 := by
    rw [mul_pow, hbw]
    rw [hi] at hg
    nlinarith only [hg]
  have hw : 0 < ‖w‖ := by
    by_contra! hn
    have h0 := le_antisymm hn (norm_nonneg w)
    rw [h0, mul_zero] at hg'
    nlinarith only [hg', sq_pos_of_pos hd]
  let z := ‖w‖⁻¹ • w
  have hz : ‖z‖ = 1 := by
    simp [z, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw), hw.ne']
  have hvz : inner ℝ v z = 0 := by simp [z, real_inner_smul_right, hvo]
  have hzw : ‖w‖ • z = w := by simp [z, smul_smul, hw.ne']
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![‖a‖, t; 0, ‖w‖]
  let F := Matrix.toLin' M
  have hdet : LinearMap.det F = M.det := by
    first | exact Matrix.det_toLin' _ | simp [F] | exact?
  have hF (x : Fin 2 → ℝ) : F x = ![‖a‖ * x 0 + t*x 1, ‖w‖ * x 1] := by
    funext j
    first | change (M.mulVec x) j = _ | simp only [F, Matrix.toLin'_apply]
    fin_cases j <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  refine ⟨_, F, sheet_orthogonal_chart o v z hv hz hvz, ?_, ?_⟩
  · have hprice := Real.sqrt_le_sqrt hg'
    rw [Real.sqrt_sq hd.le, Real.sqrt_sq (mul_nonneg ha.le hw.le)] at hprice
    rw [hdet]
    simpa [M, Matrix.det_fin_two, abs_mul, abs_of_nonneg ha.le, abs_of_nonneg hw.le]
      using hprice
  · intro x
    change o + ((F x) 0 • v + (F x) 1 • z) = _
    rw [hF]
    change o + ((‖a‖ * x 0 + t*x 1) • v + (‖w‖ * x 1) • z) = _
    have hb : t • v + w = b := by dsimp [w]; abel
    calc
      _ = o + (x 0 • (‖a‖ • v) + x 1 • (t • v + ‖w‖ • z)) := by module
      _ = _ := by rw [hva, hzw, hb]

theorem triangle_sheet_projected_gram (u p q : Space) (hu : ‖u‖ = 1) :
    ‖projection u p‖^2 * ‖projection u q‖^2 -
      (inner ℝ (projection u p) (projection u q))^2 =
      ((Matrix.of ![WithLp.ofLp p, WithLp.ofLp q, WithLp.ofLp u]).det)^2 := by
  have coord (x y : Space) : inner ℝ x y = x 0*y 0+x 1*y 1+x 2*y 2 := by
    first
    | change (∑ i : Fin 3, y i * x i) = _
      simp [Fin.sum_univ_succ] <;> ring
    | change (∑ i : Fin 3, x i * y i) = _
      simp [Fin.sum_univ_succ] <;> ring
    | simp [PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_succ] <;> ring
  have unit : u 0*u 0 + u 1*u 1 + u 2*u 2 = 1 := by
    rw [← coord, real_inner_self_eq_norm_sq, hu]
    norm_num
  have H (v w : Space) : inner ℝ (projection u v) (projection u w) =
      inner ℝ v w - inner ℝ u v * inner ℝ u w := by
    simp only [projection, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
    rw [real_inner_comm v u]
    ring
  rw [← real_inner_self_eq_norm_sq (projection u p),
    ← real_inner_self_eq_norm_sq (projection u q)]
  simp only [H]
  calc
    _ = ((Matrix.of ![WithLp.ofLp p, WithLp.ofLp q, WithLp.ofLp u]).det)^2 +
        (1-(u 0*u 0+u 1*u 1+u 2*u 2)) *
          (inner ℝ p p * inner ℝ q q - (inner ℝ p q)^2) := by
      simp only [coord]
      norm_num [Matrix.det_fin_three] <;> ring
    _ = _ := by rw [unit]; ring

theorem triangle_sheet_determinant_price {K : Set Space} {m : ℕ} {c : Fin m → Cylinder}
    (hc : Covers K c) (o p q : Space)
    (hT : ∀ x : Fin 2 → ℝ, (∀ j, 0 ≤ x j) → x 0 + x 1 ≤ 1 →
      o + x 0 • p + x 1 • q ∈ K)
    {d : ℝ} (hd : 0 < d)
    (hdet : ∀ i, d ≤ |(Matrix.of ![WithLp.ofLp p, WithLp.ofLp q,
      WithLp.ofLp (c i).axis]).det|) :
    d / 2 ≤ totalArea c := by
  classical
  have hG (i : Fin m) : d^2 ≤ ‖projection (c i).axis p‖^2 *
      ‖projection (c i).axis q‖^2 -
      (inner ℝ (projection (c i).axis p) (projection (c i).axis q))^2 := by
    rw [triangle_sheet_projected_gram _ _ _ (c i).unit_axis]
    simpa only [sq_abs] using pow_le_pow_left₀ hd.le (hdet i) 2
  choose e F he hprice hF using fun i => sheet_pair_chart (projection (c i).axis o)
    (projection (c i).axis p) (projection (c i).axis q) hd (hG i)
  apply triangle_sheet_physical_chart_bound hc o p q hT e he F _ hd.le hprice
  intro i x
  rw [hF]
  simp only [projection, inner_add_right, real_inner_smul_right]
  module
```

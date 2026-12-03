import Mathlib

open Set MeasureTheory

namespace Problem

abbrev Space := EuclideanSpace ℝ (Fin 3)

def IsConvexBody (K : Set Space) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

noncomputable def projection (u z : Space) : Space := z - (inner ℝ u z) • u

noncomputable def area (B : Set Space) : ℝ := (Measure.euclideanHausdorffMeasure 2 B).toReal

noncomputable def shadowArea (K : Set Space) (u : Space) : ℝ := area (projection u '' K)

noncomputable def minShadowArea (K : Set Space) : ℝ :=
  sInf {a : ℝ | ∃ u : Space, ‖u‖ = 1 ∧ a = shadowArea K u}

structure Cylinder where
  axis : Space
  base : Set Space
  unit_axis : ‖axis‖ = 1
  perpendicular : ∀ z ∈ base, inner ℝ axis z = 0
  measurable : MeasurableSet base
  finite_area : Measure.euclideanHausdorffMeasure 2 base ≠ ⊤

def Cylinder.carrier (c : Cylinder) : Set Space :=
  {z | ∃ b ∈ c.base, ∃ r : ℝ, z = b + r • c.axis}

def Covers (K : Set Space) {m : ℕ} (c : Fin m → Cylinder) : Prop :=
  ∀ z ∈ K, ∃ i : Fin m, z ∈ (c i).carrier

noncomputable def totalArea {m : ℕ} (c : Fin m → Cylinder) : ℝ :=
  ∑ i : Fin m, area (c i).base

def P : Prop :=
  ∀ K : Set Space, IsConvexBody K → ∀ (m : ℕ) (c : Fin m → Cylinder),
    Covers K c → minShadowArea K / 2 ≤ totalArea c


-- from e01/library/l00
theorem quarterGrid_carrier_eq_preimage (c : Cylinder) :
    c.carrier = projection c.axis ⁻¹' c.base := by
  ext z
  constructor
  · rintro ⟨b, hb, r, rfl⟩
    change projection c.axis (b + r • c.axis) ∈ c.base
    simpa [projection, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, c.unit_axis, c.perpendicular b hb] using hb
  · intro hz
    exact ⟨projection c.axis z, hz, inner ℝ c.axis z, (sub_add_cancel _ _).symm⟩

theorem cover_bound_of_dominated_projections {K : Set Space} {m : ℕ}
    {c : Fin m → Cylinder} (hc : Covers K c) (μ : Measure Space)
    (hd : ∀ i, Measure.map (projection (c i).axis) μ ≤
      Measure.euclideanHausdorffMeasure 2) :
    μ K ≤ ENNReal.ofReal (totalArea c) := by
  calc
    μ K ≤ μ (⋃ i, (c i).carrier) :=
      measure_mono (fun z hz => Set.mem_iUnion.mpr (hc z hz))
    _ ≤ ∑ i, μ (c i).carrier := by
      simpa only [tsum_fintype] using
        (measure_iUnion_le (μ := μ) (fun i => (c i).carrier))
    _ ≤ ∑ i, Measure.euclideanHausdorffMeasure 2 (c i).base := by
      apply Finset.sum_le_sum
      intro i _
      have hm : Measurable (projection (c i).axis) := by
        unfold projection
        fun_prop
      rw [quarterGrid_carrier_eq_preimage, ← Measure.map_apply hm (c i).measurable]
      exact hd i _
    _ = ENNReal.ofReal (totalArea c) := by
      unfold totalArea
      rw [ENNReal.ofReal_sum_of_nonneg]
      · exact Finset.sum_congr rfl fun i _ =>
          (ENNReal.ofReal_toReal (c i).finite_area).symm
      · exact fun i _ => ENNReal.toReal_nonneg

-- from e01/library/l01
theorem quarterGrid_tetra_shadow_coordinate_min :
    IsLeast {s : ℝ | ∃ u : Fin 4 → ℝ, (∑ i, u i) = 0 ∧
      (∑ i, (u i)^2) = 1 ∧ s = (∑ i, |u i|) / 2} (Real.sqrt 2 / 2) := by
  constructor
  · have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hn : 0 ≤ Real.sqrt 2 / 2 := by positivity
    refine ⟨![Real.sqrt 2 / 2, -(Real.sqrt 2 / 2), 0, 0], ?_, ?_, ?_⟩
    all_goals
      norm_num [Fin.sum_univ_succ, abs_of_nonneg hn, abs_of_nonneg (Real.sqrt_nonneg 2)] <;>
        nlinarith only [hs]
  · rintro x ⟨u, hzero, hone, rfl⟩
    have hcap (i : Fin 4) : 2 * |u i| ≤ ∑ j, |u j| := by
      have he : ∑ j ∈ Finset.univ.erase i, u j = -u i := by
        linarith only [Finset.sum_erase_add Finset.univ u (Finset.mem_univ i), hzero]
      have ht := norm_sum_le (Finset.univ.erase i) u
      simp only [he, norm_neg, Real.norm_eq_abs] at ht
      linarith only [ht,
        Finset.sum_erase_add Finset.univ (fun j => |u j|) (Finset.mem_univ i)]
    have hsq : 2 * (∑ i, (u i)^2) ≤ (∑ i, |u i|)^2 := by
      calc
        _ = ∑ i, (2 * |u i|) * |u i| := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [mul_assoc, ← sq, sq_abs]
        _ ≤ ∑ i, (∑ j, |u j|) * |u i| :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hcap i) (abs_nonneg _)
        _ = _ := by rw [← Finset.mul_sum, sq]
    rw [hone, mul_one] at hsq
    have hn : 0 ≤ ∑ i, |u i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    have hmin := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq hn] at hmin
    linarith only [hmin]

-- from e01/library/l02
private theorem cut_slice_homothety
    {Q : Set Space} (hQ : Convex ℝ Q) (f g : Space →ₗ[ℝ] ℝ)
    {p x y : Space} (hp : p ∈ Q) (hx : x ∈ Q) (hy : y ∈ Q)
    {H k t W : ℝ} (hH : ∀ z ∈ Q, f z ≤ H)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hk : (1 - t) * f p + t * H ≤ k)
    (hW : ∀ z ∈ Q, f z ≤ k → ∀ z' ∈ Q, f z' ≤ k → g z - g z' ≤ W) :
    t * (g x - g y) ≤ W := by
  let T (z : Space) := (1 - t) • p + t • z
  have hT (z : Space) (hz : z ∈ Q) : T z ∈ Q :=
    hQ hp hz (sub_nonneg.mpr ht') ht (by ring)
  have heval (l : Space →ₗ[ℝ] ℝ) (z : Space) :
      l (T z) = (1 - t) * l p + t * l z := by
    simp [T, smul_eq_mul]
  have hcut (z : Space) (hz : z ∈ Q) : f (T z) ≤ k := by
    rw [heval]
    exact (add_le_add_right (mul_le_mul_of_nonneg_left (hH z hz) ht) _).trans hk
  have h := hW (T x) (hT x hx) (hcut x hx) (T y) (hT y hy) (hcut y hy)
  rw [heval, heval] at h
  linarith only [h]

theorem cut_slice_two_strip_width
    {Q : Set Space} (hQ : Convex ℝ Q) (f g₁ g₂ : Space →ₗ[ℝ] ℝ)
    {p q : Space} (hp : p ∈ Q) (hq : q ∈ Q)
    (hmin : ∀ z ∈ Q, f p ≤ f z) (hmax : ∀ z ∈ Q, f z ≤ f q)
    (hpq : f p < f q) {k w W₁ W₂ : ℝ} (hk₁ : f p ≤ k) (hk₂ : k ≤ f q)
    (hspan₁ : ∃ x ∈ Q, ∃ y ∈ Q, w ≤ g₁ x - g₁ y)
    (hspan₂ : ∃ x ∈ Q, ∃ y ∈ Q, w ≤ g₂ x - g₂ y)
    (hW₁ : ∀ x ∈ Q, f x ≤ k → ∀ y ∈ Q, f y ≤ k → g₁ x - g₁ y ≤ W₁)
    (hW₂ : ∀ x ∈ Q, k ≤ f x → ∀ y ∈ Q, k ≤ f y → g₂ x - g₂ y ≤ W₂) :
    w ≤ W₁ + W₂ := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hspan₁
  obtain ⟨u, hu, v, hv, huv⟩ := hspan₂
  let t := (k - f p) / (f q - f p)
  have hd : 0 < f q - f p := sub_pos.mpr hpq
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hk₁) hd.le
  have ht' : t ≤ 1 := (div_le_one hd).mpr (by linarith)
  have hm : t * (f q - f p) = k - f p := div_mul_cancel₀ _ hd.ne'
  have hleft : t * (g₁ x - g₁ y) ≤ W₁ :=
    cut_slice_homothety hQ f g₁ hp hx hy hmax ht ht' (by linarith only [hm]) hW₁
  have hright : (1 - t) * (g₂ u - g₂ v) ≤ W₂ := by
    apply cut_slice_homothety hQ (-f) g₂ hq hu hv (H := -(f p)) (k := -k)
    · intro z hz
      exact neg_le_neg (hmin z hz)
    · linarith
    · linarith
    · change (1 - (1 - t)) * (-(f q)) + (1 - t) * (-(f p)) ≤ -k
      linarith only [hm]
    · intro z hz hc z' hz' hc'
      exact hW₂ z hz (neg_le_neg_iff.mp hc) z' hz' (neg_le_neg_iff.mp hc')
  linarith only [hleft, hright, mul_le_mul_of_nonneg_left hxy ht,
    mul_le_mul_of_nonneg_left huv (sub_nonneg.mpr ht')]

-- from e01/library/l03
theorem middle_measure_second_moment
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hle : μ ≤ volume)
    (hi : Integrable (fun x : ℝ => x ^ 2) μ) :
    (1 : ℝ) / 12 ≤ (∫ x, x ^ 2 ∂μ) ∧
    ((∫ x, x ^ 2 ∂μ) ≤ 1 / 12 →
      μ = volume.restrict (Icc (-(1 / 2 : ℝ)) (1 / 2))) := by
  let s := Icc (-(1 / 2 : ℝ)) (1 / 2)
  let G := s.indicator (fun x : ℝ => 1 / 4 - x ^ 2)
  have hs : MeasurableSet s := measurableSet_Icc
  have hc : Continuous (fun x : ℝ => 1 / 4 - x ^ 2) :=
    continuous_const.sub (continuous_pow 2)
  have hGi : Integrable G volume :=
    (integrable_indicator_iff hs).2 hc.continuousOn.integrableOn_Icc
  have hGμ : Integrable G μ := hGi.mono_measure hle
  have hGp (x : ℝ) : 0 ≤ G x := by
    by_cases h : x ∈ s
    · have h' : -(1 / 2 : ℝ) ≤ x ∧ x ≤ 1 / 2 := h
      simp only [G, indicator_of_mem h]
      nlinarith [mul_nonneg (sub_nonneg.mpr h'.1) (sub_nonneg.mpr h'.2)]
    · simp [G, h]
  have hGv : (∫ x, G x) = 1 / 6 := by
    change (∫ x : ℝ, s.indicator (fun y : ℝ => 1 / 4 - y ^ 2) x) = _
    rw [integral_indicator hs]
    dsimp only [s]
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2),
      intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        ((continuous_pow 2).intervalIntegrable _ _), intervalIntegral.integral_const, integral_pow]
    norm_num [smul_eq_mul]
  have hGb : (∫ x, G x ∂μ) ≤ 1 / 6 := hGv ▸
    integral_mono_measure hle (Filter.Eventually.of_forall hGp) hGi
  let D := fun x : ℝ => (x ^ 2 - 1 / 4) + G x
  have hDi : Integrable D μ := (hi.sub (integrable_const _)).add hGμ
  have hout (x : ℝ) (h : x ∉ s) : 0 < D x := by
    simp only [D, G, indicator_of_notMem h, add_zero]
    by_cases hl : -(1 / 2 : ℝ) ≤ x
    · have hr : 1 / 2 < x := lt_of_not_ge (fun hr => h ⟨hl, hr⟩)
      nlinarith [sq_nonneg (x - 1 / 2)]
    · have hh := lt_of_not_ge hl
      nlinarith [sq_nonneg (x + 1 / 2)]
  have hDp : ∀ᵐ x ∂μ, 0 ≤ D x := Filter.Eventually.of_forall fun x => by
    by_cases h : x ∈ s
    · simp [D, G, h]
    · exact (hout x h).le
  have hDid : (∫ x, D x ∂μ) = (∫ x, x ^ 2 ∂μ) - 1 / 4 + (∫ x, G x ∂μ) := by
    calc
      _ = (∫ x, x ^ 2 - 1 / 4 ∂μ) + (∫ x, G x ∂μ) :=
        integral_add (hi.sub (integrable_const (1 / 4 : ℝ))) hGμ
      _ = _ := by rw [integral_sub hi (integrable_const _)]; simp
  have hDn := integral_nonneg_of_ae hDp
  constructor
  · linarith
  · intro hm
    have hz : (∫ x, D x ∂μ) = 0 := by linarith
    have hae := (integral_eq_zero_iff_of_nonneg_ae hDp hDi).mp hz
    have hmem : ∀ᵐ x ∂μ, x ∈ s := by
      filter_upwards [hae] with x hx
      by_contra hn
      exact (hout x hn).ne' hx
    apply Measure.eq_of_le_of_measure_univ_eq
    · calc
        μ = μ.restrict s := (Measure.restrict_eq_self_of_ae_mem hmem).symm
        _ ≤ volume.restrict s := Measure.restrict_mono Subset.rfl hle
    · norm_num [Real.volume_Icc]

-- from e02/library/l00
theorem cut_benchmark_exact_ratio :
    (1/144 : ℝ) / (2*(Real.sqrt 2/6+Real.sqrt 26/24)*Real.sqrt 2) =
      (4-Real.sqrt 13)/72 := by
  have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h13 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)
  have h26 : Real.sqrt 26 = Real.sqrt 2 * Real.sqrt 13 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  rw [h26, div_eq_iff (by positivity)]
  linear_combination ((4-Real.sqrt 13)*(4+Real.sqrt 13)/864)*(-h2) + h13/432

-- from e03/library/l00
noncomputable def tileSweep_rectMoment (c e f s : ℝ) : ℝ :=
  (1 - s^2) * (s^2*c + (1+s)^2*e/12 + (1-s)^2*f/12)

theorem tileSweep_second_coefficient {c e f B velocity linear : ℝ}
    (hc : 0 ≤ c) (he : 0 ≤ e) (hf : 0 ≤ f)
    (h : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧
      ∀ s ∈ ({t, -t} : Set ℝ),
        (e+f)/12 + s*linear + s^2*velocity ≤
          tileSweep_rectMoment c e f s + (B+ε)*s^2) :
    velocity ≤ c+B := by
  by_contra! hbad
  let ε := (velocity - (c+B))/2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨t, ht, hboth⟩ := h ε hε
  have hp := hboth t (by simp)
  have hn := hboth (-t) (by simp)
  have hfour : 0 ≤ t^4 * (c + (e+f)/12) := by positivity
  have hstrict : 0 < t^2 * (velocity - (c+B+ε)) := by
    apply mul_pos (by positivity)
    dsimp [ε]
    linarith
  unfold tileSweep_rectMoment at hp hn
  nlinarith only [hp, hn, hfour, hstrict]

-- from e03/library/l01
theorem tileSweep_effective_diameter (c u v : Space) :
    ‖c‖^2 + max (‖u+v‖^2) (‖u-v‖^2) =
      max ((‖c+(u+v)‖^2 + ‖c-(u+v)‖^2)/2)
          ((‖c+(u-v)‖^2 + ‖c-(u-v)‖^2)/2) := by
  have hp (d : Space) : (‖c+d‖^2 + ‖c-d‖^2)/2 = ‖c‖^2 + ‖d‖^2 := by
    rw [norm_add_sq_real, norm_sub_sq_real]
    ring
  rw [hp, hp, add_max]

-- from e03/library/l02
theorem tileSweep_diameter_moment (c u v : Space) (D : ℝ)
    (h : ∀ d ∈ ({u+v, u-v} : Set Space), ‖c+d‖ ≤ D ∧ ‖c-d‖ ≤ D) :
    ‖c‖^2 + max (‖u+v‖^2) (‖u-v‖^2) ≤ D^2 := by
  have hp (d : Space) (hd : d ∈ ({u+v, u-v} : Set Space)) :
      ‖c‖^2 + ‖d‖^2 ≤ D^2 := by
    obtain ⟨h₁,h₂⟩ := h d hd
    have H₁ := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
    have H₂ := pow_le_pow_left₀ (norm_nonneg _) h₂ 2
    rw [norm_add_sq_real] at H₁
    rw [norm_sub_sq_real] at H₂
    linarith
  rcases le_total (‖u+v‖^2) (‖u-v‖^2) with H | H
  · rw [max_eq_right H]
    exact hp _ (by simp)
  · rw [max_eq_left H]
    exact hp _ (by simp)

-- from e03/library/l03
theorem tileSweep_cost_of_second_moment {m : ℕ} (w l : Fin m → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hl : ∀ i, 0 < l i) (hs : ∑ i, w i = 1)
    (hm : ∑ i, w i * (l i)^2 ≤ 1) :
    1 ≤ ∑ i, w i / l i := by
  have hi (i : Fin m) : (3*w i - w i*(l i)^2)/2 ≤ w i / l i := by
    apply (le_div_iff₀ (hl i)).2
    have hpos : 0 ≤ l i + 2 := by linarith [hl i]
    nlinarith only [mul_nonneg (hw i) (mul_nonneg (sq_nonneg (l i-1)) hpos)]
  have H := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hs] at H
  linarith only [H, hm]

-- from e03/library/l04
theorem tileMetric_nine_axis_envelope (x y U V : ℝ)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hU : U ≤ 2) (hV : V ≤ 2)
    (h₁ : x+y+U-V ≤ U+V-x-y) (h₂ : x+y+V-U ≤ U+V-x-y) :
    ∃ a b : ℝ, x ≤ a ∧ a ≤ 1 ∧ y ≤ b ∧ b ≤ 1 ∧
      (U+V-x-y)/4 ≤ 1-(a+b)/4 ∧
      (x+y+U-V)/4 ≤ (a+b)/4 ∧ (x+y+V-U)/4 ≤ (a+b)/4 := by
  by_cases h : U+V-x-y ≤ 2
  · exact ⟨1, 1, hx', le_rfl, hy', le_rfl, by linarith, by linarith, by linarith⟩
  · let S := 4-(U+V-x-y)
    have hS : x+y ≤ S := by dsimp [S]; linarith
    have hS' : S ≤ 2 := by dsimp [S]; linarith
    by_cases H : S-y ≤ 1
    · refine ⟨S-y, y, by linarith, H, le_rfl, hy', ?_, ?_, ?_⟩ <;>
        dsimp [S] <;> linarith
    · refine ⟨1, S-1, hx', le_rfl, by linarith, by linarith, ?_, ?_, ?_⟩ <;>
        dsimp [S] <;> linarith

-- from e03/library/l05
private theorem tileSweep_segment_bound (z x : Space) (r D : ℝ)
    (hr : |r| ≤ 1) (hp : ‖z + x‖ ≤ D) (hm : ‖z - x‖ ≤ D) :
    ‖z + r • x‖ ≤ D := by
  obtain ⟨hl, hh⟩ := abs_le.mp hr
  have ha : 0 ≤ (1+r)/2 := by linarith
  have hb : 0 ≤ (1-r)/2 := by linarith
  calc
    ‖z + r • x‖ =
        ‖((1+r)/2) • (z+x) + ((1-r)/2) • (z-x)‖ := by
          congr 1
          module
    _ ≤ ‖((1+r)/2) • (z+x)‖ + ‖((1-r)/2) • (z-x)‖ := norm_add_le _ _
    _ = ((1+r)/2)*‖z+x‖ + ((1-r)/2)*‖z-x‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ ((1+r)/2)*D + ((1-r)/2)*D :=
          add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hm hb)
    _ = D := by ring

theorem tileSweep_cube_bound (c u v : Space) (D s a b : ℝ)
    (h : ∀ i ∈ ({1,-1} : Set ℝ), ∀ j ∈ ({1,-1} : Set ℝ),
      ∀ k ∈ ({1,-1} : Set ℝ), ‖i • c + j • u + k • v‖ ≤ D)
    (hs : |s| ≤ 1) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    ‖s • c + a • u + b • v‖ ≤ D := by
  have H (i : ℝ) (hi : i ∈ ({1,-1} : Set ℝ)) (j : ℝ)
      (hj : j ∈ ({1,-1} : Set ℝ)) : ‖i • c + j • u + b • v‖ ≤ D := by
    apply tileSweep_segment_bound _ _ _ _ hb
    · simpa using h i hi j hj 1 (by simp)
    · simpa [sub_eq_add_neg] using h i hi j hj (-1) (by simp)
  have J (i : ℝ) (hi : i ∈ ({1,-1} : Set ℝ)) :
      ‖i • c + a • u + b • v‖ ≤ D := by
    rw [add_right_comm]
    apply tileSweep_segment_bound _ _ _ _ ha
    · simpa [add_right_comm] using H i hi 1 (by simp)
    · simpa [sub_eq_add_neg, add_right_comm] using H i hi (-1) (by simp)
  rw [add_assoc, add_comm (s • c)]
  apply tileSweep_segment_bound _ _ _ _ hs
  · simpa [add_comm, add_left_comm, add_assoc] using J 1 (by simp)
  · simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using J (-1) (by simp)

theorem tileSweep_four_edges_and_one_velocity (c u v : Space) (D s a b : ℝ)
    (h : ∀ i ∈ ({1,-1} : Set ℝ), ∀ j ∈ ({1,-1} : Set ℝ),
      ∀ k ∈ ({1,-1} : Set ℝ), ‖i • c + j • u + k • v‖ ≤ D)
    (hn : 0 < max |s| (max |a| |b|)) :
    ‖s • c + a • u + b • v‖ ≤ D * max |s| (max |a| |b|) := by
  let M := max |s| (max |a| |b|)
  have hp : 0 < M := hn
  have frac (x : ℝ) (hx : |x| ≤ M) : |x/M| ≤ 1 := by
    rw [abs_div, abs_of_pos hp]
    exact (div_le_one hp).2 hx
  have H := tileSweep_cube_bound c u v D (s/M) (a/M) (b/M) h
    (frac s (le_max_left _ _))
    (frac a ((le_max_left _ _).trans (le_max_right _ _)))
    (frac b ((le_max_right _ _).trans (le_max_right _ _)))
  have he (x : ℝ) : M*(x/M) = x := by field_simp
  calc
    ‖s • c + a • u + b • v‖ =
        ‖M • ((s/M) • c + (a/M) • u + (b/M) • v)‖ := by
          simp only [smul_add, smul_smul, he]
    _ = M * ‖(s/M) • c + (a/M) • u + (b/M) • v‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp]
    _ ≤ M * D := mul_le_mul_of_nonneg_left H hp.le
    _ = D * max |s| (max |a| |b|) := mul_comm _ _

-- from e04/library/l00
private theorem edgeMoment_even_inner (s a b c : ℝ) :
    (∫ x : ℝ in (-(1-s)/2)..((1-s)/2), a+b*x^2+c*x^4) =
      a*(1-s)+b*(1-s)^3/12+c*(1-s)^5/80 := by
  simp (disch := apply Continuous.intervalIntegrable <;> fun_prop) only
    [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
     intervalIntegral.integral_const, smul_eq_mul, integral_pow] <;> norm_num <;> ring

private theorem edgeMoment_unit_five (a b c d e f : ℝ) :
    (∫ s : ℝ in 0..1, a+b*s^1+c*s^2+d*s^3+e*s^4+f*s^5) =
      a+b/2+c/3+d/4+e/5+f/6 := by
  simp (disch := apply Continuous.intervalIntegrable <;> fun_prop) only
    [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
     intervalIntegral.integral_const, smul_eq_mul, integral_pow] <;> norm_num <;> ring

theorem edgeMoment_visible_integral :
    2 * (∫ s : ℝ in 0..1, ∫ x : ℝ in (-(1-s)/2)..((1-s)/2),
      (s^2-1/2)*(s^2-x^2)) = 1/720 := by
  have h (s : ℝ) :
      (∫ x : ℝ in (-(1-s)/2)..((1-s)/2), (s^2-1/2)*(s^2-x^2)) =
        1/24+(-1/8)*s^1+(-11/24)*s^2+(17/24)*s^3+(3/4)*s^4+(-11/12)*s^5 := by
    calc
      _ = (∫ x : ℝ in (-(1-s)/2)..((1-s)/2),
          (s^4-s^2/2)+(1/2-s^2)*x^2+0*x^4) := by
        apply intervalIntegral.integral_congr
        intro x hx
        ring
      _ = _ := by rw [edgeMoment_even_inner]; ring
  simp_rw [h]
  rw [edgeMoment_unit_five] <;> norm_num

theorem edgeMoment_curvature_integral :
    2 * (∫ s : ℝ in 0..1, ∫ x : ℝ in (-(1-s)/2)..((1-s)/2),
      (s^2+8*x^2-1/2)*((s^2+2*x^2)/4)) = 13/1440 := by
  have h (s : ℝ) :
      (∫ x : ℝ in (-(1-s)/2)..((1-s)/2), (s^2+8*x^2-1/2)*((s^2+2*x^2)/4)) =
        7/240+(-45/240)*s^1+(125/240)*s^2+(-235/240)*s^3+(270/240)*s^4+(-122/240)*s^5 := by
    calc
      _ = (∫ x : ℝ in (-(1-s)/2)..((1-s)/2),
          (s^4-s^2/2)/4+((10*s^2-1)/4)*x^2+4*x^4) := by
        apply intervalIntegral.integral_congr
        intro x hx
        ring
      _ = _ := by rw [edgeMoment_even_inner]; ring
  simp_rw [h]
  rw [edgeMoment_unit_five] <;> norm_num

theorem edgeMoment_curvature_cap {H γ : ℝ}
    (hcycle : H = 2 * (∫ s : ℝ in 0..1, ∫ x : ℝ in (-(1-s)/2)..((1-s)/2),
      (s^2-1/2)*(s^2-x^2)))
    (htest : H + γ * (2 * (∫ s : ℝ in 0..1, ∫ x : ℝ in (-(1-s)/2)..((1-s)/2),
      (s^2+8*x^2-1/2)*((s^2+2*x^2)/4))) ≤ 0) : γ ≤ -(2/13) := by
  rw [edgeMoment_visible_integral] at hcycle
  rw [edgeMoment_curvature_integral, hcycle] at htest
  linarith only [htest]

-- from e04/library/l01
private theorem edgeMoment_inverse_jacobian {r : ℝ} (hr : 0 ≤ r) (_hr' : r ≤ 1) :
    (Real.sqrt (1+r))⁻¹ ≤ 1-r/2+r^2/2 := by
  have hp : 0 < 1+r := by linarith
  have hq : 0 < Real.sqrt (1+r) := Real.sqrt_pos.2 hp
  have he : (Real.sqrt (1+r))⁻¹ = Real.sqrt (1+r)/(1+r) := by
    apply (eq_div_iff hp.ne').2
    calc
      _ = (Real.sqrt (1+r))⁻¹ * (Real.sqrt (1+r) * Real.sqrt (1+r)) := by
        rw [Real.mul_self_sqrt hp.le]
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hq.ne', one_mul]
  rw [he, div_le_iff₀ hp]
  nlinarith only [sq_nonneg (Real.sqrt (1+r)-1), Real.sq_sqrt hp.le, pow_nonneg hr 3]

theorem edgeMoment_strict_fractional_budget :
    let ε : ℝ := 1/4032
    1 + 8*ε^2*(28*ε-1/720) +
      (8/360)*(2*((Real.sqrt (1+3*ε^2/4))⁻¹-1) +
               5*((Real.sqrt (1+ε^2))⁻¹-1)) ≤ 1-1/600000000 := by
  dsimp only
  have h₁ := edgeMoment_inverse_jacobian (r := 3*(1/4032 : ℝ)^2/4)
    (by norm_num) (by norm_num)
  have h₂ := edgeMoment_inverse_jacobian (r := (1/4032 : ℝ)^2)
    (by norm_num) (by norm_num)
  ring_nf at h₁ h₂ ⊢
  linarith only [h₁,h₂]

abbrev CutPlane := Fin 2 → ℝ

noncomputable def cutMatrix (a b c d : ℝ) : CutPlane →ₗ[ℝ] CutPlane :=
  Matrix.toLin' !![a, b; c, d]

theorem cutMatrix_det (a b c d : ℝ) :
    LinearMap.det (cutMatrix a b c d) = a*d-b*c := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; c, d]
  change LinearMap.det (Matrix.toLin' M) = _
  calc
    _ = M.det := by simp
    _ = _ := by simp [M, Matrix.det_fin_two]

theorem cutMatrix_apply (a b c d : ℝ) (w : CutPlane) :
    cutMatrix a b c d w = ![a*w 0+b*w 1, c*w 0+d*w 1] := by
  ext i
  fin_cases i <;> simp [cutMatrix, Matrix.toLin'_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_succ]

noncomputable def cutSheet (k h : ℝ) : Set CutPlane :=
  {w | |w 1| ≤ k+w 0 ∧ |h*w 0-w 1| ≤ k-w 0}

theorem cutSheet_budget {k h : ℝ} {m : ℕ} (p q : Fin m → ℝ)
    (X Y : Set CutPlane) (T : Fin m → Set CutPlane)
    (hn : ∀ i, p i + q i - h ≠ 0)
    (hc : ∀ z x y : ℝ, |x| ≤ k+z → |y| ≤ k-z →
      ![z,x] ∈ X ∨ ![z,y] ∈ Y ∨ ∃ i, ![x-p i*z,y-q i*z] ∈ T i) :
    volume (cutSheet k h) ≤ volume X + volume Y +
      ∑ i, ENNReal.ofReal |(p i + q i - h)⁻¹| * volume (T i) := by
  let G := cutMatrix 1 0 h (-1)
  let L (i : Fin m) := cutMatrix (-(p i)) 1 (h-q i) (-1)
  have hg : LinearMap.det G = -1 := by simp [G, cutMatrix_det]
  have hl (i : Fin m) : LinearMap.det (L i) = p i + q i - h := by
    simp only [L, cutMatrix_det]
    ring
  have hs : cutSheet k h ⊆ (X ∪ G ⁻¹' Y) ∪ ⋃ i, L i ⁻¹' T i := by
    intro w hw
    obtain ⟨hx,hy⟩ := hw
    rcases hc (w 0) (w 1) (h*w 0-w 1) hx hy with H | H | ⟨i,H⟩
    · left; left
      have he : ![w 0,w 1] = w := by ext j; fin_cases j <;> rfl
      rwa [he] at H
    · left; right
      change G w ∈ Y
      simpa [G,cutMatrix_apply,sub_eq_add_neg] using H
    · right
      apply Set.mem_iUnion.mpr
      refine ⟨i, ?_⟩
      change L i w ∈ T i
      rw [show L i w = ![w 1-p i*w 0,h*w 0-w 1-q i*w 0] by
        rw [show L i = cutMatrix (-(p i)) 1 (h-q i) (-1) from rfl, cutMatrix_apply]
        congr 1 <;> ring]
      exact H
  have hG : volume (G ⁻¹' Y) = volume Y := by
    rw [Measure.addHaar_preimage_linearMap volume (hg ▸ (by norm_num : (-1:ℝ) ≠ 0)), hg]
    simp
  have hL (i : Fin m) : volume (L i ⁻¹' T i) =
      ENNReal.ofReal |(p i + q i - h)⁻¹| * volume (T i) := by
    rw [Measure.addHaar_preimage_linearMap volume ((hl i) ▸ hn i), hl]
  calc
    _ ≤ _ := measure_mono hs
    _ ≤ volume (X ∪ G ⁻¹' Y) + volume (⋃ i, L i ⁻¹' T i) := measure_union_le _ _
    _ ≤ (volume X + volume (G ⁻¹' Y)) + ∑ i, volume (L i ⁻¹' T i) := by
      exact add_le_add (measure_union_le _ _)
        (by simpa only [tsum_fintype] using
          (measure_iUnion_le (μ := volume) (fun i => L i ⁻¹' T i)))
    _ = _ := by simp only [hG,hL]

theorem cutSheet_volume {k h : ℝ} (hk : 0 ≤ k) (hh : |h| ≤ 2) :
    volume (cutSheet k h) = ENNReal.ofReal (2*k^2) := by
  let D : Set CutPlane := {w | |w 1| ≤ k+w 0 ∧ |w 1| ≤ k-w 0}
  let H : Set CutPlane := {w | 0 ≤ w 0}
  let G := cutMatrix 1 0 (-h) 1
  have G₀ (w : CutPlane) : G w 0 = w 0 := by simp [G, cutMatrix_apply]
  have G₁ (w : CutPlane) : G w 1 = w 1 - h*w 0 := by
    simp [G,cutMatrix_apply]; ring
  have hdet : LinearMap.det G = 1 := by simp [G,cutMatrix_det]
  have hpos (x z : ℝ) (hz : 0 ≤ z) (hu : |h*z-x| ≤ k-z) : |x| ≤ k+z := by
    have Hx : |x| ≤ |h*z| + |h*z-x| := by
      calc
        |x| = |h*z-(h*z-x)| := by rw [sub_sub_cancel]
        _ ≤ _ := abs_sub _ _
    rw [abs_mul, abs_of_nonneg hz] at Hx
    linarith only [Hx,hu,mul_le_mul_of_nonneg_right hh hz]
  have hneg (x z : ℝ) (hz : z ≤ 0) (hu : |x| ≤ k+z) : |h*z-x| ≤ k-z := by
    have Hx := abs_sub (h*z) x
    rw [abs_mul,abs_of_nonpos hz] at Hx
    linarith only [Hx,hu,mul_le_mul_of_nonneg_right hh (neg_nonneg.mpr hz)]
  have he₁ : cutSheet k h ∩ H = G ⁻¹' (D ∩ H) := by
    ext w
    change ((|w 1| ≤ k+w 0 ∧ |h*w 0-w 1| ≤ k-w 0) ∧ 0 ≤ w 0) ↔
      ((|G w 1| ≤ k+G w 0 ∧ |G w 1| ≤ k-G w 0) ∧ 0 ≤ G w 0)
    rw [G₀,G₁,abs_sub_comm (w 1) (h*w 0)]
    constructor
    · rintro ⟨⟨_,hu⟩,hz⟩
      exact ⟨⟨by linarith,hu⟩,hz⟩
    · rintro ⟨⟨_,hu⟩,hz⟩
      exact ⟨⟨hpos _ _ hz hu,hu⟩,hz⟩
  have he₂ : cutSheet k h \ H = D \ H := by
    ext w
    change ((|w 1| ≤ k+w 0 ∧ |h*w 0-w 1| ≤ k-w 0) ∧ ¬0 ≤ w 0) ↔
      ((|w 1| ≤ k+w 0 ∧ |w 1| ≤ k-w 0) ∧ ¬0 ≤ w 0)
    constructor
    · rintro ⟨⟨hu,_⟩,hz⟩
      exact ⟨⟨hu, by linarith⟩,hz⟩
    · rintro ⟨⟨hu,_⟩,hz⟩
      exact ⟨⟨hu,hneg _ _ (le_of_not_ge hz) hu⟩,hz⟩
  have hmH : MeasurableSet H := (isClosed_le continuous_const (continuous_apply 0)).measurableSet
  have he : volume (cutSheet k h) = volume D := by
    rw [← measure_inter_add_sdiff (cutSheet k h) hmH, he₁, he₂,
      Measure.addHaar_preimage_linearMap volume (show LinearMap.det G ≠ 0 by rw [hdet]; norm_num),
      hdet]
    simpa using (measure_inter_add_sdiff (μ := volume) D hmH)
  let M := cutMatrix 1 1 1 (-1)
  let Q : Set CutPlane := univ.pi (fun _ => Icc (-k) k)
  have heD : D = M ⁻¹' Q := by
    ext w
    change (|w 1| ≤ k+w 0 ∧ |w 1| ≤ k-w 0) ↔
      ∀ i ∈ (univ : Set (Fin 2)), M w i ∈ Icc (-k) k
    simp only [abs_le]
    constructor
    · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ i _
      fin_cases i <;> simp [M, cutMatrix_apply, Set.mem_Icc] <;> constructor <;> linarith
    · intro hw
      have ha := hw 0 (mem_univ _)
      have hb := hw 1 (mem_univ _)
      simp [M,cutMatrix_apply,Set.mem_Icc] at ha hb
      obtain ⟨a,b⟩ := ha
      obtain ⟨c,d⟩ := hb
      exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  have hM : LinearMap.det M = -2 := by norm_num [M,cutMatrix_det]
  have hQ : volume Q = ENNReal.ofReal (2*k) * ENNReal.ofReal (2*k) := by
    rw [volume_pi, Measure.pi_pi]
    simp [Real.volume_Icc,two_mul,pow_two]
  rw [he, heD, Measure.addHaar_preimage_linearMap volume
    (show LinearMap.det M ≠ 0 by rw [hM]; norm_num), hM, hQ,
    ← ENNReal.ofReal_mul (show 0 ≤ 2*k by positivity),
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  norm_num <;> ring

private theorem cutSheet_average {m : ℕ} (S A : ENNReal)
    (v f g c : Fin m → ENNReal)
    (hf : S ≤ A + ∑ i, f i * v i) (hg : S ≤ A + ∑ i, g i * v i)
    (hc : ∀ i, ENNReal.ofReal (1/2) * f i + ENNReal.ofReal (1/2) * g i ≤ c i) :
    S ≤ A + ∑ i, c i * v i := by
  let a := ENNReal.ofReal (1/2)
  have ha : a+a=1 := by
    dsimp [a]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have halve (x : ENNReal) : a*x+a*x=x := by rw [← add_mul,ha,one_mul]
  calc
    S = a*S+a*S := (halve _).symm
    _ ≤ a*(A+∑ i, f i*v i) + a*(A+∑ i, g i*v i) := by
      apply add_le_add
      · gcongr <;> exact hf
      · gcongr <;> exact hg
    _ = A + ∑ i, (a*f i+a*g i)*v i := by
      simp only [mul_add,Finset.mul_sum,← mul_assoc]
      rw [add_add_add_comm,halve,← Finset.sum_add_distrib]
      simp only [add_mul]
    _ ≤ _ := by
      apply add_le_add_left
      apply Finset.sum_le_sum
      intro i _
      gcongr <;> exact hc i

theorem cutSheet_two_sheet_price {k h : ℝ} {m : ℕ} (hk : 0 ≤ k) (hh : |h| ≤ 2)
    (p q : Fin m → ℝ) (X Y : Set CutPlane) (T : Fin m → Set CutPlane)
    (hn : ∀ i, p i + q i - h ≠ 0 ∧ p i + q i + h ≠ 0)
    (hp : ∀ i, (1/2)*|(p i+q i-h)⁻¹| + (1/2)*|(p i+q i+h)⁻¹| ≤
      (Real.sqrt (2+(p i)^2+(q i)^2))⁻¹)
    (hc : ∀ z x y : ℝ, |x| ≤ k+z → |y| ≤ k-z →
      ![z,x] ∈ X ∨ ![z,y] ∈ Y ∨ ∃ i, ![x-p i*z,y-q i*z] ∈ T i) :
    ENNReal.ofReal (2*k^2) ≤ volume X + volume Y +
      ∑ i, ENNReal.ofReal (Real.sqrt (2+(p i)^2+(q i)^2))⁻¹ * volume (T i) := by
  have H := cutSheet_budget (h := h) p q X Y T (fun i => (hn i).1) hc
  have J := cutSheet_budget (h := -h) p q X Y T
    (fun i => by simpa only [sub_neg_eq_add] using (hn i).2) hc
  rw [cutSheet_volume hk hh] at H
  rw [cutSheet_volume hk (by simpa only [abs_neg] using hh : |-h| ≤ 2)] at J
  simp only [sub_neg_eq_add] at J
  apply cutSheet_average _ _ _ _ _ _ H J
  intro i
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1/2),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1/2),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (hp i)

private theorem cutSheet_price_test {a b R : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hr : 0 < R)
    (hc : (|a|+|b|)^2 * R ≤ (2*|a|*|b|)^2) :
    (1/2)*|a⁻¹| + (1/2)*|b⁻¹| ≤ (Real.sqrt R)⁻¹ := by
  have H : ((|a|+|b|)*Real.sqrt R)^2 ≤ (2*|a|*|b|)^2 := by
    rw [mul_pow, Real.sq_sqrt hr.le]
    exact hc
  have ht := Real.sqrt_le_sqrt H
  rw [Real.sqrt_sq (show 0 ≤ (|a|+|b|)*Real.sqrt R by positivity),
      Real.sqrt_sq (show 0 ≤ 2*|a|*|b| by positivity)] at ht
  have he (A B : ℝ) (hA : A ≠ 0) (hB : B ≠ 0) :
      (1/2)*A⁻¹ + (1/2)*B⁻¹ = ((A+B)/2)/(A*B) := by
    field_simp [hA,hB] <;> ring
  have ha' := abs_pos.mpr ha
  have hb' := abs_pos.mpr hb
  rw [abs_inv,abs_inv,he _ _ ha'.ne' hb'.ne', ← one_div (Real.sqrt R)]
  apply (div_le_div_iff₀ (mul_pos ha' hb') (Real.sqrt_pos.mpr hr)).2
  linarith only [ht]

theorem cutSheet_diagonal_band (t : ℝ) (ht : |t| ≤ 1/3 ∨ 2 ≤ |t|) :
    (t+t-7/4 ≠ 0 ∧ t+t+7/4 ≠ 0) ∧
    (1/2)*|(t+t-7/4)⁻¹| + (1/2)*|(t+t+7/4)⁻¹| ≤ (Real.sqrt (2+t^2+t^2))⁻¹ := by
  rcases ht with ht | ht
  · obtain ⟨hl,hu⟩ := abs_le.mp ht
    have H : t^2 ≤ 1/9 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]
    have ha : t+t-7/4 < 0 := by linarith
    have hb : 0 < t+t+7/4 := by linarith
    refine ⟨⟨ha.ne,hb.ne'⟩, cutSheet_price_test ha.ne hb.ne' (by positivity) ?_⟩
    rw [abs_of_neg ha, abs_of_pos hb]
    nlinarith only [H,sq_nonneg (t^2-1/9)]
  · have H : 4 ≤ t^2 := by nlinarith only [ht,sq_nonneg (|t|-2),sq_abs t]
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h] at ht
      have ha : 0 < t+t-7/4 := by linarith
      have hb : 0 < t+t+7/4 := by linarith
      refine ⟨⟨ha.ne',hb.ne'⟩, cutSheet_price_test ha.ne' hb.ne' (by positivity) ?_⟩
      rw [abs_of_pos ha, abs_of_pos hb]
      nlinarith only [H,sq_nonneg (t^2-4)]
    · rw [abs_of_nonpos h] at ht
      have ha : t+t-7/4 < 0 := by linarith
      have hb : t+t+7/4 < 0 := by linarith
      refine ⟨⟨ha.ne,hb.ne⟩, cutSheet_price_test ha.ne hb.ne (by positivity) ?_⟩
      rw [abs_of_neg ha, abs_of_neg hb]
      nlinarith only [H,sq_nonneg (t^2-4)]

theorem cutSheet_diagonal_menu {k : ℝ} {m : ℕ} (hk : 0 ≤ k)
    (t : Fin m → ℝ) (hv : ∀ i, |t i| ≤ 1/3 ∨ 2 ≤ |t i|)
    (X Y : Set CutPlane) (T : Fin m → Set CutPlane)
    (hc : ∀ z x y : ℝ, |x| ≤ k+z → |y| ≤ k-z →
      ![z,x] ∈ X ∨ ![z,y] ∈ Y ∨ ∃ i, ![x-t i*z,y-t i*z] ∈ T i) :
    ENNReal.ofReal (2*k^2) ≤ volume X + volume Y +
      ∑ i, ENNReal.ofReal (Real.sqrt (2+(t i)^2+(t i)^2))⁻¹ * volume (T i) :=
  cutSheet_two_sheet_price hk (h := 7/4) (by norm_num) t t X Y T
    (fun i => (cutSheet_diagonal_band _ (hv i)).1)
    (fun i => (cutSheet_diagonal_band _ (hv i)).2) hc



end Problem

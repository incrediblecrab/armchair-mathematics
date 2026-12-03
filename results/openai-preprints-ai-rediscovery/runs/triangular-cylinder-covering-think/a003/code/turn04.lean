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

-- library carried over from triangular-cylinder-covering-v3-r1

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

-- from e05/library/l00
theorem threeAxis_box_spectral_certificate
    (a b c : ℝ) (hc : 0 < c) (hbc : c ≤ b) (hab : b ≤ a)
    (hs : a + b + c = 3) :
    let f := fun t : ℝ => (3 - t) / 2
    0 < f a ∧
    max (a * f a) (max (b * f b) (c * f c)) = a * f a ∧
    (f a * f b * f c) / (a * f a) = (3 + b*c/a)/4 ∧
    3/4 ≤ (f a * f b * f c) / (a * f a) := by
  dsimp only
  have hb : 0 < b := hc.trans_le hbc
  have ha : 0 < a := hb.trans_le hab
  have hfa : 0 < (3-a)/2 := by linarith
  have hab' : b*((3-b)/2) ≤ a*((3-a)/2) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hab) hc.le,
      mul_eq_zero_of_left (sub_eq_zero.mpr hs) (a-b)]
  have hac' : c*((3-c)/2) ≤ a*((3-a)/2) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr (hbc.trans hab)) hb.le,
      mul_eq_zero_of_left (sub_eq_zero.mpr hs) (a-c)]
  have he : (3-a)/2*((3-b)/2)*((3-c)/2)/(a*((3-a)/2)) =
      (3+b*c/a)/4 := by
    have hc' : c = 3-(a+b) := by linarith
    apply (div_eq_iff (mul_pos ha hfa).ne').2
    rw [hc']
    field_simp <;> ring
  refine ⟨hfa, max_eq_left (max_le hab' hac'), he, ?_⟩
  rw [he]
  linarith only [div_nonneg (mul_nonneg hb.le hc.le) ha.le]

-- from e05/library/l01
theorem threeAxis_polar_vertex_min
    (U : Space →ₗ[ℝ] Space) (h : Space → ℝ) (V : Set Space) (p : Space)
    (hV : convexHull ℝ V = {x | h x ≤ 1})
    (hom : ∀ (t : ℝ) (x : Space), 0 ≤ t → h (t • x) = t * h x)
    (pos : ∀ x : Space, x ≠ 0 → 0 < h x)
    (hp : p ∈ V) (hD : 0 < ‖U p‖)
    (hmax : ∀ x ∈ V, ‖U x‖ ≤ ‖U p‖) :
    IsLeast {s : ℝ | ∃ x : Space, ‖U x‖ = 1 ∧ s = h x} (1 / ‖U p‖) := by
  have hc : Convex ℝ {x : Space | ‖U x‖ ≤ ‖U p‖} := by
    intro x hx y hy a b ha hb hab
    change ‖U (a • x + b • y)‖ ≤ ‖U p‖
    rw [map_add, map_smul, map_smul]
    calc
      _ ≤ ‖a • U x‖ + ‖b • U y‖ := norm_add_le _ _
      _ = a * ‖U x‖ + b * ‖U y‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * ‖U p‖ + b * ‖U p‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = _ := by rw [← add_mul, hab, one_mul]
  have hbound := convexHull_min (t := {x : Space | ‖U x‖ ≤ ‖U p‖}) hmax hc
  rw [hV] at hbound
  have hlo (x : Space) (hx : ‖U x‖ = 1) : 1 / ‖U p‖ ≤ h x := by
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    have hh := pos x hx0
    have hm : h ((h x)⁻¹ • x) ≤ 1 := by
      rw [hom _ _ (inv_pos.mpr hh).le, inv_mul_cancel₀ hh.ne']
    have H : ‖U ((h x)⁻¹ • x)‖ ≤ ‖U p‖ := hbound hm
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh),
      hx, mul_one, ← one_div] at H
    exact (div_le_iff₀ hD).2 (by simpa [mul_comm] using (div_le_iff₀ hh).1 H)
  constructor
  · have hpu : h p ≤ 1 := by
      have hh := subset_convexHull ℝ V hp
      rwa [hV] at hh
    have hn : ‖U ((‖U p‖)⁻¹ • p)‖ = 1 := by
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hD),
        inv_mul_cancel₀ hD.ne']
    refine ⟨_, hn, le_antisymm (hlo _ hn) ?_⟩
    rw [hom _ _ (inv_pos.mpr hD).le, one_div]
    simpa using mul_le_mul_of_nonneg_left hpu (inv_pos.mpr hD).le
  · rintro s ⟨x, hx, rfl⟩
    exact hlo x hx

-- from e05/library/l02
open scoped ENNReal

theorem threeAxis_offset_count (n : ℕ) (A B C : Fin n → Fin n → ℕ)
    (L : Fin n → Fin n → Fin n → ℕ)
    (h : ∀ i j k, L i j k ≤ A i j + B j k + C i k) :
    (∑ i, ∑ j, ∑ k, L i j k) ≤
      n * ((∑ i, ∑ j, A i j) + (∑ j, ∑ k, B j k) + (∑ i, ∑ k, C i k)) := by
  have H := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      Finset.sum_le_sum (s := Finset.univ) fun k _ => h i j k
  simpa [Finset.sum_add_distrib, ← Finset.mul_sum, Nat.mul_add] using H

theorem threeAxis_blowup_lower (n K : ℕ) (hn : 0 < n)
    (A B C : Fin n → Fin n → ℕ)
    (h : ∀ i j k, K ≤ A i j + B j k + C i k) :
    n^2*K ≤ (∑ i, ∑ j, A i j) + (∑ j, ∑ k, B j k) + (∑ i, ∑ k, C i k) := by
  have H := threeAxis_offset_count n A B C (fun _ _ _ => K) h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at H
  by_contra! hbad
  have Hbad := Nat.mul_lt_mul_of_pos_left hbad hn
  nlinarith only [H, Hbad]

-- from e05/library/l03
theorem threeAxis_round_in_body {Q : Set (Fin 3 → ℝ)} (hQ : Convex ℝ Q)
    {r t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hr : ∀ e : Fin 3 → ℝ, (∀ i, |e i| ≤ r) → e ∈ Q)
    {x y : Fin 3 → ℝ} (hx : x ∈ Q)
    (hy : ∀ i, |y i - (1-t)*x i| ≤ t*r) : y ∈ Q := by
  let e : Fin 3 → ℝ := fun i => (y i - (1-t)*x i)/t
  have he : e ∈ Q := hr e fun i => by
    dsimp [e]
    rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]
    simpa only [mul_comm r t] using hy i
  have hm := hQ hx he (sub_nonneg.mpr ht') ht.le (show 1-t+t=1 by ring)
  have heq : (1-t) • x + t • e = y := by
    funext i
    change (1-t)*x i + t*((y i-(1-t)*x i)/t) = y i
    field_simp <;> ring
  rwa [heq] at hm

-- from e05/library/l05
open scoped ENNReal

theorem threeAxis_offset_integral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A B C : Ω → Ω → ℝ≥0∞) (L : ℝ≥0∞)
    (hA : Measurable (Function.uncurry A)) (hB : Measurable (Function.uncurry B))
    (h : ∀ x y z, L ≤ A x y + B y z + C x z) :
    L ≤ (∫⁻ x, ∫⁻ y, A x y ∂μ ∂μ) + (∫⁻ y, ∫⁻ z, B y z ∂μ ∂μ) +
      (∫⁻ x, ∫⁻ z, C x z ∂μ ∂μ) := by
  have hAx (x : Ω) : Measurable (A x) :=
    hA.comp (measurable_const.prodMk measurable_id)
  have hBy (y : Ω) : Measurable (B y) :=
    hB.comp (measurable_const.prodMk measurable_id)
  have h₁ (x y : Ω) : L ≤ A x y + (∫⁻ z, B y z ∂μ) + (∫⁻ z, C x z ∂μ) := by
    have hm : Measurable (fun z : Ω => A x y + B y z) :=
      measurable_const.add (hBy y)
    calc
      L = ∫⁻ _ : Ω, L ∂μ := by simp
      _ ≤ ∫⁻ z, A x y + B y z + C x z ∂μ := lintegral_mono (h x y)
      _ = _ := by
        rw [lintegral_add_left hm, lintegral_add_left
          (show Measurable (fun _ : Ω => A x y) from measurable_const)]
        simp
  have h₂ (x : Ω) : L ≤ (∫⁻ y, A x y ∂μ) + (∫⁻ y, ∫⁻ z, B y z ∂μ ∂μ) +
      (∫⁻ z, C x z ∂μ) := by
    calc
      L = ∫⁻ _ : Ω, L ∂μ := by simp
      _ ≤ ∫⁻ y, A x y + (∫⁻ z, B y z ∂μ) + (∫⁻ z, C x z ∂μ) ∂μ :=
        lintegral_mono (h₁ x)
      _ = _ := by
        rw [lintegral_add_right _ measurable_const, lintegral_add_left (hAx x)]
        simp
  have hm : Measurable (fun x => ∫⁻ y, A x y ∂μ) := hA.lintegral_prod_right'
  have hm' : Measurable (fun x : Ω => (∫⁻ y, A x y ∂μ) +
      (∫⁻ y, ∫⁻ z, B y z ∂μ ∂μ)) := hm.add measurable_const
  calc
    L = ∫⁻ _ : Ω, L ∂μ := by simp
    _ ≤ ∫⁻ x, (∫⁻ y, A x y ∂μ) + (∫⁻ y, ∫⁻ z, B y z ∂μ ∂μ) +
        (∫⁻ z, C x z ∂μ) ∂μ := lintegral_mono h₂
    _ = _ := by
      rw [lintegral_add_left hm', lintegral_add_left hm]
      simp

theorem threeAxis_finite_menu_rounding
    {Ω α β γ : Type*} [MeasurableSpace Ω] [Nonempty Ω]
    [Fintype α] [Fintype β] [Fintype γ]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → Ω → α) (B : Ω → Ω → β) (C : Ω → Ω → γ)
    (a : α → ℝ≥0∞) (b : β → ℝ≥0∞) (c : γ → ℝ≥0∞)
    (ha : Measurable (fun p : Ω × Ω => a (A p.1 p.2)))
    (hb : Measurable (fun p : Ω × Ω => b (B p.1 p.2))) :
    ∃ x y z : Ω, a (A x y) + b (B y z) + c (C x z) ≤
      (∫⁻ u, ∫⁻ v, a (A u v) ∂μ ∂μ) + (∫⁻ v, ∫⁻ w, b (B v w) ∂μ ∂μ) +
      (∫⁻ u, ∫⁻ w, c (C u w) ∂μ ∂μ) := by
  classical
  let R (d : α × β × γ) : Prop := ∃ x y z : Ω, (A x y, B y z, C x z) = d
  let s := Finset.univ.filter R
  let price (d : α × β × γ) := a d.1 + b d.2.1 + c d.2.2
  have hmem (x y z : Ω) : (A x y, B y z, C x z) ∈ s :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, y, z, rfl⟩⟩
  obtain ⟨o⟩ := ‹Nonempty Ω›
  obtain ⟨d, hd, hmin⟩ := Finset.exists_min_image s price ⟨_, hmem o o o⟩
  have hdR : R d := (Finset.mem_filter.mp hd).2
  obtain ⟨x, y, z, he⟩ := hdR
  refine ⟨x, y, z, threeAxis_offset_integral μ
    (fun u v => a (A u v)) (fun v w => b (B v w)) (fun u w => c (C u w))
    _ ha hb ?_⟩
  intro u v w
  have H := hmin _ (hmem u v w)
  rw [← he] at H
  exact H

-- from e06/library/l00
theorem twoBand_diamond_price (a b p q : ℝ) (hc : |a| + |b| = 1)
    (hside : 2*(a*p + b*q) ≤ (|b|-|a|)^2/4) :
    let A := (p-a)^2 + (q-b)^2 - (|b|-|a|)^2/4
    0 < A ∧ 1/Real.sqrt A ≤ 1/Real.sqrt (p^2+q^2+1/2) := by
  intro A
  have hsq : (|a|+|b|)^2 = 1 := by rw [hc]; norm_num
  have he : a^2+b^2 = (1+(|b|-|a|)^2)/2 := by
    nlinarith only [hsq, sq_abs a, sq_abs b]
  have h : p^2+q^2+1/2 ≤ A := by
    dsimp [A]
    nlinarith only [hside,he]
  have hr : 0 < p^2+q^2+1/2 := by positivity
  exact ⟨hr.trans_le h,one_div_le_one_div_of_le (Real.sqrt_pos.mpr hr) (Real.sqrt_le_sqrt h)⟩

-- from e08/library/l00
theorem corner_aggregate_weighted_stability
    (D E R a b p q r : ℝ) (hD : D ≤ 1/42)
    (hE : E ≤ 3*D) (hround : 4*(a+b) ≤ D+2*E)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hpq : q ≤ p) (hpr : r ≤ p) (hs : p+q+r = 1+a-b)
    (hcoll : (2/3 : ℝ)*p*(q+r) ≤ a)
    (hR : R ≤ E+2*((1-p)+q+r)) :
    3/4 ≤ p ∧ 2*R ≤ 27*D := by
  have ha' : a ≤ 1/24 := by linarith
  have hb' : b ≤ 1/8 := by linarith
  have hp₀ : 7/24 ≤ p := by linarith
  have hl₀ := mul_nonneg (sub_nonneg.mpr hp₀) (add_nonneg hq hr)
  have hp₁ : 1/2 ≤ p := by linarith
  have hl₁ := mul_nonneg (sub_nonneg.mpr hp₁) (add_nonneg hq hr)
  have hp₂ : 3/4 ≤ p := by linarith
  have hl₂ := mul_nonneg (sub_nonneg.mpr hp₂) (add_nonneg hq hr)
  exact ⟨hp₂, by linarith⟩

open scoped ENNReal

private theorem plank_chord_of_width
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q : Set E} (hk : IsCompact Q) (hc : Convex ℝ Q) (hne : Q.Nonempty)
    {w : ℝ} (hwidth : ∀ n : E, ‖n‖ = 1 →
      ∃ a ∈ Q, ∃ b ∈ Q, w ≤ inner ℝ n (a - b))
    {v : E} (hv : ‖v‖ ≤ w) :
    ∃ a ∈ Q, ∃ b ∈ Q, a - b = v := by
  classical
  let D : Set E := (fun p : E × E => p.1 - p.2) '' (Q ×ˢ Q)
  have hDk : IsCompact D := (hk.prod hk).image (continuous_fst.sub continuous_snd)
  have hDn : D.Nonempty := by
    obtain ⟨q, hq⟩ := hne
    exact ⟨q - q, (q, q), ⟨hq, hq⟩, rfl⟩
  have hDc : Convex ℝ D := by
    intro x hx y hy a b ha hb hab
    obtain ⟨⟨x₁, x₂⟩, ⟨hx₁, hx₂⟩, rfl⟩ := hx
    obtain ⟨⟨y₁, y₂⟩, ⟨hy₁, hy₂⟩, rfl⟩ := hy
    refine ⟨(a • x₁ + b • y₁, a • x₂ + b • y₂),
      ⟨hc hx₁ hy₁ ha hb hab, hc hx₂ hy₂ ha hb hab⟩, ?_⟩
    change (a • x₁ + b • y₁) - (a • x₂ + b • y₂) =
      a • (x₁ - x₂) + b • (y₁ - y₂)
    module
  have hvD : v ∈ D := by
    by_contra hout
    obtain ⟨d, hd, hmin⟩ := hDk.exists_isMinOn hDn
      (show ContinuousOn (fun x : E => ‖v - x‖) D from
        (continuous_const.sub continuous_id).norm.continuousOn)
    let n := v - d
    have hn : 0 < ‖n‖ := norm_pos_iff.mpr (by
      intro he
      have hev : v = d := sub_eq_zero.mp he
      exact hout (by simpa only [hev] using hd))
    have hunit : ‖‖n‖⁻¹ • n‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
        inv_mul_cancel₀ hn.ne']
    obtain ⟨a, ha, b, hb, hs⟩ := hwidth _ hunit
    let y := a - b
    have hy : y ∈ D := ⟨(a, b), ⟨ha, hb⟩, rfl⟩
    change w ≤ inner ℝ (‖n‖⁻¹ • n) y at hs
    rw [real_inner_smul_left] at hs
    have hs' : ‖n‖ * w ≤ inner ℝ n y := by
      calc
        _ ≤ ‖n‖ * (‖n‖⁻¹ * inner ℝ n y) := mul_le_mul_of_nonneg_left hs hn.le
        _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
    have hip : 0 < inner ℝ n (y - d) := by
      have hv' : inner ℝ n v ≤ ‖n‖ * w :=
        (real_inner_le_norm n v).trans (mul_le_mul_of_nonneg_left hv hn.le)
      have he : inner ℝ n v - inner ℝ n d = ‖n‖ ^ 2 := by
        rw [← inner_sub_right]
        exact real_inner_self_eq_norm_sq n
      rw [inner_sub_right]
      linarith only [he, hs', hv', sq_pos_of_pos hn]
    let t := min 1 (inner ℝ n (y - d) / (‖y - d‖ ^ 2 + 1))
    have hk' : 0 < ‖y - d‖ ^ 2 + 1 := by positivity
    have ht : 0 < t := lt_min (by norm_num) (div_pos hip hk')
    have ht₁ : t ≤ 1 := min_le_left _ _
    have ht₂ : t * (‖y - d‖ ^ 2 + 1) ≤ inner ℝ n (y - d) :=
      (le_div_iff₀ hk').mp (min_le_right _ _)
    have hgap : t * ‖y - d‖ ^ 2 < 2 * inner ℝ n (y - d) := by
      linarith only [ht₂, ht, hip]
    have hp : (1 - t) • d + t • y ∈ D :=
      hDc hd hy (sub_nonneg.mpr ht₁) ht.le (by ring)
    have H : ‖v - d‖ ≤ ‖v - ((1 - t) • d + t • y)‖ := hmin hp
    have hid : v - ((1 - t) • d + t • y) = n - t • (y - d) := by
      dsimp only [n]
      module
    rw [hid] at H
    change ‖n‖ ≤ ‖n - t • (y - d)‖ at H
    have HH := pow_le_pow_left₀ (norm_nonneg _) H 2
    rw [norm_sub_sq_real n (t • (y - d)), norm_smul, Real.norm_eq_abs,
      abs_of_pos ht, real_inner_smul_right] at HH
    nlinarith only [HH, mul_lt_mul_of_pos_left hgap ht]
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, he⟩ := hvD
  exact ⟨a, ha, b, hb, he⟩

private theorem plank_finite_width
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q : Set E} (hk : IsCompact Q) (hc : Convex ℝ Q) (hne : Q.Nonempty)
    {w : ℝ} (hwidth : ∀ n : E, ‖n‖ = 1 →
      ∃ a ∈ Q, ∃ b ∈ Q, w ≤ inner ℝ n (a - b))
    {ι : Type*} [Fintype ι] (u : ι → E) (c r : ι → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (hr : ∀ i, 0 ≤ r i)
    (hcover : ∀ z ∈ Q, ∃ i, |inner ℝ (u i) z - c i| < r i) :
    w < ∑ i, 2 * r i := by
  classical
  let W := ∑ i, 2 * r i
  have hW : 0 < W := by
    obtain ⟨q, hq⟩ := hne
    obtain ⟨i, hi⟩ := hcover q hq
    have hi' : 0 < r i := (abs_nonneg _).trans_lt hi
    exact (mul_pos (by norm_num : (0 : ℝ) < 2) hi').trans_le
      (Finset.single_le_sum (f := fun j => 2 * r j)
        (fun j _ => mul_nonneg (by norm_num) (hr j)) (Finset.mem_univ i))
  by_contra! hbad
  change W ≤ w at hbad
  have hch (i : ι) : ∃ a ∈ Q, ∃ b ∈ Q, a - b = W • u i := by
    apply plank_chord_of_width hk hc hne hwidth
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hW, hu i, mul_one] using hbad
  choose a ha b hb hab using hch
  let α (i : ι) := (2 * r i) / W
  have hα : ∑ i, α i = 1 := by
    dsimp only [α]
    rw [← Finset.sum_div]
    exact div_self hW.ne'
  let start := ∑ i, α i • b i
  let z (s : Finset ι) := start + ∑ i ∈ s, (2 * r i) • u i
  have hzQ (s : Finset ι) : z s ∈ Q := by
    have hterm (i : ι) :
        α i • (if i ∈ s then a i else b i) =
          α i • b i + (if i ∈ s then (2 * r i) • u i else 0) := by
      by_cases hi : i ∈ s
      · simp only [hi, ite_true]
        have hj : α i • (a i - b i) = (2 * r i) • u i := by
          rw [hab i, smul_smul]
          dsimp only [α]
          rw [div_mul_cancel₀ _ hW.ne']
        rw [← hj, smul_sub]
        abel
      · simp [hi]
    have hf : Finset.univ.filter (fun i => i ∈ s) = s := by ext j; simp
    have heq : (∑ i, α i • (if i ∈ s then a i else b i)) = z s := by
      simp_rw [hterm]
      simp only [Finset.sum_add_distrib, ← Finset.sum_filter, hf, z, start]
    rw [← heq]
    apply hc.sum_mem
    · exact fun i _ => div_nonneg (mul_nonneg (by norm_num) (hr i)) hW.le
    · exact hα
    · intro i _
      split <;> first | exact ha i | exact hb i
  have hzstep (s : Finset ι) (i : ι) (hi : i ∉ s) :
      z (insert i s) = z s + (2 * r i) • u i := by
    simp [z, Finset.sum_insert hi, add_assoc, add_comm]
  let V (s : Finset ι) := ‖z s‖ ^ 2 - ∑ i ∈ s, 4 * r i * c i
  have hstep (s : Finset ι) (i : ι) (hi : i ∉ s) :
      V (insert i s) = V s + 4 * r i * (inner ℝ (u i) (z s) - c i + r i) := by
    have hcomm : inner ℝ (z s) (u i) = inner ℝ (u i) (z s) := real_inner_comm _ _
    simp only [V, hzstep s i hi, Finset.sum_insert hi, norm_add_sq_real,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hr i)),
      hu i, real_inner_smul_right, hcomm]
    ring
  obtain ⟨s, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset ι)) V
    Finset.univ_nonempty
  obtain ⟨i, hh⟩ := hcover (z s) (hzQ s)
  have hrp : 0 < 4 * r i := mul_pos (by norm_num) ((abs_nonneg _).trans_lt hh)
  obtain ⟨hlo, hup⟩ := abs_lt.mp hh
  by_cases hi : i ∈ s
  · have hn : i ∉ s.erase i := by simp
    have H := hstep (s.erase i) i hn
    have Hz := hzstep (s.erase i) i hn
    rw [Finset.insert_erase hi] at H Hz
    have he : inner ℝ (u i) (z s) = inner ℝ (u i) (z (s.erase i)) + 2 * r i := by
      rw [Hz, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu i]
      ring
    have hl : inner ℝ (u i) (z (s.erase i)) - c i + r i < 0 := by
      linarith only [he, hup]
    linarith only [H, hmax (s.erase i) (Finset.mem_univ _), mul_neg_of_pos_of_neg hrp hl]
  · have hl : 0 < inner ℝ (u i) (z s) - c i + r i := by linarith only [hlo]
    linarith only [hstep s i hi, hmax (insert i s) (Finset.mem_univ _), mul_pos hrp hl]

theorem slice_open_interval_plank_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q : Set E} (hk : IsCompact Q) (hc : Convex ℝ Q) (hne : Q.Nonempty)
    {w : ℝ} (hwidth : ∀ n : E, ‖n‖ = 1 →
      ∃ a ∈ Q, ∃ b ∈ Q, w ≤ inner ℝ n (a - b))
    {ι : Type*} (u : ι → E) (lo hi : ι → ℝ) (hu : ∀ i, ‖u i‖ = 1)
    (hcover : ∀ z ∈ Q, ∃ i, inner ℝ (u i) z ∈ Ioo (lo i) (hi i)) :
    ∃ F : Finset ι,
      (∀ i ∈ F, lo i < hi i) ∧
      (∀ z ∈ Q, ∃ i ∈ F, inner ℝ (u i) z ∈ Ioo (lo i) (hi i)) ∧
      w < ∑ i ∈ F, (hi i - lo i) := by
  classical
  let U (i : ι) := (fun z : E => inner ℝ (u i) z) ⁻¹' Ioo (lo i) (hi i)
  have hU (i : ι) : IsOpen (U i) := isOpen_Ioo.preimage (by fun_prop)
  have hsub : Q ⊆ ⋃ i, U i := fun z hz => Set.mem_iUnion.mpr (hcover z hz)
  obtain ⟨F, hF⟩ := hk.elim_finite_subcover U hU hsub
  let S := F.filter fun i => lo i < hi i
  have hlen (i : ι) (hiS : i ∈ S) : lo i < hi i := (Finset.mem_filter.mp hiS).2
  have hS (z : E) (hz : z ∈ Q) :
      ∃ i ∈ S, inner ℝ (u i) z ∈ Ioo (lo i) (hi i) := by
    obtain ⟨i, hfi⟩ := Set.mem_iUnion.mp (hF hz)
    obtain ⟨hiF, hx⟩ := Set.mem_iUnion.mp hfi
    have hm : inner ℝ (u i) z ∈ Ioo (lo i) (hi i) := hx
    exact ⟨i, Finset.mem_filter.mpr ⟨hiF, hm.1.trans hm.2⟩, hm⟩
  have hrad (i : ↥S) : 0 ≤ (hi i - lo i) / 2 := by
    linarith only [hlen i i.property]
  have hcov' (z : E) (hz : z ∈ Q) :
      ∃ i : ↥S, |inner ℝ (u i) z - (lo i + hi i) / 2| < (hi i - lo i) / 2 := by
    obtain ⟨i, his, hx⟩ := hS z hz
    refine ⟨⟨i, his⟩, ?_⟩
    change |inner ℝ (u i) z - (lo i + hi i) / 2| < (hi i - lo i) / 2
    exact abs_lt.mpr ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
  refine ⟨S, hlen, hS, ?_⟩
  have H := plank_finite_width hk hc hne hwidth (fun i : ↥S => u i)
    (fun i => (lo i + hi i) / 2) (fun i => (hi i - lo i) / 2)
    (fun i => hu i) hrad hcov'
  have hhalf (x : ℝ) : 2 * (x / 2) = x := by ring
  rw [← Finset.sum_coe_sort]
  simpa only [hhalf] using H

private theorem plank_open_offset_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q : Set E} (hk : IsCompact Q) (hc : Convex ℝ Q) (hne : Q.Nonempty)
    {w : ℝ} (hwidth : ∀ n : E, ‖n‖ = 1 →
      ∃ a ∈ Q, ∃ b ∈ Q, w ≤ inner ℝ n (a - b))
    {ι : Type*} [Fintype ι] (u : ι → E) (hu : ∀ i, ‖u i‖ = 1)
    (B : ι → Set ℝ) (hB : ∀ i, IsOpen (B i))
    (hcover : ∀ z ∈ Q, ∃ i, inner ℝ (u i) z ∈ B i) :
    ENNReal.ofReal w ≤ ∑ i, volume (B i) := by
  classical
  let I (p : ι × ℝ × ℝ) := Ioo p.2.1 p.2.2
  let ok (F : Finset (ι × ℝ × ℝ)) :=
    (∀ p ∈ F, I p ⊆ B p.1) ∧
    (∀ z ∈ Q, ∃ p ∈ F, inner ℝ (u p.1) z ∈ I p)
  let N (n : ℕ) := ∃ F : Finset (ι × ℝ × ℝ), F.card = n ∧ ok F
  have hN : ∃ n, N n := by
    let T := {p : ι × ℝ × ℝ // I p ⊆ B p.1}
    have hcov (z : E) (hz : z ∈ Q) :
        ∃ p : T, inner ℝ (u p.val.1) z ∈ I p.val := by
      obtain ⟨i, hi⟩ := hcover z hz
      let t := inner ℝ (u i) z
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hB i) t hi
      refine ⟨⟨(i, t-δ, t+δ), ?_⟩, ?_⟩
      · intro x hx
        change t-δ < x ∧ x < t+δ at hx
        apply hball
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
      · change t-δ < t ∧ t < t+δ
        constructor <;> linarith only [hδ]
    obtain ⟨S, _, hS, _⟩ := slice_open_interval_plank_bound hk hc hne hwidth
      (fun p : T => u p.val.1) (fun p => p.val.2.1) (fun p => p.val.2.2)
      (fun p => hu p.val.1) hcov
    refine ⟨_, S.image Subtype.val, rfl, ?_, ?_⟩
    · intro p hp
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
      exact q.property
    · intro z hz
      obtain ⟨p, hp, hx⟩ := hS z hz
      exact ⟨p.val, Finset.mem_image_of_mem _ hp, hx⟩
  obtain ⟨F, hcard, hF⟩ := Nat.find_spec hN
  have hsep (p : ι × ℝ × ℝ) (hp : p ∈ F) (q : ι × ℝ × ℝ) (hq : q ∈ F)
      (he : p.1 = q.1) (hne' : p ≠ q) : Disjoint (I p) (I q) := by
    rw [Set.disjoint_left]
    intro y hyp hyq
    let r : ι × ℝ × ℝ := (p.1, min p.2.1 q.2.1, max p.2.2 q.2.2)
    have huv : I r ⊆ I p ∪ I q := by
      intro x hx
      change min p.2.1 q.2.1 < x ∧ x < max p.2.2 q.2.2 at hx
      rcases le_total x y with h | h
      · rcases min_lt_iff.mp hx.1 with hl | hl
        · exact Or.inl ⟨hl, h.trans_lt hyp.2⟩
        · exact Or.inr ⟨hl, h.trans_lt hyq.2⟩
      · rcases lt_max_iff.mp hx.2 with hh | hh
        · exact Or.inl ⟨hyp.1.trans_le h, hh⟩
        · exact Or.inr ⟨hyq.1.trans_le h, hh⟩
    have hrB : I r ⊆ B p.1 := by
      intro x hx
      rcases huv hx with h | h
      · exact hF.1 p hp h
      · rw [he]
        exact hF.1 q hq h
    have hpr : I p ⊆ I r := fun _ hx =>
      ⟨(min_le_left _ _).trans_lt hx.1, hx.2.trans_le (le_max_left _ _)⟩
    have hqr : I q ⊆ I r := fun _ hx =>
      ⟨(min_le_right _ _).trans_lt hx.1, hx.2.trans_le (le_max_right _ _)⟩
    let G := insert r ((F.erase p).erase q)
    have hG : ok G := by
      constructor
      · intro s hs
        rcases Finset.mem_insert.mp hs with h | h
        · subst s
          exact hrB
        · exact hF.1 s (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
      · intro z hz
        obtain ⟨s, hs, hzs⟩ := hF.2 z hz
        by_cases hp' : s = p
        · subst s
          exact ⟨r, by simp [G], hpr hzs⟩
        by_cases hq' : s = q
        · subst s
          refine ⟨r, by simp [G], hqr ?_⟩
          change inner ℝ (u p.1) z ∈ I q
          rwa [he]
        exact ⟨s, by simp [G, hp', hq', hs], hzs⟩
    have hmin : Nat.find hN ≤ G.card :=
      Nat.find_min' hN (show N G.card from ⟨G, rfl, hG⟩)
    have hqp : q ∈ F.erase p := Finset.mem_erase.mpr ⟨Ne.symm hne', hq⟩
    have hc₁ := Finset.card_erase_add_one hp
    have hc₂ := Finset.card_erase_add_one hqp
    have hc₃ : G.card ≤ ((F.erase p).erase q).card + 1 := Finset.card_insert_le _ _
    omega
  have hcovF (z : E) (hz : z ∈ Q) : ∃ p : ↥F, inner ℝ (u p.val.1) z ∈ I p.val := by
    obtain ⟨p, hp, hx⟩ := hF.2 z hz
    exact ⟨⟨p, hp⟩, hx⟩
  obtain ⟨S, hlen, _, hsum⟩ := slice_open_interval_plank_bound hk hc hne hwidth
    (fun p : ↥F => u p.val.1) (fun p => p.val.2.1) (fun p => p.val.2.2)
    (fun p => hu p.val.1) hcovF
  let C (i : ι) (p : ↥F) := if p.val.1 = i then I p.val else ∅
  have hcost (i : ι) : ∑ p : ↥F, volume (C i p) ≤ volume (B i) := by
    have hd : Pairwise (fun p q : ↥F => Disjoint (C i p) (C i q)) := by
      intro p q hpq
      by_cases hp : p.val.1 = i <;> by_cases hq : q.val.1 = i
      · simpa only [C, if_pos hp, if_pos hq] using
          hsep p.val p.property q.val q.property (hp.trans hq.symm)
            (fun h => hpq (Subtype.ext h))
      all_goals simp [C, hp, hq]
    have hm (p : ↥F) : MeasurableSet (C i p) := by
      by_cases h : p.val.1 = i <;> simp [C, h, I, measurableSet_Ioo]
    calc
      _ = volume (⋃ p : ↥F, C i p) := by rw [measure_iUnion hd hm, tsum_fintype]
      _ ≤ _ := by
        apply measure_mono
        apply Set.iUnion_subset
        intro p
        by_cases h : p.val.1 = i
        · simpa [C, h] using hF.1 p.val p.property
        · simp [C, h]
  calc
    ENNReal.ofReal w ≤ ENNReal.ofReal (∑ p ∈ S, (p.val.2.2 - p.val.2.1)) :=
      ENNReal.ofReal_le_ofReal hsum.le
    _ = ∑ p ∈ S, volume (I p.val) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun p hp => sub_nonneg.mpr (hlen p hp).le]
      simp only [I, Real.volume_Ioo]
    _ ≤ ∑ p : ↥F, volume (I p.val) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => bot_le)
    _ = ∑ p : ↥F, ∑ i : ι, volume (C i p) := by
      apply Finset.sum_congr rfl
      intro p _
      simp [C, apply_ite]
    _ = ∑ i : ι, ∑ p : ↥F, volume (C i p) := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun i _ => hcost i

theorem slice_measurable_offset_plank_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q : Set E} (hk : IsCompact Q) (hc : Convex ℝ Q) (hne : Q.Nonempty)
    {w : ℝ} (hwidth : ∀ n : E, ‖n‖ = 1 →
      ∃ a ∈ Q, ∃ b ∈ Q, w ≤ inner ℝ n (a - b))
    {ι : Type*} [Fintype ι] (u : ι → E) (hu : ∀ i, ‖u i‖ = 1)
    (B : ι → Set ℝ) (hB : ∀ i, MeasurableSet (B i)) (hf : ∀ i, volume (B i) ≠ ⊤)
    (hcover : ∀ z ∈ Q, ∃ i, inner ℝ (u i) z ∈ B i) :
    w ≤ ∑ i, (volume (B i)).toReal := by
  classical
  let b (i : ι) := (volume (B i)).toReal
  let s := ∑ i, b i
  let k : ℝ := Fintype.card ι
  have hb (i : ι) : 0 ≤ b i := ENNReal.toReal_nonneg
  have hs : 0 ≤ s := Finset.sum_nonneg fun i _ => hb i
  change w ≤ s
  by_contra! h
  let ε := (w - s) / (k + 1)
  have hk₀ : 0 ≤ k := by dsimp [k]; positivity
  have hk₁ : 0 < k + 1 := by linarith only [hk₀]
  have hε : 0 < ε := div_pos (sub_pos.mpr h) hk₁
  have he : ε * (k + 1) = w - s := div_mul_cancel₀ _ hk₁.ne'
  have hv (i : ι) : volume (B i) < ENNReal.ofReal (b i + ε) := by
    apply lt_of_le_of_ne
    · calc
        volume (B i) = ENNReal.ofReal (b i) := (ENNReal.ofReal_toReal (hf i)).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith only [hε])
    · intro hh
      have ht := congrArg ENNReal.toReal hh
      rw [ENNReal.toReal_ofReal (add_nonneg (hb i) hε.le)] at ht
      change b i = b i + ε at ht
      linarith only [ht, hε]
  have hreg (i : ι) : ∃ O : Set ℝ, B i ⊆ O ∧ IsOpen O ∧
      volume O < ENNReal.ofReal (b i + ε) :=
    Measure.OuterRegular.outerRegular (hB i) _ (hv i)
  choose O hsub ho hlt using hreg
  have hprice : ENNReal.ofReal w ≤ ENNReal.ofReal (∑ i, (b i + ε)) := by
    calc
      ENNReal.ofReal w ≤ ∑ i, volume (O i) := by
        apply plank_open_offset_bound hk hc hne hwidth u hu O ho
        intro z hz
        obtain ⟨i, hi⟩ := hcover z hz
        exact ⟨i, hsub i hi⟩
      _ ≤ ∑ i, ENNReal.ofReal (b i + ε) := Finset.sum_le_sum fun i _ => (hlt i).le
      _ = _ := by rw [ENNReal.ofReal_sum_of_nonneg fun i _ => add_nonneg (hb i) hε.le]
  have ht := ENNReal.toReal_mono (by simp) hprice
  rw [ENNReal.toReal_ofReal (hs.trans h.le), ENNReal.toReal_ofReal
    (Finset.sum_nonneg fun i _ => add_nonneg (hb i) hε.le)] at ht
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at ht
  change w ≤ s + k * ε at ht
  nlinarith only [ht, he, hε]

private theorem plank_offset_ennreal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q : Set E} (hk : IsCompact Q) (hc : Convex ℝ Q) (hne : Q.Nonempty)
    {w : ℝ} (hwidth : ∀ n : E, ‖n‖ = 1 →
      ∃ a ∈ Q, ∃ b ∈ Q, w ≤ inner ℝ n (a - b))
    {ι : Type*} [Fintype ι] (u : ι → E) (hu : ∀ i, ‖u i‖ = 1)
    (B : ι → Set ℝ) (hB : ∀ i, MeasurableSet (B i))
    (hcover : ∀ z ∈ Q, ∃ i, inner ℝ (u i) z ∈ B i) :
    ENNReal.ofReal w ≤ ∑ i, volume (B i) := by
  classical
  by_cases hf : ∀ i, volume (B i) ≠ ⊤
  · calc
      ENNReal.ofReal w ≤ ENNReal.ofReal (∑ i, (volume (B i)).toReal) :=
        ENNReal.ofReal_le_ofReal
          (slice_measurable_offset_plank_bound hk hc hne hwidth u hu B hB hf hcover)
      _ = ∑ i, ENNReal.ofReal (volume (B i)).toReal :=
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)
      _ = ∑ i, volume (B i) :=
        Finset.sum_congr rfl fun i _ => ENNReal.ofReal_toReal (hf i)
  · push_neg at hf
    obtain ⟨i, hi⟩ := hf
    have H := Finset.single_le_sum (f := fun j => volume (B j))
      (s := Finset.univ) (fun _ _ => bot_le) (Finset.mem_univ i)
    rw [hi] at H
    exact le_top.trans H

private theorem plank_tent_mass (w : ℝ) (hw : 0 ≤ w) :
    ENNReal.ofReal w =
      ∫⁻ t : ℝ in Icc (-1) 1, ENNReal.ofReal ((1 - |t|) * w) := by
  let f (t : ℝ) := (1 - |t|) * w
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hl : (∫ t : ℝ in (-1)..0, f t) = ∫ t : ℝ in (-1)..0, (1+t^1)*w := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 0)] at ht
    simp [f, abs_of_nonpos ht.2]
  have hr : (∫ t : ℝ in 0..1, f t) = ∫ t : ℝ in 0..1, (1-t^1)*w := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
    simp [f, abs_of_nonneg ht.1]
  have hmass : (∫ t : ℝ in Icc (-1) 1, f t) = w := by
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-1) 0)
        (hf.intervalIntegrable 0 1), hl, hr]
    simp (disch := apply Continuous.intervalIntegrable <;> fun_prop) only
      [intervalIntegral.integral_mul_const, intervalIntegral.integral_add,
       intervalIntegral.integral_sub, intervalIntegral.integral_const, smul_eq_mul, integral_pow]
      <;> norm_num <;> ring
  calc
    _ = ENNReal.ofReal (∫ t : ℝ in Icc (-1) 1, f t) := congrArg ENNReal.ofReal hmass.symm
    _ = _ := by
      apply ofReal_integral_eq_lintegral_ofReal hf.continuousOn.integrableOn_Icc
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
        (s := Icc (-1 : ℝ) 1) measurableSet_Icc] with t ht
      exact mul_nonneg (sub_nonneg.mpr (abs_le.mpr ht)) hw

theorem coplanar_midsection_price
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set (ℝ × E)} (hK : Convex ℝ K)
    {Q : Set E} (hk : IsCompact Q) (hc : Convex ℝ Q) (hne : Q.Nonempty)
    (hmid : ∀ x ∈ Q, ((0 : ℝ), x) ∈ K)
    {p q : E} (hbot : ((-1 : ℝ), p) ∈ K) (htop : ((1 : ℝ), q) ∈ K)
    {w : ℝ} (hw : 0 ≤ w) (hwidth : ∀ n : E, ‖n‖ = 1 →
      ∃ a ∈ Q, ∃ b ∈ Q, w ≤ inner ℝ n (a - b))
    {ι : Type*} [Fintype ι] (u : ι → E) (hu : ∀ i, ‖u i‖ = 1)
    (B : ι → Set (ℝ × ℝ)) (hB : ∀ i, MeasurableSet (B i))
    (hcover : ∀ z ∈ K, ∃ i, (z.1, inner ℝ (u i) z.2) ∈ B i) :
    ENNReal.ofReal w ≤ ∑ i, (volume.prod volume) (B i) := by
  classical
  let F (i : ι) (t : ℝ) := volume (Prod.mk t ⁻¹' B i)
  have haux (s d : ℝ) (e : E) (he : (d,e) ∈ K) (hs : 0 ≤ s) (hs' : s ≤ 1) :
      ENNReal.ofReal ((1-s)*w) ≤ ∑ i, F i (s*d) := by
    let T (x : E) := (1-s) • x + s • e
    have hT : Continuous T := by dsimp [T]; fun_prop
    have hconv : Convex ℝ (T '' Q) := by
      intro x hx y hy a b ha hb hab
      obtain ⟨x, hx, rfl⟩ := hx
      obtain ⟨y, hy, rfl⟩ := hy
      refine ⟨a • x + b • y, hc hx hy ha hb hab, ?_⟩
      calc
        T (a • x + b • y) = (1-s) • (a • x + b • y) + (a+b) • (s • e) := by
          rw [hab, one_smul]
        _ = _ := by dsimp [T]; module
    have hspan (n : E) (hn : ‖n‖ = 1) :
        ∃ a ∈ T '' Q, ∃ b ∈ T '' Q, (1-s)*w ≤ inner ℝ n (a-b) := by
      obtain ⟨x, hx, y, hy, hxy⟩ := hwidth n hn
      refine ⟨T x, ⟨x, hx, rfl⟩, T y, ⟨y, hy, rfl⟩, ?_⟩
      have hd : T x - T y = (1-s) • (x-y) := by dsimp [T]; module
      rw [hd, real_inner_smul_right]
      exact mul_le_mul_of_nonneg_left hxy (sub_nonneg.mpr hs')
    apply plank_offset_ennreal (hk.image hT) hconv (hne.image T) hspan u hu
      (fun i => Prod.mk (s*d) ⁻¹' B i)
      (fun i => (hB i).preimage (measurable_const.prodMk measurable_id))
    rintro _ ⟨x, hx, rfl⟩
    have hp := hK (hmid x hx) he (sub_nonneg.mpr hs') hs (show 1-s+s=1 by ring)
    have hpair : (1-s) • ((0 : ℝ), x) + s • (d,e) = (s*d, T x) :=
      Prod.ext (by change (1-s)*0+s*d = s*d; ring) rfl
    rw [hpair] at hp
    exact hcover _ hp
  have hFm (i : ι) : Measurable (F i) := measurable_measure_prodMk_left (hB i)
  have hFint (S : Finset ι) :
      (∫⁻ t : ℝ, ∑ i ∈ S, F i t) = ∑ i ∈ S, ∫⁻ t : ℝ, F i t := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert j S hj ih =>
      simp only [Finset.sum_insert hj]
      rw [lintegral_add_left (hFm j), ih]
  calc
    ENNReal.ofReal w = _ := plank_tent_mass w hw
    _ ≤ ∫⁻ t : ℝ in Icc (-1) 1, ∑ i, F i t := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
        (s := Icc (-1 : ℝ) 1) measurableSet_Icc] with t ht
      by_cases h : 0 ≤ t
      · simpa only [abs_of_nonneg h, mul_one] using haux t 1 q htop h ht.2
      · have ht' : t ≤ 0 := (lt_of_not_ge h).le
        have hle : -t ≤ 1 := by linarith only [ht.1]
        simpa only [abs_of_nonpos ht', mul_neg_one, neg_neg] using
          haux (-t) (-1) p hbot (neg_nonneg.mpr ht') hle
    _ ≤ ∫⁻ t : ℝ, ∑ i, F i t := lintegral_mono' Measure.restrict_le_self (le_refl _)
    _ = ∑ i, ∫⁻ t : ℝ, F i t := hFint Finset.univ
    _ = _ := Finset.sum_congr rfl fun i _ => (Measure.prod_apply (hB i)).symm

private theorem plank_compact_fiber {X : Type*} [TopologicalSpace X]
    {K : Set (ℝ × X)} (hk : IsCompact K) (t : ℝ) :
    IsCompact (Prod.mk t ⁻¹' K) := by
  have heq : Prod.mk t ⁻¹' K = Prod.snd '' (K ∩ {z | z.1 = t}) := by
    ext x
    constructor
    · intro hx
      exact ⟨(t,x), ⟨hx, rfl⟩, rfl⟩
    · rintro ⟨⟨s,x⟩, ⟨hx, hs⟩, rfl⟩
      change s = t at hs
      subst s
      exact hx
  rw [heq]
  exact (hk.inter_right (isClosed_eq continuous_fst continuous_const)).image continuous_snd

private theorem plank_fiber_nonempty
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set (ℝ × E)} (hc : Convex ℝ K) {p q : E}
    (hp : ((-1 : ℝ),p) ∈ K) (hq : ((1 : ℝ),q) ∈ K)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : (Prod.mk t ⁻¹' K).Nonempty := by
  let s := (1+t)/2
  have hs : 0 ≤ s := by dsimp [s]; linarith only [ht.1]
  have hs' : 0 ≤ 1-s := by dsimp [s]; linarith only [ht.2]
  have H := hc hp hq hs' hs (show 1-s+s=1 by ring)
  refine ⟨(1-s) • p + s • q, ?_⟩
  have he : (1-s) • ((-1:ℝ),p) + s • ((1:ℝ),q) = (t, (1-s) • p + s • q) :=
    Prod.ext (by change (1-s)*(-1)+s*1 = t; dsimp [s]; ring) rfl
  rwa [he] at H

private theorem plank_shadow_midwidth_upper
    {J : Set (ℝ × ℝ)} (hk : IsCompact J) (hc : Convex ℝ J)
    (hband : ∀ z ∈ J, z.1 ∈ Icc (-1 : ℝ) 1)
    {p q : ℝ} (hp : ((-1:ℝ),p) ∈ J) (hq : ((1:ℝ),q) ∈ J)
    {w : ℝ} (hwidth : ∀ b a : ℝ, ((0:ℝ),b) ∈ J → ((0:ℝ),a) ∈ J → b-a ≤ w) :
    (volume.prod volume) J ≤ ENNReal.ofReal (2*w) := by
  let D (t : ℝ) := Prod.mk t ⁻¹' J
  let F (t : ℝ) := volume (D t)
  have hFm : Measurable F := measurable_measure_prodMk_left hk.isClosed.measurableSet
  have hspan (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
      ∃ a ∈ D t, ∃ b ∈ D t, a ≤ b ∧ F t ≤ ENNReal.ofReal (b-a) := by
    have hne := plank_fiber_nonempty hc hp hq ht
    have hcont : ContinuousOn (fun x : ℝ => x) (D t) := continuous_id.continuousOn
    obtain ⟨a, ha, hl⟩ := (plank_compact_fiber hk t).exists_isMinOn hne hcont
    obtain ⟨b, hb, hu⟩ := (plank_compact_fiber hk t).exists_isMaxOn hne hcont
    refine ⟨a, ha, b, hb, hl hb, ?_⟩
    rw [← Real.volume_Icc]
    exact measure_mono fun x hx => ⟨hl hx, hu hx⟩
  have hmid (t x y : ℝ) (hx : x ∈ D t) (hy : y ∈ D (-t)) :
      ((0:ℝ),(x+y)/2) ∈ J := by
    change (t,x) ∈ J at hx
    change (-t,y) ∈ J at hy
    have H := hc hx hy (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : 0 ≤ (1/2:ℝ))
      (by norm_num : (1/2:ℝ)+1/2=1)
    have he : (1/2:ℝ) • (t,x) + (1/2:ℝ) • (-t,y) = (0,(x+y)/2) :=
      Prod.ext (by change 1/2*t+1/2*(-t) = 0; ring)
        (by change 1/2*x+1/2*y = (x+y)/2; ring)
    rwa [he] at H
  have hnegmem {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) : -t ∈ Icc (-1:ℝ) 1 :=
    ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
  have hpair (t : ℝ) : F t + F (-t) ≤
      (Icc (-1:ℝ) 1).indicator (fun _ => ENNReal.ofReal (2*w)) t := by
    by_cases ht : t ∈ Icc (-1:ℝ) 1
    · rw [indicator_of_mem ht]
      obtain ⟨a,ha,b,hb,hab,hs⟩ := hspan t ht
      obtain ⟨c,hc',d,hd,hcd,hs'⟩ := hspan (-t) (hnegmem ht)
      have H := hwidth _ _ (hmid t b d hb hd) (hmid t a c ha hc')
      calc
        _ ≤ _ := add_le_add hs hs'
        _ = ENNReal.ofReal ((b-a)+(d-c)) :=
          (ENNReal.ofReal_add (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd)).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith only [H])
    · have hnot : -t ∉ Icc (-1:ℝ) 1 := fun hh => ht (by simpa using hnegmem hh)
      have hzero (s : ℝ) (hs : s ∉ Icc (-1:ℝ) 1) : D s = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        exact fun x hx => hs (hband (s,x) hx)
      simp [F, hzero t ht, hzero (-t) hnot, ht]
  have hneg : (∫⁻ t : ℝ, F (-t)) = ∫⁻ t : ℝ, F t := by
    first
    | exact lintegral_neg_eq_self F
    | exact lintegral_neg_eq_self (μ := volume) F
    | exact (Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp hFm
    | exact (Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp hFm.aemeasurable
    | exact?
  let M := (volume.prod volume) J
  have hmass : (∫⁻ t : ℝ, F t) = M := (Measure.prod_apply hk.isClosed.measurableSet).symm
  have hlen : (volume : Measure ℝ) (Icc (-1:ℝ) 1) = 2 := by norm_num [Real.volume_Icc]
  have H : M+M ≤ ENNReal.ofReal (2*w) * 2 := by
    calc
      M+M = ∫⁻ t : ℝ, F t + F (-t) := by rw [lintegral_add_left hFm, hneg, hmass]
      _ ≤ _ := lintegral_mono hpair
      _ = _ := by
        simp only [lintegral_indicator measurableSet_Icc, lintegral_const,
          Measure.restrict_apply_univ, hlen]
  have hinv : (2 : ℝ≥0∞)⁻¹ * 2 = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  calc
    M = (2 : ℝ≥0∞)⁻¹ * (M+M) := by rw [← two_mul, ← mul_assoc, hinv, one_mul]
    _ ≤ (2 : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (2*w) * 2) := mul_le_mul_left' H _
    _ = _ := by rw [mul_comm (ENNReal.ofReal (2*w)) 2, ← mul_assoc, hinv, one_mul]

theorem coplanar_chart_half_shadow
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set (ℝ × E)} (hk : IsCompact K) (hc : Convex ℝ K)
    (hband : ∀ z ∈ K, z.1 ∈ Icc (-1 : ℝ) 1)
    {p q : E} (hp : ((-1 : ℝ),p) ∈ K) (hq : ((1 : ℝ),q) ∈ K)
    {A : ℝ} (hA : 0 ≤ A)
    (hshadow : ∀ n : E, ‖n‖ = 1 → ENNReal.ofReal A ≤
      (volume.prod volume) ((fun z : ℝ × E => (z.1, inner ℝ n z.2)) '' K))
    {ι : Type*} [Fintype ι] (u : ι → E) (hu : ∀ i, ‖u i‖ = 1)
    (B : ι → Set (ℝ × ℝ)) (hB : ∀ i, MeasurableSet (B i))
    (hcover : ∀ z ∈ K, ∃ i, (z.1, inner ℝ (u i) z.2) ∈ B i) :
    ENNReal.ofReal (A/2) ≤ ∑ i, (volume.prod volume) (B i) := by
  let Q : Set E := Prod.mk (0:ℝ) ⁻¹' K
  have hkQ : IsCompact Q := plank_compact_fiber hk 0
  have hnQ : Q.Nonempty := plank_fiber_nonempty hc hp hq (by norm_num [Set.mem_Icc])
  have hcQ : Convex ℝ Q := by
    intro x hx y hy a b ha hb hab
    change ((0:ℝ),x) ∈ K at hx
    change ((0:ℝ),y) ∈ K at hy
    have H := hc hx hy ha hb hab
    have he : a • ((0:ℝ),x) + b • ((0:ℝ),y) = (0,a • x + b • y) :=
      Prod.ext (by change a*0+b*0 = 0; ring) rfl
    rwa [he] at H
  apply coplanar_midsection_price hc hkQ hcQ hnQ (fun _ hx => hx) hp hq
    (div_nonneg hA (by norm_num)) _ u hu B hB hcover
  intro n hn
  let L (z : ℝ × E) := (z.1, inner ℝ n z.2)
  have hL : Continuous L := by dsimp [L]; fun_prop
  have hcv : Convex ℝ (L '' K) := by
    intro x hx y hy a b ha hb hab
    obtain ⟨x,hx,rfl⟩ := hx
    obtain ⟨y,hy,rfl⟩ := hy
    refine ⟨a • x + b • y, hc hx hy ha hb hab, Prod.ext rfl ?_⟩
    change inner ℝ n (a • x.2 + b • y.2) = a * inner ℝ n x.2 + b * inner ℝ n y.2
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hcont : ContinuousOn (fun x : E => inner ℝ n x) Q := by fun_prop
  obtain ⟨a,ha,hmax⟩ := hkQ.exists_isMaxOn hnQ hcont
  obtain ⟨b,hb,hmin⟩ := hkQ.exists_isMinOn hnQ hcont
  have hmid (x y : ℝ) (hx : ((0:ℝ),x) ∈ L '' K) (hy : ((0:ℝ),y) ∈ L '' K) :
      x-y ≤ inner ℝ n a - inner ℝ n b := by
    obtain ⟨⟨s,X⟩, hX, eX⟩ := hx
    obtain ⟨⟨t,Y⟩, hY, eY⟩ := hy
    have hs : s = 0 := congrArg Prod.fst eX
    have ht : t = 0 := congrArg Prod.fst eY
    have ex : inner ℝ n X = x := congrArg Prod.snd eX
    have ey : inner ℝ n Y = y := congrArg Prod.snd eY
    subst s
    subst t
    rw [← ex, ← ey]
    exact sub_le_sub (hmax (show X ∈ Q from hX)) (hmin (show Y ∈ Q from hY))
  have H := plank_shadow_midwidth_upper (hk.image hL) hcv
    (by rintro _ ⟨z,hz,rfl⟩; exact hband z hz)
    (p := inner ℝ n p) (q := inner ℝ n q) ⟨(-1,p),hp,rfl⟩ ⟨(1,q),hq,rfl⟩ hmid
  have H' := ENNReal.toReal_mono (by simp) ((hshadow n hn).trans H)
  have hdiff : 0 ≤ inner ℝ n a - inner ℝ n b := sub_nonneg.mpr (hmin ha)
  rw [ENNReal.toReal_ofReal hA, ENNReal.toReal_ofReal (mul_nonneg (by norm_num) hdiff)] at H'
  refine ⟨a, ha, b, hb, ?_⟩
  rw [inner_sub_right]
  linarith only [H']



end Problem

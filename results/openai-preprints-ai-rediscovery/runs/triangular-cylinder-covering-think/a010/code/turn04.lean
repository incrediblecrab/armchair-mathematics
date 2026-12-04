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

-- from e09/library/l00
private theorem triSep_pair_remainder
    (x y o f g c a b : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hc : 0 ≤ c) (hf : (1-y)^2-o ≤ f) (hg : (1-x)^2-o ≤ g)
    (hbal : f+c*y = g+c*x) :
    let E := (1-x-y)^2/2 + (2-x-y)*(x-y)^2/(2*(x+y))
    (1/2-x*y-o+E)*(|a|+|b|) ≤ f*|a|+g*|b|+c*|y*a+x*b| := by
  intro E
  have hs : 0 < x+y := add_pos hx hy
  have he : (1/2-x*y-o+E)*(x+y) =
      x*((1-y)^2-o)+y*((1-x)^2-o) := by
    dsimp [E]
    field_simp [hs.ne']
    ring
  have hm : (1/2-x*y-o+E)*(x+y) ≤ x*f+y*g := by
    rw [he]
    exact add_le_add (mul_le_mul_of_nonneg_left hf hx.le)
      (mul_le_mul_of_nonneg_left hg hy.le)
  have h₁ : |y*a| ≤ |y*a+x*b| + |x*b| := by
    simpa only [add_neg_cancel_right, abs_neg] using abs_add_le (y*a+x*b) (-(x*b))
  have h₂ : |x*b| ≤ |y*a+x*b| + |y*a| := by
    simpa only [add_comm (y*a) (x*b), add_neg_cancel_right, abs_neg] using
      abs_add_le (y*a+x*b) (-(y*a))
  rw [abs_mul, abs_of_nonneg hy.le, abs_mul, abs_of_nonneg hx.le] at h₁
  rw [abs_mul, abs_of_nonneg hx.le, abs_mul, abs_of_nonneg hy.le] at h₂
  have hp : 0 ≤ |y*a+x*b|+(y*|a|-x*|b|) := by linarith only [h₂]
  have hn : 0 ≤ |y*a+x*b|-(y*|a|-x*|b|) := by linarith only [h₁]
  have flux : (x*f+y*g)*(|a|+|b|) ≤
      (x+y)*(f*|a|+g*|b|+c*|y*a+x*b|) := by
    have H : f = g + c*(x-y) := by linarith only [hbal]
    rw [H]
    nlinarith only [mul_nonneg hc
      (add_nonneg (mul_nonneg hx.le hp) (mul_nonneg hy.le hn))]
  have bound := mul_le_mul_of_nonneg_right hm (add_nonneg (abs_nonneg a) (abs_nonneg b))
  by_contra! h
  have hh := mul_lt_mul_of_pos_left h hs
  nlinarith only [flux,bound,hh]

theorem triSep_opposite_caps_stability
    (x y p q f₁ f₂ f₃ f₄ c e a b d v : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hp : 0 < p) (hq : 0 < q)
    (hc : 0 ≤ c) (he : 0 ≤ e)
    (h₁ : (1-y)^2-p*q ≤ f₁) (h₂ : (1-x)^2-p*q ≤ f₂)
    (h₃ : (1-q)^2-x*y ≤ f₃) (h₄ : (1-p)^2-x*y ≤ f₄)
    (h₁₂ : f₁+c*y = f₂+c*x) (h₃₄ : f₃+e*q = f₄+e*p)
    (hdir : 0 < |a|+|b|+(|d|+|v|)) :
    let E := fun i j : ℝ => (1-i-j)^2/2 + (2-i-j)*(i-j)^2/(2*(i+j))
    let H := f₁*|a|+f₂*|b|+c*|y*a+x*b|+
      (f₃*|d|+f₄*|v|+e*|q*d+p*v|)
    1/2 + (E x y*(|a|+|b|)+E p q*(|d|+|v|))/(|a|+|b|+(|d|+|v|)) ≤
      x*y+p*q+H/(|a|+|b|+(|d|+|v|)) := by
  intro E H
  have hL := triSep_pair_remainder x y (p*q) f₁ f₂ c a b hx hy hc h₁ h₂ h₁₂
  have hR := triSep_pair_remainder p q (x*y) f₃ f₄ e d v hp hq he h₃ h₄ h₃₄
  change (1/2-x*y-p*q+E x y)*(|a|+|b|) ≤ _ at hL
  change (1/2-p*q-x*y+E p q)*(|d|+|v|) ≤ _ at hR
  let D := |a|+|b|+(|d|+|v|)
  let Z := E x y*(|a|+|b|)+E p q*(|d|+|v|)
  have hh : (1/2-x*y-p*q)*D + Z ≤ H := by
    dsimp only [H,D,Z]
    nlinarith only [hL,hR]
  have hd : 0 < D := hdir
  have hdiv : 1/2-x*y-p*q+Z/D ≤ H/D := by
    apply (le_div_iff₀ hd).mpr
    rwa [add_mul, div_mul_cancel₀ _ hd.ne']
  change 1/2 + Z/D ≤ x*y+p*q+H/D
  linarith only [hdiv]

theorem plankEvacuation_expansive_cells
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    (v : ι → E) (a : ι → ℝ) :
    let z := fun s : Finset ι => ∑ i ∈ s, v i
    ∃ C : Finset ι → Set E,
      (∀ s, IsClosed (C s)) ∧
      (∀ x : E, ∃ s, x ∈ C s) ∧
      (∀ s, ∀ x ∈ C s, ∀ i,
        ‖v i‖^2 / 2 ≤ |inner ℝ (v i) (x + z s) - a i|) ∧
      ∀ s t, ∀ x ∈ C s, ∀ y ∈ C t,
        ‖x - y‖^2 + ‖z s - z t‖^2 ≤ ‖(x + z s) - (y + z t)‖^2 := by
  classical
  intro z
  let F (s : Finset ι) (x : E) := ‖x + z s‖^2 - 2 * ∑ j ∈ s, a j
  let C (s : Finset ι) := {x : E | ∀ t : Finset ι, F t x ≤ F s x}
  have hc (s : Finset ι) : Continuous (F s) := by
    dsimp only [F]
    fun_prop
  have hz {s : Finset ι} {i : ι} (hi : i ∉ s) :
      z (insert i s) = z s + v i := by
    change (∑ j ∈ insert i s, v j) = (∑ j ∈ s, v j) + v i
    rw [Finset.sum_insert hi, add_comm]
  have increment {s : Finset ι} {i : ι} (hi : i ∉ s) (x : E) :
      F (insert i s) x = F s x +
        2 * (inner ℝ (v i) (x + z s) - a i) + ‖v i‖^2 := by
    unfold F
    rw [hz hi, ← add_assoc x (z s) (v i), norm_add_sq_real (x + z s) (v i),
      Finset.sum_insert hi, real_inner_comm (v i) (x + z s)]
    ring
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · intro s
    have he : C s = ⋂ t : Finset ι, {x : E | F t x ≤ F s x} := by
      ext x
      simp [C]
    rw [he]
    exact isClosed_iInter fun t => isClosed_le (hc t) (hc s)
  · intro x
    obtain ⟨s, _, hs⟩ := Finset.exists_max_image
      (Finset.univ : Finset (Finset ι)) (fun t => F t x) Finset.univ_nonempty
    exact ⟨s, fun t => hs t (Finset.mem_univ _)⟩
  · intro s x hx i
    by_cases hi : i ∈ s
    · let t := s.erase i
      have ht : i ∉ t := by simp [t]
      have he : insert i t = s := Finset.insert_erase hi
      have hF := increment ht x
      rw [he] at hF
      have hmax : F t x ≤ F s x := hx t
      have hzt : z s = z t + v i := by simpa only [he] using hz ht
      refine le_trans ?_ (le_abs_self _)
      rw [hzt, ← add_assoc x (z t) (v i), inner_add_right, real_inner_self_eq_norm_sq]
      linarith only [hF, hmax]
    · have hmax : F (insert i s) x ≤ F s x := hx _
      rw [increment hi x] at hmax
      refine le_trans ?_ (neg_le_abs _)
      linarith only [hmax]
  · intro s t x hx y hy
    have h₁ : F t x ≤ F s x := hx t
    have h₂ : F s y ≤ F t y := hy s
    simp only [F, norm_add_sq_real] at h₁ h₂
    have h : 0 ≤ inner ℝ (x - y) (z s - z t) := by
      simp only [inner_sub_left, inner_sub_right]
      linarith only [h₁, h₂]
    rw [show (x + z s) - (y + z t) = (x - y) + (z s - z t) by abel,
      norm_add_sq_real]
    linarith only [h]

private theorem plankEvacuation_transfer
    {E α : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [Fintype α] (μ : Measure E)
    (hμ : ∀ d : E, MeasurePreserving (fun x : E => x - d) μ μ)
    (d : α → E) (C : α → Set E) (hC : ∀ i, IsClosed (C i))
    {S T : Set E} (hS : MeasurableSet S)
    (hcover : ∀ x ∈ S, ∃ i, x ∈ C i)
    (hland : ∀ i, ∀ x ∈ S, x ∈ C i → x + d i ∈ T)
    (hsep : ∀ i j, ∀ x ∈ C i, ∀ y ∈ C j, x + d i = y + d j → d i = d j) :
    μ S ≤ μ T := by
  classical
  letI : Fintype (Set.range d) := (Set.finite_range d).fintype
  let A (v : Set.range d) :=
    S ∩ ⋃ i : {i : α // d i = v.val}, C i.val
  let B (v : Set.range d) := (fun x : E => x - v.val) ⁻¹' A v
  have hA (v : Set.range d) : MeasurableSet (A v) :=
    hS.inter (MeasurableSet.iUnion fun i => (hC i.val).measurableSet)
  have hB (v : Set.range d) : MeasurableSet (B v) :=
    (hA v).preimage (hμ v.val).measurable
  have hmass (v : Set.range d) : μ (B v) = μ (A v) :=
    (hμ v.val).measure_preimage (hA v).nullMeasurableSet
  have hAB : Pairwise (fun v w => Disjoint (B v) (B w)) := by
    intro v w hvw
    apply Set.disjoint_left.mpr
    intro x hx hy
    change x - v.val ∈ A v at hx
    change x - w.val ∈ A w at hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx.2
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy.2
    have he := hsep i.val j.val _ hi _ hj (by
      simp only [i.property, j.property, sub_add_cancel])
    apply hvw
    apply Subtype.ext
    simpa only [i.property, j.property] using he
  have hsrc : S ⊆ ⋃ v, A v := by
    intro x hx
    obtain ⟨i, hi⟩ := hcover x hx
    refine Set.mem_iUnion.mpr ⟨⟨d i, i, rfl⟩, hx, ?_⟩
    exact Set.mem_iUnion.mpr ⟨⟨i, rfl⟩, hi⟩
  have hdst : (⋃ v, B v) ⊆ T := by
    intro x hx
    obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hx
    change x - v.val ∈ A v at hv
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hv.2
    simpa only [i.property, sub_add_cancel] using hland i.val _ hv.1 hi
  calc
    μ S ≤ μ (⋃ v, A v) := measure_mono hsrc
    _ ≤ ∑' v, μ (A v) := measure_iUnion_le _
    _ = ∑' v, μ (B v) := tsum_congr fun v => (hmass v).symm
    _ = μ (⋃ v, B v) := (measure_iUnion hAB hB).symm
    _ ≤ μ T := measure_mono hdst

theorem plankEvacuation_convex_slice_reserve
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    (μ : Measure E)
    (hμ : ∀ d : E, MeasurePreserving (fun x : E => x - d) μ μ)
    {K : Set E} (hc : IsCompact K) (hK : Convex ℝ K)
    (u p : ι → E) (l w a : ι → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (hl : ∀ i, 0 ≤ l i) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i ≤ 1) (hp : ∀ i, p i ∈ K)
    (hq : ∀ i, p i + l i • u i ∈ K) :
    μ ((fun x : E => (1 - ∑ i, w i) • x) '' K) ≤
      μ {x ∈ K | ∀ i, w i * l i / 2 ≤ |inner ℝ (u i) x - a i|} := by
  classical
  let δ := 1 - ∑ i, w i
  let r := fun i => w i * l i
  let v := fun i => r i • u i
  let z := fun s : Finset ι => ∑ i ∈ s, v i
  let b := ∑ i, w i • p i
  let q := fun i => p i + l i • u i
  have hδ : 0 ≤ δ := sub_nonneg.mpr hs
  have hsum (s : Finset ι) :
      b + z s = ∑ i, w i • (if i ∈ s then q i else p i) := by
    have hf : Finset.univ.filter (fun i : ι => i ∈ s) = s := by ext; simp
    have he : (∑ i, if i ∈ s then v i else 0) = z s := by
      calc
        _ = ∑ i ∈ Finset.univ.filter (fun i : ι => i ∈ s), v i := by
          rw [Finset.sum_filter]
        _ = z s := by rw [hf]
    dsimp only [b]
    rw [← he, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ s <;> simp [hi, q, v, r, smul_add, smul_smul]
  have hstay (s : Finset ι) (x : E) (hx : x ∈ K) : δ • x + (b + z s) ∈ K := by
    let W : Option ι → ℝ
      | none => δ
      | some i => w i
    let Q : Option ι → E
      | none => x
      | some i => if i ∈ s then q i else p i
    have hW : ∑ j, W j = 1 := by
      rw [Fintype.sum_option]
      dsimp [W, δ]
      ring
    have hW₀ (j : Option ι) : 0 ≤ W j := by
      cases j with
      | none => exact hδ
      | some i => exact hw i
    have hQ (j : Option ι) : Q j ∈ K := by
      cases j with
      | none => exact hx
      | some i =>
        by_cases hi : i ∈ s
        · simpa only [Q, if_pos hi, q] using hq i
        · simpa only [Q, if_neg hi] using hp i
    have H : (∑ j, W j • Q j) ∈ K :=
      hK.sum_mem (fun j _ => hW₀ j) hW (fun j _ => hQ j)
    rw [hsum]
    simpa only [Fintype.sum_option, W, Q, add_comm] using H
  obtain ⟨C, hcl, hcov, hout, hsep⟩ :=
    plankEvacuation_expansive_cells v (fun i => r i * a i)
  change μ ((fun x : E => δ • x) '' K) ≤ _
  apply plankEvacuation_transfer μ hμ (fun s => b + z s)
    (fun s => (fun x : E => x + b) ⁻¹' C s)
  · exact fun s => (hcl s).preimage (continuous_id.add continuous_const)
  · exact (hc.image (continuous_const.smul continuous_id)).measurableSet
  · exact fun x _ => hcov (x + b)
  · intro s x hx hcell
    obtain ⟨k, hk, rfl⟩ := hx
    refine ⟨hstay s k hk, ?_⟩
    intro i
    have H : ‖v i‖^2 / 2 ≤
        |inner ℝ (v i) ((δ • k + b) + z s) - r i * a i| :=
      hout s _ hcell i
    have hr : 0 ≤ r i := mul_nonneg (hw i) (hl i)
    change r i / 2 ≤ |inner ℝ (u i) (δ • k + (b + z s)) - a i|
    rcases eq_or_lt_of_le hr with he | hpos
    · rw [← he, zero_div]
      exact abs_nonneg _
    · simp only [v, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, hu i, mul_one,
        real_inner_smul_left, ← mul_sub, abs_mul, add_assoc] at H
      by_contra! hbad
      have Hbad := mul_lt_mul_of_pos_left hbad hpos
      nlinarith only [H, Hbad]
  · intro s t x hx y hy he
    have H := hsep s t (x + b) hx (y + b) hy
    change ‖(x + b) - (y + b)‖^2 + ‖z s - z t‖^2 ≤
      ‖((x + b) + z s) - ((y + b) + z t)‖^2 at H
    have he' : (x + b) + z s = (y + b) + z t := by
      simpa only [add_assoc] using he
    rw [he', sub_self, norm_zero] at H
    have hd : z s = z t := by
      by_contra hn
      have hpos := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn))
      linarith only [H, hpos, sq_nonneg ‖(x + b) - (y + b)‖]
    change b + z s = b + z t
    rw [hd]

private theorem plankEvacuation_dilation_mono
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) (hμ : ∀ d : E, MeasurePreserving (fun x : E => x - d) μ μ)
    {K : Set E} (hc : IsCompact K) (hK : Convex ℝ K)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    μ ((fun x : E => a • x) '' K) ≤ μ ((fun x : E => b • x) '' K) := by
  rcases K.eq_empty_or_nonempty with he | ⟨p, hp⟩
  · simp [he]
  by_cases hb : b = 0
  · have he : a = b := le_antisymm hab (by simpa only [hb] using ha)
    rw [he]
  have hb' : 0 < b := lt_of_le_of_ne (ha.trans hab) (Ne.symm hb)
  let d := (b-a) • p
  let T := (fun x : E => b • x) '' K
  have hm : MeasurableSet T := (hc.image (continuous_const.smul continuous_id)).measurableSet
  calc
    _ ≤ μ ((fun x : E => x - (-d)) ⁻¹' T) := by
      apply measure_mono
      rintro _ ⟨x, hx, rfl⟩
      change a • x - -d ∈ T
      rw [sub_neg_eq_add]
      have ht : 0 ≤ a/b := div_nonneg ha hb'.le
      have ht' : a/b ≤ 1 := (div_le_one hb').mpr hab
      refine ⟨(a/b) • x + (1-a/b) • p,
        hK hx hp ht (sub_nonneg.mpr ht') (by ring), ?_⟩
      have he : b*(a/b) = a := by field_simp
      have he' : b*(1-a/b) = b-a := by rw [mul_sub, mul_one, he]
      change b • ((a/b) • x + (1-a/b) • p) = a • x + (b-a) • p
      rw [smul_add, smul_smul, smul_smul, he, he']
    _ = _ := (hμ (-d)).measure_preimage hm.nullMeasurableSet

theorem plankEvacuation_localized_open_reserve
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) (hμ : ∀ d : E, MeasurePreserving (fun x : E => x - d) μ μ)
    {K U : Set E} (hc : IsCompact K) (hK : Convex ℝ K) (hU : IsOpen U)
    (u p : ι → E) (l w a : ι → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hu : ∀ i, ‖u i‖ = 1) (hl : ∀ i, 0 ≤ l i) (hw : ∀ i, 0 ≤ w i)
    (hbudget : ∀ s : Finset ι, δ + ∑ i ∈ s, w i ≤ 1)
    (hp : ∀ i, p i ∈ K) (hq : ∀ i, p i + l i • u i ∈ K)
    (hcover : ∀ x ∈ K, x ∈ U ∨ ∃ i, |inner ℝ (u i) x - a i| < w i * l i / 2) :
    μ ((fun x : E => δ • x) '' K) ≤ μ (K ∩ U) := by
  classical
  let D (i : ι) := {x : E | |inner ℝ (u i) x - a i| < w i * l i / 2}
  have hD (i : ι) : IsOpen (D i) := by
    apply isOpen_lt <;> fun_prop
  have hcov : K \ U ⊆ ⋃ i, D i := fun x hx =>
    Set.mem_iUnion.mpr ((hcover x hx.1).resolve_left hx.2)
  have hcompact : IsCompact (K \ U) := hc.inter_right hU.isClosed_compl
  obtain ⟨s, hs⟩ := hcompact.elim_finite_subcover D hD hcov
  let W := ∑ i : ↥s, w i.val
  have hW : W = ∑ i ∈ s, w i := Finset.sum_coe_sort s w
  have hd : δ ≤ 1-W := by linarith only [hW, hbudget s]
  have hsW : W ≤ 1 := by linarith
  have H := plankEvacuation_convex_slice_reserve μ hμ hc hK
    (fun i : ↥s => u i.val) (fun i : ↥s => p i.val)
    (fun i : ↥s => l i.val) (fun i : ↥s => w i.val) (fun i : ↥s => a i.val)
    (fun i => hu _) (fun i => hl _) (fun i => hw _) hsW (fun i => hp _) (fun i => hq _)
  apply (plankEvacuation_dilation_mono μ hμ hc hK hδ hd).trans
  apply H.trans
  apply measure_mono
  intro x hx
  refine ⟨hx.1, ?_⟩
  by_contra hn
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs ⟨hx.1, hn⟩)
  obtain ⟨his, hxi⟩ := Set.mem_iUnion.mp hi
  exact (not_lt_of_ge (hx.2 ⟨i, his⟩)) hxi

theorem plankEvacuation_stack_intercept_budget
    {E J ι ρ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype J] [Fintype ρ]
    (μ : Measure E) (hμ : ∀ d : E, MeasurePreserving (fun x : E => x - d) μ μ)
    (K : J → Set E) (t δ : J → ℝ) (v : ρ → E) (B : ρ → Set E)
    (u p : J → ι → E) (l w a : J → ι → ℝ)
    (hc : ∀ j, IsCompact (K j)) (hK : ∀ j, Convex ℝ (K j))
    (hB : ∀ i, IsOpen (B i)) (hδ : ∀ j, 0 ≤ δ j)
    (hu : ∀ j i, ‖u j i‖ = 1) (hl : ∀ j i, 0 ≤ l j i) (hw : ∀ j i, 0 ≤ w j i)
    (hbudget : ∀ j (s : Finset ι), δ j + ∑ i ∈ s, w j i ≤ 1)
    (hp : ∀ j i, p j i ∈ K j) (hq : ∀ j i, p j i + l j i • u j i ∈ K j)
    (hcover : ∀ j, ∀ x ∈ K j,
      (∃ i, x - t j • v i ∈ B i) ∨
      ∃ k, |inner ℝ (u j k) x - a j k| < w j k * l j k / 2) :
    ∑ j, μ ((fun x : E => δ j • x) '' K j) ≤
      ∑ i, ∑ j, μ (B i ∩ {y : E | y + t j • v i ∈ K j}) := by
  classical
  let U (j : J) := ⋃ i, (fun x : E => x - t j • v i) ⁻¹' B i
  let F (i : ρ) (j : J) := B i ∩ {y : E | y + t j • v i ∈ K j}
  have hU (j : J) : IsOpen (U j) :=
    isOpen_iUnion fun i => (hB i).preimage (continuous_id.sub continuous_const)
  have hF (i : ρ) (j : J) : MeasurableSet (F i j) :=
    (hB i).measurableSet.inter ((hc j).measurableSet.preimage
      (continuous_id.add (continuous_const (y := t j • v i))).measurable)
  have hres (j : J) : μ ((fun x : E => δ j • x) '' K j) ≤ μ (K j ∩ U j) := by
    apply plankEvacuation_localized_open_reserve μ hμ (hc j) (hK j) (hU j)
      (u j) (p j) (l j) (w j) (a j) (hδ j) (hu j) (hl j) (hw j) (hbudget j)
      (hp j) (hq j)
    intro x hx
    rcases hcover j x hx with H | H
    · exact Or.inl (Set.mem_iUnion.mpr H)
    · exact Or.inr H
  have hcut (j : J) :
      K j ∩ U j ⊆ ⋃ i, (fun x : E => x - t j • v i) ⁻¹' F i j := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx.2
    refine Set.mem_iUnion.mpr ⟨i, hi, ?_⟩
    change x - t j • v i + t j • v i ∈ K j
    simpa only [sub_add_cancel] using hx.1
  calc
    _ ≤ ∑ j, ∑ i, μ (F i j) := by
      apply Finset.sum_le_sum
      intro j _
      calc
        _ ≤ μ (K j ∩ U j) := hres j
        _ ≤ μ (⋃ i, (fun x : E => x - t j • v i) ⁻¹' F i j) := measure_mono (hcut j)
        _ ≤ ∑ i, μ ((fun x : E => x - t j • v i) ⁻¹' F i j) := by
          simpa only [tsum_fintype] using
            (measure_iUnion_le (μ := μ) (fun i => (fun x : E => x - t j • v i) ⁻¹' F i j))
        _ = _ := Finset.sum_congr rfl fun i _ =>
          (hμ _).measure_preimage (hF i j).nullMeasurableSet
    _ = _ := Finset.sum_comm

theorem plankEvacuation_eroded_reserve
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    (μ : Measure E) (hμ : ∀ d : E, MeasurePreserving (fun x : E => x - d) μ μ)
    {K S : Set E} (hS : MeasurableSet S) (v : ι → E) (a : ι → ℝ)
    (hstay : ∀ x ∈ S, ∀ s : Finset ι, x + (∑ i ∈ s, v i) ∈ K) :
    μ S ≤ μ {x ∈ K | ∀ i, ‖v i‖^2 / 2 ≤ |inner ℝ (v i) x - a i|} := by
  classical
  let z (s : Finset ι) := ∑ i ∈ s, v i
  obtain ⟨C, hcl, hcov, hout, hsep⟩ := plankEvacuation_expansive_cells v a
  apply plankEvacuation_transfer μ hμ z C hcl hS
  · exact fun x _ => hcov x
  · exact fun s x hx hcell => ⟨hstay x hx s, hout s x hcell⟩
  · intro s t x hx y hy he
    have H := hsep s t x hx y hy
    change ‖x - y‖^2 + ‖z s - z t‖^2 ≤ ‖(x + z s) - (y + z t)‖^2 at H
    rw [he, sub_self, norm_zero] at H
    by_contra hn
    have hp := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn))
    linarith only [H, hp, sq_nonneg ‖x - y‖]

open scoped ENNReal

theorem plankEvacuation_residual_stack_price
    {E J ι ρ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype J] [Fintype ι] [Fintype ρ]
    (μ : Measure E) (hμ : ∀ d : E, MeasurePreserving (fun x : E => x - d) μ μ)
    (K S : J → Set E) (v : J → ι → E) (a : J → ι → ℝ)
    (d : J → ρ → E) (B : ρ → Set E) (w : J → ℝ≥0∞) (q : ρ → ℝ≥0∞)
    (hK : ∀ j, MeasurableSet (K j)) (hS : ∀ j, MeasurableSet (S j))
    (hB : ∀ i, MeasurableSet (B i))
    (hstay : ∀ j, ∀ x ∈ S j, ∀ s : Finset ι, x + (∑ k ∈ s, v j k) ∈ K j) :
    let R (j : J) := {x ∈ K j | ∀ k, ‖v j k‖^2 / 2 ≤ |inner ℝ (v j k) x - a j k|}
    (∀ j, ∀ x ∈ R j, ∃ i, x - d j i ∈ B i) →
    (∀ i, ∀ y ∈ B i,
      (∑ j, (R j).indicator (fun _ => w j) (y + d j i)) ≤ q i) →
    ∑ j, w j * μ (S j) ≤ ∑ i, q i * μ (B i) := by
  classical
  intro R hcover hcap
  have hmR (j : J) : MeasurableSet (R j) := by
    have he : R j = K j ∩ ⋂ k : ι,
        {x : E | ‖v j k‖^2 / 2 ≤ |inner ℝ (v j k) x - a j k|} := by
      ext x
      simp only [R, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [he]
    apply (hK j).inter
    apply MeasurableSet.iInter
    intro k
    have hc : IsClosed {x : E | ‖v j k‖^2 / 2 ≤ |inner ℝ (v j k) x - a j k|} :=
      isClosed_le continuous_const (by fun_prop)
    exact hc.measurableSet
  let D (i : ρ) (j : J) := B i ∩ (fun y : E => y + d j i) ⁻¹' R j
  have hmD (i : ρ) (j : J) : MeasurableSet (D i j) :=
    (hB i).inter ((hmR j).preimage
      (continuous_id.add (continuous_const (y := d j i))).measurable)
  have hrow (j : J) : μ (S j) ≤ ∑ i, μ (D i j) := by
    calc
      _ ≤ μ (R j) :=
        plankEvacuation_eroded_reserve μ hμ (hS j) (v j) (a j) (hstay j)
      _ ≤ μ (⋃ i, (fun x : E => x - d j i) ⁻¹' D i j) := by
        apply measure_mono
        intro x hx
        obtain ⟨i, hi⟩ := hcover j x hx
        refine Set.mem_iUnion.mpr ⟨i, hi, ?_⟩
        change x - d j i + d j i ∈ R j
        simpa only [sub_add_cancel] using hx
      _ ≤ ∑ i, μ ((fun x : E => x - d j i) ⁻¹' D i j) := by
        simpa only [tsum_fintype] using
          (measure_iUnion_le (μ := μ) (fun i => (fun x : E => x - d j i) ⁻¹' D i j))
      _ = _ := Finset.sum_congr rfl fun i _ =>
        (hμ _).measure_preimage (hmD i j).nullMeasurableSet
  have hcol (i : ρ) : (∑ j, w j * μ (D i j)) ≤ q i * μ (B i) := by
    let f (j : J) := (D i j).indicator (fun _ => w j)
    have hf (j : J) : Measurable (f j) := measurable_const.indicator (hmD i j)
    have hsum (s : Finset J) :
        (∫⁻ y, ∑ j ∈ s, f j y ∂μ) = ∑ j ∈ s, ∫⁻ y, f j y ∂μ := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih =>
        simp only [Finset.sum_insert hj, lintegral_add_left (hf j), ih]
    have hfi (j : J) : (∫⁻ y, f j y ∂μ) = w j * μ (D i j) := by
      simp [f, lintegral_indicator (hmD i j), hmD i j]
    have hpoint (y : E) : (∑ j, f j y) ≤ (B i).indicator (fun _ => q i) y := by
      by_cases hy : y ∈ B i
      · rw [Set.indicator_of_mem hy]
        apply le_trans ?_ (hcap i y hy)
        apply Finset.sum_le_sum
        intro j _
        by_cases hr : y + d j i ∈ R j <;> simp [f, D, Set.indicator, hy, hr]
      · simp [f, D, Set.indicator, hy]
    calc
      _ = ∑ j, ∫⁻ y, f j y ∂μ := Finset.sum_congr rfl fun j _ => (hfi j).symm
      _ = (∫⁻ y, ∑ j, f j y ∂μ) := (hsum Finset.univ).symm
      _ ≤ ∫⁻ y, (B i).indicator (fun _ => q i) y ∂μ := lintegral_mono hpoint
      _ = _ := by simp [lintegral_indicator (hB i), hB i]
  calc
    _ ≤ ∑ j, w j * (∑ i, μ (D i j)) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_left' (hrow j) _
    _ = ∑ i, ∑ j, w j * μ (D i j) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun i _ => hcol i



end Problem

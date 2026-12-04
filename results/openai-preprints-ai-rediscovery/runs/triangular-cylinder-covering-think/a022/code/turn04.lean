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

-- from e13/library/l00
theorem mesh_refinement_of_open_convex_cover
    {K : Set Space} (hK : IsCompact K) {k : ℕ} (d : Fin k → Cylinder)
    (hd : Covers K d) (hreg : ∀ i, IsOpen (d i).carrier ∧ Convex ℝ (d i).carrier) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (n : ℕ) (S : Fin n → Set Space), (∀ j, (K ∩ S j).Nonempty) →
        (∀ j, ∀ x ∈ S j, ∀ y ∈ S j, dist x y < ε) →
        ∃ label : Fin n → Fin k,
          let G := fun i : Fin k =>
            convexHull ℝ (⋃ j : {j : Fin n // label j = i}, S j.val)
          (∀ i, G i ⊆ (d i).carrier) ∧ (∑ i, shadowArea (G i) (d i).axis) ≤ totalArea d := by
  classical
  have hcov : K ⊆ ⋃ i, (d i).carrier := fun x hx => Set.mem_iUnion.mpr (hd x hx)
  obtain ⟨ε,hε,hball⟩ := lebesgue_number_lemma_of_metric hK (fun i => (hreg i).1) hcov
  refine ⟨ε,hε,?_⟩
  intro n S hmeet hsmall
  have hassign (j : Fin n) : ∃ i, S j ⊆ (d i).carrier := by
    obtain ⟨x, hxK, hxS⟩ := hmeet j
    obtain ⟨i, hi⟩ := hball x hxK
    exact ⟨i, fun y hy => hi (Metric.mem_ball.mpr (hsmall j y hy x hxS))⟩
  choose label hl using hassign
  let G (i : Fin k) := convexHull ℝ (⋃ j : {j : Fin n // label j = i}, S j.val)
  have hG (i : Fin k) : G i ⊆ (d i).carrier := by
    apply convexHull_min _ (hreg i).2
    apply Set.iUnion_subset
    intro j
    simpa only [j.property] using hl j.val
  have hprice (i : Fin k) : shadowArea (G i) (d i).axis ≤ area (d i).base := by
    apply ENNReal.toReal_mono (d i).finite_area
    apply measure_mono
    rintro _ ⟨x,hx,rfl⟩
    have H := hG i hx
    rwa [quarterGrid_carrier_eq_preimage] at H
  have hsum : (∑ i, shadowArea (G i) (d i).axis) ≤ ∑ i, area (d i).base :=
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => hprice i)
  exact ⟨label,hG,hsum⟩

-- from e14/library/l00
section
open scoped Classical

private theorem motif_two_projection_injective (u v : Space)
    (hn : ∀ t : ℝ, u ≠ t • v) :
    Function.Injective (fun x : Space => (projection u x, projection v x)) := by
  intro x y h
  have diff (w : Space) (hw : projection w x = projection w y) :
      x - y = (inner ℝ w x - inner ℝ w y) • w := by
    calc
      x - y = (projection w x - projection w y) + (inner ℝ w x - inner ℝ w y) • w := by
        unfold projection
        rw [sub_smul]
        abel
      _ = _ := by rw [hw, sub_self, zero_add]
  have hu := diff u (congrArg Prod.fst h)
  have hv := diff v (congrArg Prod.snd h)
  by_cases hz : inner ℝ u x - inner ℝ u y = 0
  · exact sub_eq_zero.mp (by simpa only [hz, zero_smul] using hu)
  · exfalso
    apply hn ((inner ℝ u x - inner ℝ u y)⁻¹ * (inner ℝ v x - inner ℝ v y))
    simpa only [smul_smul, inv_mul_cancel₀ hz, one_smul] using
      congrArg (fun z : Space => (inner ℝ u x - inner ℝ u y)⁻¹ • z) (hu.symm.trans hv)

private theorem motif_collision_budget {m : ℕ} (f : Fin m → Space → Space)
    (hf : ∀ i j, i ≠ j → Function.Injective (fun x => (f i x, f j x)))
    (s : Finset Space) :
    2 * (∑ i, (s.card - (s.image (f i)).card)) ≤ s.card * (s.card - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    let B := Finset.univ.filter (fun i : Fin m => f i a ∈ s.image (f i))
    have hB (i : Fin m) : i ∈ B ↔ f i a ∈ s.image (f i) := by simp [B]
    have hex (i : Fin m) : ∃ y, i ∈ B → y ∈ s ∧ f i y = f i a := by
      by_cases hi : i ∈ B
      · obtain ⟨y, hy, he⟩ := Finset.mem_image.mp ((hB i).mp hi)
        exact ⟨y, fun _ => ⟨hy, he⟩⟩
      · exact ⟨a, fun h => (hi h).elim⟩
    choose g hg using hex
    have hinj : Set.InjOn g (↑B : Set (Fin m)) := by
      intro i hi j hj hij
      by_contra hn
      have ei := (hg i hi).2
      have ej := (hg j hj).2
      rw [← hij] at ej
      have he : g i = a := hf i j hn (Prod.ext ei ej)
      exact ha (he ▸ (hg i hi).1)
    have hcard : B.card ≤ s.card := by
      calc
        B.card = (B.image g).card := by
          first | exact (Finset.card_image_of_injOn hinj).symm | exact (Finset.card_image_iff.mpr hinj).symm
        _ ≤ _ := Finset.card_le_card (by
          intro y hy
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
          exact (hg i hi).1)
    have hstep (i : Fin m) :
        (insert a s).card - ((insert a s).image (f i)).card =
          (s.card - (s.image (f i)).card) + (if i ∈ B then 1 else 0) := by
      have hle : (s.image (f i)).card ≤ s.card := Finset.card_image_le
      rw [Finset.card_insert_of_notMem ha, Finset.image_insert]
      by_cases hi : i ∈ B
      · rw [if_pos hi, Finset.insert_eq_of_mem ((hB i).mp hi)] <;> omega
      · have hm : f i a ∉ s.image (f i) := fun h => hi ((hB i).mpr h)
        rw [if_neg hi, Finset.card_insert_of_notMem hm] <;> omega
    have hones : (∑ i : Fin m, if i ∈ B then 1 else 0) = B.card := by
      have he : Finset.univ.filter (fun i : Fin m => i ∈ B) = B := by ext i; simp
      calc
        _ = ∑ i ∈ Finset.univ.filter (fun i : Fin m => i ∈ B), (1 : ℕ) := by rw [Finset.sum_filter]
        _ = _ := by simp [he]
    calc
      _ = 2 * (∑ i, (s.card - (s.image (f i)).card)) + 2 * B.card := by
        simp_rw [hstep]
        rw [Finset.sum_add_distrib, hones, Nat.mul_add]
      _ ≤ s.card * (s.card - 1) + 2 * s.card := Nat.add_le_add ih (Nat.mul_le_mul_left 2 hcard)
      _ = _ := by
        rw [Finset.card_insert_of_notMem ha]
        cases s.card <;> simp [Nat.succ_eq_add_one] <;> ring

private theorem motif_fractional_charge {m : ℕ} (f : Fin m → Space → Space)
    (g : Fin m → Space → ℝ) (s : Finset Space) (q : ℝ)
    (hg : ∀ i p, g i p ≤ q) (hcov : ∀ x ∈ s, 1 ≤ ∑ i, g i (f i x)) :
    (s.card : ℝ) ≤ (∑ i, ∑ p ∈ s.image (f i), g i p) +
      (((∑ i, (s.card - (s.image (f i)).card)) : ℕ) : ℝ) * q := by
  classical
  have hsingle (i : Fin m) (t : Finset Space) :
      (∑ x ∈ t, g i (f i x)) ≤ (∑ p ∈ t.image (f i), g i p) +
        ((t.card : ℝ) - ((t.image (f i)).card : ℝ)) * q := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert x t hx ih =>
      rw [Finset.sum_insert hx, Finset.card_insert_of_notMem hx, Finset.image_insert]
      by_cases hm : f i x ∈ t.image (f i)
      · rw [Finset.insert_eq_of_mem hm]
        push_cast
        linarith only [ih, hg i (f i x)]
      · rw [Finset.sum_insert hm, Finset.card_insert_of_notMem hm]
        push_cast
        linarith only [ih]
  calc
    (s.card : ℝ) = ∑ _x ∈ s, (1 : ℝ) := by simp
    _ ≤ ∑ x ∈ s, ∑ i, g i (f i x) := Finset.sum_le_sum hcov
    _ = ∑ i, ∑ x ∈ s, g i (f i x) := Finset.sum_comm
    _ ≤ ∑ i, ((∑ p ∈ s.image (f i), g i p) + (((s.card - (s.image (f i)).card : ℕ) : ℝ) * q)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [Nat.cast_sub (Finset.card_image_le : (s.image (f i)).card ≤ s.card)]
      exact hsingle i s
    _ = _ := by rw [Finset.sum_add_distrib, Nat.cast_sum, Finset.sum_mul]

theorem motif_seven_fractional_barrier {m : ℕ} (u : Fin m → Space)
    (hn : ∀ i j, i ≠ j → ∀ t : ℝ, u i ≠ t • u j)
    (s : Finset Space) (hs : s.card = 7) (g : Fin m → Space → ℝ)
    (hg : ∀ i p, g i p ≤ 1/7)
    (hcov : ∀ x ∈ s, 1 ≤ ∑ i, g i (projection (u i) x)) :
    4 ≤ ∑ i, ∑ p ∈ s.image (projection (u i)), g i p := by
  have hb := motif_collision_budget (fun i => projection (u i))
    (fun i j h => motif_two_projection_injective _ _ (hn i j h)) s
  have hc := motif_fractional_charge (fun i => projection (u i)) g s (1/7) hg hcov
  rw [hs] at hb hc
  have hL : (∑ i, (7 - (s.image (projection (u i))).card)) ≤ 21 := by omega
  have hR : ((∑ i, (7 - (s.image (projection (u i))).card) : ℕ) : ℝ) ≤ 21 := by
    exact_mod_cast hL
  linarith only [hR, hc]

end

open scoped ENNReal

theorem compact_cover_stable_cores
    {K : Set Space} (hK : IsCompact K) {m : ℕ} (c : Fin m → Cylinder)
    (hc : Covers K c) (hopen : ∀ i, IsOpen (c i).carrier) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ S : Fin m → Set Space,
      (∀ i, IsCompact (S i) ∧ S i ⊆ K) ∧ K ⊆ ⋃ i, S i ∧
      ∀ i (v : Space), ‖v‖ = 1 → dist v (c i).axis < δ →
        projection v '' S i ⊆ projection v '' (c i).base := by
  classical
  have hcov : K ⊆ ⋃ i, (c i).carrier :=
    fun x hx => Set.mem_iUnion.mpr (hc x hx)
  obtain ⟨ε, hε, hball⟩ := lebesgue_number_lemma_of_metric hK hopen hcov
  let S (i : Fin m) : Set Space :=
    K ∩ ⋂ y : {y : Space // y ∉ (c i).carrier}, {x : Space | ε ≤ dist x y.val}
  have hcompact (i : Fin m) : IsCompact (S i) := by
    apply hK.inter_right
    apply isClosed_iInter
    intro y
    exact isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hcover : K ⊆ ⋃ i, S i := by
    intro x hx
    obtain ⟨i, hi⟩ := hball x hx
    refine Set.mem_iUnion.mpr ⟨i, hx, Set.mem_iInter.mpr fun y => ?_⟩
    change ε ≤ dist x y.val
    by_contra! h
    exact y.property (hi (Metric.mem_ball.mpr (by simpa only [dist_comm] using h)))
  have hsafe (i : Fin m) {x y : Space} (hx : x ∈ S i) (hy : dist y x < ε) :
      y ∈ (c i).carrier := by
    by_contra hn
    have H : ε ≤ dist x y := Set.mem_iInter.mp hx.2 ⟨y, hn⟩
    rw [dist_comm] at H
    exact (not_lt_of_ge H) hy
  obtain ⟨r, hr⟩ : ∃ r : ℝ, K ⊆ Metric.ball (0 : Space) r :=
    hK.isBounded.subset_ball 0
  let R : ℝ := |r| + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hnorm {x : Space} (hx : x ∈ K) : ‖x‖ ≤ R := by
    have H : ‖x‖ < r := by simpa using Metric.mem_ball.mp (hr hx)
    dsimp [R]
    linarith [le_abs_self r]
  refine ⟨min (1/2) (ε/(2*R)), lt_min (by norm_num) (by positivity), S,
    fun i => ⟨hcompact i, fun _ hx => hx.1⟩, hcover, ?_⟩
  intro i v hv hnear
  let u := (c i).axis
  have hu : ‖u‖ = 1 := (c i).unit_axis
  have huu : inner ℝ u u = 1 := by simp [hu]
  have hnear' : dist v u < min (1/2) (ε/(2*R)) := hnear
  have hd₁ : ‖v-u‖ < 1/2 := by
    simpa only [dist_eq_norm] using (lt_min_iff.mp hnear').1
  have hd₂ : ‖u-v‖ < ε/(2*R) := by
    rw [← dist_eq_norm, dist_comm]
    exact (lt_min_iff.mp hnear').2
  have hinner : |inner ℝ u v - 1| ≤ ‖v-u‖ := by
    simpa only [inner_sub_right, huu, hu, one_mul] using
      (abs_real_inner_le_norm u (v-u))
  have hhalf : 1/2 ≤ inner ℝ u v := by
    linarith only [(abs_le.mp hinner).1, hd₁]
  have hpos : 0 < inner ℝ u v := by linarith
  rintro _ ⟨x, hx, rfl⟩
  let t := inner ℝ u x / inner ℝ u v
  let b := x - t • v
  have ht : |t| ≤ 2*R := by
    have H : |inner ℝ u x| ≤ R := by
      exact (by simpa only [hu, one_mul] using abs_real_inner_le_norm u x :
        |inner ℝ u x| ≤ ‖x‖).trans (hnorm hx.1)
    dsimp [t]
    rw [abs_div, abs_of_pos hpos]
    apply (div_le_iff₀ hpos).mpr
    nlinarith only [H, mul_nonneg hR.le (sub_nonneg.mpr hhalf)]
  have hbperp : inner ℝ u b = 0 := by
    dsimp only [b, t]
    rw [inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ hpos.ne', sub_self]
  have hmove : dist (b + t • u) x < ε := by
    have he : b + t • u - x = t • (u-v) := by
      dsimp only [b]
      rw [smul_sub]
      abel
    rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs]
    calc
      |t| * ‖u-v‖ ≤ (2*R) * ‖u-v‖ :=
        mul_le_mul_of_nonneg_right ht (norm_nonneg _)
      _ < ε := by
        linarith only [(lt_div_iff₀ (by positivity : 0 < 2*R)).mp hd₂]
  have hb : b ∈ (c i).base := by
    have H := hsafe i hx hmove
    rw [quarterGrid_carrier_eq_preimage] at H
    change projection u (b + t • u) ∈ (c i).base at H
    simpa only [projection, inner_add_right, real_inner_smul_right, huu,
      hbperp, zero_add, mul_one, add_sub_cancel_right] using H
  refine ⟨b, hb, ?_⟩
  change projection v (x - t • v) = projection v x
  simp only [projection, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hv, one_pow, mul_one, sub_smul]
  abel

private theorem stable_projection_lipschitz {u : Space} (hu : ‖u‖ = 1) :
    LipschitzWith 1 (projection u) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  have he : projection u x - projection u y = projection u (x-y) := by
    simp only [projection, inner_sub_right, sub_smul]
    abel
  rw [he]
  let z := x-y
  change ‖projection u z‖ ≤ ‖z‖
  have hsq : ‖projection u z‖^2 = ‖z‖^2 - (inner ℝ u z)^2 := by
    rw [projection, norm_sub_sq_real, real_inner_smul_right, real_inner_comm z u,
      norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  nlinarith only [hsq, norm_nonneg z, sq_nonneg (inner ℝ u z)]

private theorem stable_contraction_price {X Y : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : X → Y} (hf : LipschitzWith 1 f) (S : Set X) :
    Measure.euclideanHausdorffMeasure 2 (f '' S) ≤
      Measure.euclideanHausdorffMeasure 2 S := by
  have H : Measure.hausdorffMeasure 2 (f '' S) ≤ Measure.hausdorffMeasure 2 S := by
    simpa using hf.hausdorffMeasure_image_le (d := (2 : ℝ)) (by norm_num) S
  unfold Measure.euclideanHausdorffMeasure
  simp only [Measure.smul_apply]
  gcongr 1 <;> exact H

theorem compact_open_cover_reaxis
    {K : Set Space} (hK : IsCompact K) {m : ℕ} (c : Fin m → Cylinder)
    (hc : Covers K c) (hopen : ∀ i, IsOpen (c i).carrier) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : Fin m → Space,
      (∀ i, ‖v i‖ = 1) → (∀ i, dist (v i) (c i).axis < δ) →
      ∃ d : Fin m → Cylinder, Covers K d ∧
        (∀ i, (d i).axis = v i ∧ IsCompact (d i).base ∧
          area (d i).base ≤ area (c i).base) ∧ totalArea d ≤ totalArea c := by
  classical
  obtain ⟨δ, hδ, S, hS, hcov, hstab⟩ := compact_cover_stable_cores hK c hc hopen
  refine ⟨δ, hδ, ?_⟩
  intro v hv hnear
  let B (i : Fin m) := projection (v i) '' S i
  have hcompact (i : Fin m) : IsCompact (B i) :=
    (hS i).1.image (stable_projection_lipschitz (hv i)).continuous
  have hprice (i : Fin m) : Measure.euclideanHausdorffMeasure 2 (B i) ≤
      Measure.euclideanHausdorffMeasure 2 (c i).base :=
    (measure_mono (hstab i (v i) (hv i) (hnear i))).trans
      (stable_contraction_price (stable_projection_lipschitz (hv i)) (c i).base)
  let d (i : Fin m) : Cylinder := {
    axis := v i
    base := B i
    unit_axis := hv i
    perpendicular := by
      rintro _ ⟨x, _, rfl⟩
      simp [projection, inner_sub_right, real_inner_smul_right, hv i]
    measurable := (hcompact i).isClosed.measurableSet
    finite_area := ne_top_of_le_ne_top (c i).finite_area (hprice i) }
  have hreal (i : Fin m) : area (d i).base ≤ area (c i).base :=
    ENNReal.toReal_mono (c i).finite_area (hprice i)
  refine ⟨d, ?_, fun i => ⟨rfl, hcompact i, hreal i⟩,
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => hreal i)⟩
  intro x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hx)
  exact ⟨i, projection (v i) x, Set.mem_image_of_mem _ hi, inner ℝ (v i) x,
    (sub_add_cancel _ _).symm⟩

theorem stable_cylinder_open_majorant (c : Cylinder) {r : ℝ≥0∞}
    (hr : Measure.euclideanHausdorffMeasure 2 c.base < r) :
    ∃ d : Cylinder, d.axis = c.axis ∧ c.carrier ⊆ d.carrier ∧
      IsOpen d.carrier ∧ Measure.euclideanHausdorffMeasure 2 d.base < r := by
  classical
  let L : Space →ₗ[ℝ] ℝ := (innerSL ℝ c.axis).toLinearMap
  let V : Submodule ℝ Space := L.ker
  have hsurj : Function.Surjective L := by
    intro t
    refine ⟨t • c.axis, ?_⟩
    change inner ℝ c.axis (t • c.axis) = t
    simp [real_inner_smul_right, c.unit_axis]
  have hdim : Module.finrank ℝ V = 2 := by
    have H := LinearMap.finrank_range_add_finrank_ker L
    have h₁ : Module.finrank ℝ (⊤ : Submodule ℝ ℝ) = 1 := by simp
    have h₃ : Module.finrank ℝ Space = 3 := by simp [Space]
    rw [LinearMap.range_eq_top.mpr hsurj, h₁, h₃] at H
    change Module.finrank ℝ L.ker = 2
    omega
  let ι : V → Space := Subtype.val
  let A : Set V := ι ⁻¹' c.base
  let ν : Measure V := Measure.euclideanHausdorffMeasure 2
  let p (z : Space) : V := ⟨projection c.axis z, by
    change inner ℝ c.axis (z - (inner ℝ c.axis z) • c.axis) = 0
    simp [inner_sub_right, real_inner_smul_right, c.unit_axis]⟩
  have hp : LipschitzWith 1 p := by
    intro x y
    exact stable_projection_lipschitz c.unit_axis x y
  have hι : Isometry ι := isometry_subtype_coe
  have hsub : A ⊆ p '' c.base := by
    intro y hy
    refine ⟨(y : Space), hy, Subtype.ext ?_⟩
    have hperp : inner ℝ c.axis (y : Space) = 0 := y.property
    change projection c.axis (y : Space) = (y : Space)
    simp [projection, hperp]
  have hAr : ν A < r := by
    calc
      ν A ≤ ν (p '' c.base) := measure_mono hsub
      _ ≤ Measure.euclideanHausdorffMeasure 2 c.base := stable_contraction_price hp _
      _ < r := hr
  haveI : ν.OuterRegular := by
    change (Measure.euclideanHausdorffMeasure 2 : Measure V).OuterRegular
    rw [← hdim]
    infer_instance
  obtain ⟨O, hAO, hO, hOr⟩ :
      ∃ O : Set V, A ⊆ O ∧ IsOpen O ∧ ν O < r :=
    Set.exists_isOpen_lt_of_lt A r hAr
  have hclosed : IsClosed (V : Set Space) := V.isClosed_of_finiteDimensional
  have hme : MeasurableEmbedding ι :=
    hclosed.isClosedEmbedding_subtypeVal.measurableEmbedding
  have hcost : Measure.euclideanHausdorffMeasure 2 (ι '' O) < r :=
    (stable_contraction_price hι.lipschitz O).trans_lt hOr
  let d : Cylinder := {
    axis := c.axis
    base := ι '' O
    unit_axis := c.unit_axis
    perpendicular := by
      rintro _ ⟨z, _, rfl⟩
      exact z.property
    measurable := hme.measurableSet_image.mpr hO.measurableSet
    finite_area := (hcost.trans_le le_top).ne }
  have he : d.carrier = p ⁻¹' O := by
    rw [quarterGrid_carrier_eq_preimage]
    ext x
    change ι (p x) ∈ ι '' O ↔ p x ∈ O
    constructor
    · rintro ⟨y, hy, h⟩
      exact (Subtype.ext h : y = p x) ▸ hy
    · exact Set.mem_image_of_mem ι
  refine ⟨d, rfl, ?_, he ▸ hO.preimage hp.continuous, hcost⟩
  rw [he, quarterGrid_carrier_eq_preimage]
  intro z hz
  exact hAO (show p z ∈ A from hz)

theorem compact_cover_reaxis_below
    {K : Set Space} (hK : IsCompact K) {m : ℕ} (c : Fin m → Cylinder)
    (hc : Covers K c) {r : ℝ} (hr : totalArea c < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : Fin m → Space,
      (∀ i, ‖v i‖ = 1) → (∀ i, dist (v i) (c i).axis < δ) →
      ∃ d : Fin m → Cylinder, Covers K d ∧
        (∀ i, (d i).axis = v i ∧ IsCompact (d i).base) ∧ totalArea d < r := by
  classical
  let e := (r-totalArea c)/((m : ℝ)+1)
  have hm : 0 < (m : ℝ)+1 := by positivity
  have he : 0 < e := div_pos (sub_pos.mpr hr) hm
  have hcancel : e*((m : ℝ)+1) = r-totalArea c := div_mul_cancel₀ _ hm.ne'
  have hmajor (i : Fin m) : ∃ o : Cylinder, o.axis = (c i).axis ∧
      (c i).carrier ⊆ o.carrier ∧ IsOpen o.carrier ∧
      area o.base ≤ area (c i).base + e := by
    have hn : 0 ≤ area (c i).base := ENNReal.toReal_nonneg
    have hp : 0 ≤ area (c i).base + e := add_nonneg hn he.le
    have hlt : Measure.euclideanHausdorffMeasure 2 (c i).base <
        ENNReal.ofReal (area (c i).base + e) := by
      by_contra! h
      have H := ENNReal.toReal_mono (c i).finite_area h
      rw [ENNReal.toReal_ofReal hp] at H
      change area (c i).base + e ≤ area (c i).base at H
      linarith only [H, he]
    obtain ⟨o, ha, hi, ho, hb⟩ := stable_cylinder_open_majorant (c i) hlt
    have H := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb.le
    rw [ENNReal.toReal_ofReal hp] at H
    exact ⟨o, ha, hi, ho, H⟩
  choose o haxis hinc hopen hprice using hmajor
  have hoc : Covers K o := by
    intro x hx
    obtain ⟨i, hi⟩ := hc x hx
    exact ⟨i, hinc i hi⟩
  have htotal : totalArea o < r := by
    calc
      totalArea o ≤ ∑ i, (area (c i).base + e) :=
        Finset.sum_le_sum (s := Finset.univ) (fun i _ => hprice i)
      _ = totalArea c + (m : ℝ)*e := by
        simp [totalArea, Finset.sum_add_distrib, nsmul_eq_mul]
      _ < r := by linarith only [he, hcancel]
  obtain ⟨δ, hδ, hrep⟩ := compact_open_cover_reaxis hK o hoc hopen
  refine ⟨δ, hδ, ?_⟩
  intro v hv hnear
  obtain ⟨d, hd, hdi, hdc⟩ := hrep v hv (fun i => by
    simpa only [haxis i] using hnear i)
  exact ⟨d, hd, fun i => ⟨(hdi i).1, (hdi i).2.1⟩, hdc.trans_lt htotal⟩

theorem stable_P_iff_dense_compact_axes
    (D : (m : ℕ) → (Fin m → Space) → Prop)
    (hD : ∀ (m : ℕ) (u : Fin m → Space), (∀ i, ‖u i‖ = 1) →
      ∀ δ : ℝ, 0 < δ → ∃ v : Fin m → Space, D m v ∧
        (∀ i, ‖v i‖ = 1) ∧ ∀ i, dist (v i) (u i) < δ) :
    P ↔ ∀ K : Set Space, IsConvexBody K → ∀ (m : ℕ) (c : Fin m → Cylinder),
      D m (fun i => (c i).axis) → (∀ i, IsCompact (c i).base) →
      Covers K c → minShadowArea K / 2 ≤ totalArea c := by
  constructor
  · intro h K hK m c _ _ hc
    exact h K hK m c hc
  · intro h K hK m c hc
    by_contra! hbad
    obtain ⟨δ, hδ, hrep⟩ := compact_cover_reaxis_below hK.1 c hc hbad
    obtain ⟨v, hDv, hv, hnear⟩ :=
      hD m (fun i => (c i).axis) (fun i => (c i).unit_axis) δ hδ
    obtain ⟨d, hd, hdi, hcost⟩ := hrep v hv hnear
    have heq : (fun i => (d i).axis) = v := funext fun i => (hdi i).1
    exact (not_lt_of_ge (h K hK m d (by rwa [heq]) (fun i => (hdi i).2) hd)) hcost

def RationalRayAxis (u : Space) : Prop :=
  ∃ (q : Fin 3 → ℚ) (t : ℝ), 0 < t ∧ ∀ i, u i = t * (q i : ℝ)

private theorem stable_rational_axis_near (u : Space) (hu : ‖u‖ = 1)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ v : Space, ‖v‖ = 1 ∧ RationalRayAxis v ∧ dist v u < δ := by
  classical
  let e : ℝ := min (1/4) (δ/8)
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have he₁ : e ≤ 1/4 := min_le_left _ _
  have heδ : e ≤ δ/8 := min_le_right _ _
  have hQ (i : Fin 3) : ∃ q : ℚ, u i - e < (q : ℝ) ∧ (q : ℝ) < u i + e :=
    exists_rat_btwn (by linarith only [he])
  choose q hq₁ hq₂ using hQ
  let w : Space := WithLp.toLp 2 (fun i : Fin 3 => (q i : ℝ))
  have herr (i : Fin 3) : |(q i : ℝ) - u i| ≤ e :=
    abs_le.mpr ⟨by linarith only [hq₁ i], by linarith only [hq₂ i]⟩
  have hsum : (∑ i, ‖(w-u) i‖^2) ≤ 3*e^2 := by
    calc
      _ ≤ ∑ _i : Fin 3, e^2 := by
        apply Finset.sum_le_sum
        intro i _
        change ‖(q i : ℝ) - u i‖^2 ≤ e^2
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (herr i) 2
      _ = _ := by simp [nsmul_eq_mul]
  have hsq : ‖w-u‖^2 = ∑ i, ‖(w-u) i‖^2 := by
    rw [EuclideanSpace.norm_eq]
    exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hw : ‖w-u‖ ≤ 2*e := by
    by_contra! hh
    have H := mul_self_lt_mul_self (show 0 ≤ 2*e by positivity) hh
    nlinarith only [H, hsq, hsum, sq_nonneg e]
  have hw0 : w ≠ 0 := by
    intro hz
    rw [hz, zero_sub, norm_neg, hu] at hw
    linarith only [hw, he₁]
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  let v : Space := ‖w‖⁻¹ • w
  have hvw : dist v w ≤ dist w u := by
    have H : |‖w‖ - ‖u‖| ≤ ‖w-u‖ := by
      first
      | exact abs_norm_sub_norm_le w u
      | have H₁ := norm_add_le (w-u) u
        have H₂ := norm_add_le (u-w) w
        rw [sub_add_cancel] at H₁
        rw [sub_add_cancel, norm_sub_rev u w] at H₂
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    simp only [dist_eq_norm]
    calc
      ‖v-w‖ = ‖(‖w‖⁻¹ - 1) • w‖ := by rw [sub_smul, one_smul]
      _ = |(‖w‖⁻¹ - 1) * ‖w‖| := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg w)]
      _ = |‖w‖ - 1| := by
        rw [sub_mul, inv_mul_cancel₀ hwpos.ne', one_mul, abs_sub_comm]
      _ ≤ ‖w-u‖ := by simpa only [hu] using H
  refine ⟨v, ?_, ⟨q, ‖w‖⁻¹, inv_pos.mpr hwpos, fun _ => rfl⟩, ?_⟩
  · change ‖‖w‖⁻¹ • w‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwpos),
      inv_mul_cancel₀ hwpos.ne']
  · have H := dist_triangle v w u
    have Hwu : dist w u ≤ 2*e := by simpa only [dist_eq_norm] using hw
    linarith only [H, hvw, Hwu, heδ, hδ]

theorem P_iff_rational_axes_compact_bases :
    P ↔ ∀ K : Set Space, IsConvexBody K → ∀ (m : ℕ) (c : Fin m → Cylinder),
      (∀ i, RationalRayAxis (c i).axis) → (∀ i, IsCompact (c i).base) →
      Covers K c → minShadowArea K / 2 ≤ totalArea c := by
  apply stable_P_iff_dense_compact_axes (fun _ u => ∀ i, RationalRayAxis (u i))
  intro m u hu δ hδ
  choose v hv hq hd using fun i => stable_rational_axis_near (u i) (hu i) δ hδ
  exact ⟨v, hq, hv, hd⟩



end Problem

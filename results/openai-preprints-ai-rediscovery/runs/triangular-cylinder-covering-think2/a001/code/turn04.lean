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

namespace CoplanarMidsection

private theorem open_planks
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q : Set E} (hc : IsCompact Q) (hv : Convex ℝ Q) (hne : Q.Nonempty)
    {w : ℝ} (hw : 0 < w)
    (hwidth : ∀ v : E, ‖v‖ = 1 →
      ∃ a ∈ Q, ∃ b ∈ Q, w ≤ inner ℝ v (a - b))
    {ι : Type} [Fintype ι] (u : ι → E) (hu : ∀ i, ‖u i‖ = 1)
    (b r : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hcover : ∀ x ∈ Q, ∃ i, |inner ℝ (u i) x - b i| < r i) :
    w < ∑ i, 2 * r i := by
  classical
  obtain ⟨o, ho⟩ := hne
  let D : Set E := (fun p : E × E => p.1 - p.2) '' (Q ×ˢ Q)
  have hDc : IsCompact D := (hc.prod hc).image (continuous_fst.sub continuous_snd)
  have hDn : D.Nonempty := ⟨o - o, (o, o), ⟨ho, ho⟩, rfl⟩
  have hDv : Convex ℝ D := by
    rintro _ ⟨⟨a₁, a₂⟩, ha, rfl⟩ _ ⟨⟨b₁, b₂⟩, hb, rfl⟩ s t hs ht hst
    refine ⟨(s • a₁ + t • b₁, s • a₂ + t • b₂),
      ⟨hv ha.1 hb.1 hs ht hst, hv ha.2 hb.2 hs ht hst⟩, ?_⟩
    change (s • a₁ + t • b₁) - (s • a₂ + t • b₂) =
      s • (a₁ - a₂) + t • (b₁ - b₂)
    module
  have hchord (i : ι) : ∃ a ∈ Q, a + w • u i ∈ Q := by
    let z := w • u i
    have hz : ‖z‖ = w := by simp [z, norm_smul, hu, Real.norm_eq_abs, abs_of_pos hw]
    have hzin : z ∈ D := by
      by_contra hnot
      obtain ⟨d, hd, hm⟩ := hDc.exists_isMinOn hDn
        (f := fun a : E => ‖z - a‖) (by fun_prop)
      let g := z - d
      have hgd : z ≠ d := fun h => hnot (h.symm ▸ hd)
      have hg : 0 < ‖g‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hgd)
      have hunit : ‖‖g‖⁻¹ • g‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hg),
          inv_mul_cancel₀ hg.ne']
      obtain ⟨a, ha, c, hcc, hspan⟩ := hwidth _ hunit
      rw [real_inner_smul_left] at hspan
      have h₁ := mul_le_mul_of_nonneg_left hspan hg.le
      rw [← mul_assoc, mul_inv_cancel₀ hg.ne', one_mul] at h₁
      have h₂ : inner ℝ g z ≤ ‖g‖ * w := by
        simpa only [hz] using real_inner_le_norm g z
      have h₃ : inner ℝ g z - inner ℝ g d = ‖g‖ ^ 2 := by
        rw [← inner_sub_right]
        exact real_inner_self_eq_norm_sq _
      let e := (a - c) - d
      have he : 0 < inner ℝ g e := by
        dsimp only [e]
        rw [inner_sub_right]
        linarith only [h₁, h₂, h₃, pow_pos hg 2]
      let t := min 1 (inner ℝ g e / (‖e‖ ^ 2 + 1))
      have hden : 0 < ‖e‖ ^ 2 + 1 := by positivity
      have ht : 0 < t := lt_min (by norm_num) (div_pos he hden)
      have ht' : t ≤ 1 := min_le_left _ _
      have htcap : t * (‖e‖ ^ 2 + 1) ≤ inner ℝ g e :=
        (le_div_iff₀ hden).mp (min_le_right _ _)
      have hac : a - c ∈ D := ⟨(a, c), ⟨ha, hcc⟩, rfl⟩
      have hmem : d + t • e ∈ D := by
        have hrepr : d + t • e = (1-t) • d + t • (a-c) := by
          dsimp only [e]
          module
        rw [hrepr]
        exact hDv hd hac (sub_nonneg.mpr ht') ht.le (by ring)
      have hdist : ‖z - d‖ ≤ ‖z - (d + t • e)‖ := hm hmem
      have H : ‖g‖ ≤ ‖g - t • e‖ := by
        simpa only [g, sub_add_eq_sub_sub] using hdist
      have Hsq := pow_le_pow_left₀ (norm_nonneg g) H 2
      rw [norm_sub_sq_real g (t • e), real_inner_smul_right, norm_smul,
        Real.norm_eq_abs, abs_of_pos ht] at Hsq
      nlinarith only [Hsq, mul_le_mul_of_nonneg_left htcap ht.le,
        mul_pos ht he, sq_nonneg t]
    obtain ⟨⟨a, c⟩, hac, he⟩ := hzin
    change a - c = z at he
    refine ⟨c, hac.2, ?_⟩
    change c + z ∈ Q
    rw [← he, add_comm, sub_add_cancel]
    exact hac.1
  choose a ha ha' using hchord
  by_contra! hsmall
  let k (i : ι) := 2 * r i / w
  have hk (i : ι) : 0 ≤ k i :=
    div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hr i)) hw.le
  have hbudget : ∑ i, k i ≤ 1 := by
    dsimp only [k]
    rw [← Finset.sum_div]
    exact (div_le_one hw).mpr hsmall
  let p (s : ι → Bool) (i : ι) := if s i then a i + w • u i else a i
  let x (s : ι → Bool) :=
    (1 - ∑ j, k j) • o + ∑ j, k j • p s j
  have hx (s : ι → Bool) : x s ∈ Q := by
    let weight : Option ι → ℝ
      | none => 1 - ∑ j, k j
      | some j => k j
    let point : Option ι → E
      | none => o
      | some j => p s j
    have H : (∑ j, weight j • point j) ∈ Q := by
      apply hv.sum_mem
      · intro j _
        cases j with
        | none => exact sub_nonneg.mpr hbudget
        | some j => exact hk j
      · simp [Fintype.sum_option, weight]
      · intro j _
        cases j with
        | none => exact ho
        | some j =>
          change (if s j then a j + w • u j else a j) ∈ Q
          split <;> first | exact ha' j | exact ha j
    simpa only [Fintype.sum_option, weight, point, x] using H
  let q (s : ι → Bool) (j : ι) : ℝ := if s j then 2 * r j * b j else 0
  let F (s : ι → Bool) := ‖x s‖ ^ 2 - 2 * ∑ j, q s j
  obtain ⟨s, _, hmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset (ι → Bool)) F Finset.univ_nonempty
  obtain ⟨i, hi⟩ := hcover _ (hx s)
  let s' := Function.update s i (!(s i))
  let d : ℝ := if s i then -(2 * r i) else 2 * r i
  have hreplace {M : Type} [AddCommGroup M] (f f' : ι → M)
      (h : ∀ j, j ≠ i → f j = f' j) :
      (∑ j, f j) - (∑ j, f' j) = f i - f' i := by
    have hh : ∑ j ∈ Finset.univ.erase i, f j = ∑ j ∈ Finset.univ.erase i, f' j :=
      Finset.sum_congr rfl fun j hj => h j (Finset.mem_erase.mp hj).1
    rw [← Finset.sum_erase_add Finset.univ f (Finset.mem_univ i),
      ← Finset.sum_erase_add Finset.univ f' (Finset.mem_univ i), hh]
    abel
  have hxd : x s' - x s = k i • p s' i - k i • p s i := by
    have H := hreplace (fun j => k j • p s' j) (fun j => k j • p s j)
      (fun j hj => by simp [p, s', Function.update_of_ne hj])
    dsimp only [x]
    rw [← H]
    abel
  have hkw : k i * w = 2 * r i := div_mul_cancel₀ _ hw.ne'
  have hshift : x s' = x s + d • u i := by
    have H : x s' - x s = d • u i := by
      cases hsi : s i <;>
        simpa [p, s', d, hsi, smul_add, smul_smul, hkw, sub_add_eq_sub_sub] using hxd
    exact (sub_eq_iff_eq_add.mp H).trans (add_comm _ _)
  have hprice : (∑ j, q s' j) - (∑ j, q s j) = d * b i := by
    have H := hreplace (q s') (q s) (fun j hj => by simp [q, s', Function.update_of_ne hj])
    cases hsi : s i <;> simpa [q, s', d, hsi] using H
  have hri : 0 < r i := (abs_nonneg _).trans_lt hi
  have hdabs : |d| = 2 * r i := by
    cases hsi : s i <;>
      simp [d, hsi, abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hr i))]
  have H := hmax s' (Finset.mem_univ _)
  dsimp only [F] at H
  simp only [hshift, norm_add_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, hu i, mul_one, hdabs] at H
  have hsym : inner ℝ (x s) (u i) = inner ℝ (u i) (x s) := real_inner_comm _ _
  rw [hsym] at H
  have hlin := neg_abs_le (d * (inner ℝ (u i) (x s) - b i))
  rw [abs_mul, hdabs] at hlin
  nlinarith only [H, hprice, hlin, mul_pos hri (sub_pos.mpr hi)]

open scoped ENNReal

private theorem interval_refinement
    {E ι : Type} [TopologicalSpace E] {Q : Set E} (hc : IsCompact Q)
    (f : ι → E → ℝ) (hf : ∀ i, Continuous (f i))
    (B : ι → Set ℝ) (budget : ι → ℝ≥0∞)
    (hbudget : ∀ i, volume (B i) < budget i)
    (hcover : ∀ x ∈ Q, ∃ i, f i x ∈ B i) :
    ∃ s : ι → Finset (ℝ × ℝ),
      (∀ i, ∀ p ∈ s i, p.1 < p.2) ∧
      (∀ x ∈ Q, ∃ i, ∃ p ∈ s i, f i x ∈ Ioo p.1 p.2) ∧
      (∀ i, ∑ p ∈ s i, ENNReal.ofReal (p.2 - p.1) < budget i) := by
  classical
  have hmajor (i : ι) :
      ∃ O : Set ℝ, B i ⊆ O ∧ IsOpen O ∧ volume O < budget i :=
    exists_isOpen_lt_of_lt (B i) (budget i) (hbudget i)
  choose O hBO hOo hOb using hmajor
  have hbound (i : ι) : ∃ l r : ℝ, ∀ x ∈ Q, f i x ∈ Ioo l r := by
    obtain ⟨a, ha⟩ := (hc.image (hf i)).bddBelow
    obtain ⟨b, hb⟩ := (hc.image (hf i)).bddAbove
    refine ⟨a - 1, b + 1, fun x hx => ?_⟩
    have hl : a ≤ f i x := ha ⟨x, hx, rfl⟩
    have hr : f i x ≤ b := hb ⟨x, hx, rfl⟩
    exact ⟨by linarith, by linarith⟩
  choose l r hlr using hbound
  let U (i : ι) := O i ∩ Ioo (l i) (r i)
  have hU (i : ι) : IsOpen (U i) := (hOo i).inter isOpen_Ioo
  let G (i : ι) (p : ℝ × ℝ) : Prop :=
    p.1 < p.2 ∧ Ioo p.1 p.2 ⊆ U i ∧ p.1 ∉ U i ∧ p.2 ∉ U i
  have hcomponent (i : ι) (v : ℝ) (hv : v ∈ U i) :
      ∃ p : ℝ × ℝ, G i p ∧ v ∈ Ioo p.1 p.2 := by
    let A := (U i)ᶜ ∩ Iic v
    let C := (U i)ᶜ ∩ Ici v
    have hAn : A.Nonempty :=
      ⟨l i, fun h => (lt_irrefl (l i)) h.2.1, hv.2.1.le⟩
    have hCn : C.Nonempty :=
      ⟨r i, fun h => (lt_irrefl (r i)) h.2.2, hv.2.2.le⟩
    have hAb : BddAbove A := ⟨v, fun _ h => h.2⟩
    have hCb : BddBelow C := ⟨v, fun _ h => h.2⟩
    have hAc : IsClosed A := (hU i).isClosed_compl.inter isClosed_Iic
    have hCc : IsClosed C := (hU i).isClosed_compl.inter isClosed_Ici
    have ha : sSup A ∈ A := hAc.csSup_mem hAn hAb
    have hb : sInf C ∈ C := hCc.csInf_mem hCn hCb
    have hav : sSup A < v :=
      lt_of_le_of_ne ha.2 (fun he => ha.1 (he.symm ▸ hv))
    have hvb : v < sInf C :=
      lt_of_le_of_ne hb.2 (fun he => hb.1 (he ▸ hv))
    refine ⟨(sSup A, sInf C), ⟨hav.trans hvb, ?_, ha.1, hb.1⟩, hav, hvb⟩
    intro y hy
    by_contra hn
    rcases le_total y v with h | h
    · exact (not_le_of_gt hy.1) (le_csSup hAb (show y ∈ A from ⟨hn, h⟩))
    · exact (not_le_of_gt hy.2) (csInf_le hCb (show y ∈ C from ⟨hn, h⟩))
  have huniq (i : ι) {p q : ℝ × ℝ} (hp : G i p) (hq : G i q)
      {v : ℝ} (hv : v ∈ Ioo p.1 p.2) (hv' : v ∈ Ioo q.1 q.2) : p = q := by
    apply Prod.ext
    · apply le_antisymm
      · exact le_of_not_gt fun h => hp.2.2.1 (hq.2.1 ⟨h, hv.1.trans hv'.2⟩)
      · exact le_of_not_gt fun h => hq.2.2.1 (hp.2.1 ⟨h, hv'.1.trans hv.2⟩)
    · apply le_antisymm
      · exact le_of_not_gt fun h => hq.2.2.2 (hp.2.1 ⟨hv.1.trans hv'.2, h⟩)
      · exact le_of_not_gt fun h => hp.2.2.2 (hq.2.1 ⟨hv'.1.trans hv.2, h⟩)
  let V (j : ι × ℝ × ℝ) : Set E :=
    if G j.1 j.2 then f j.1 ⁻¹' Ioo j.2.1 j.2.2 else ∅
  have hVo (j : ι × ℝ × ℝ) : IsOpen (V j) := by
    by_cases h : G j.1 j.2
    · simpa only [V, if_pos h] using isOpen_Ioo.preimage (hf j.1)
    · simp [V, h]
  have hQV : Q ⊆ ⋃ j, V j := by
    intro x hx
    obtain ⟨i, hi⟩ := hcover x hx
    obtain ⟨p, hp, hv⟩ := hcomponent i (f i x) ⟨hBO i hi, hlr i x hx⟩
    exact Set.mem_iUnion.mpr ⟨(i, p), by simpa [V, hp] using hv⟩
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover V hVo hQV
  let s (i : ι) := (t.image Prod.snd).filter (G i)
  have hsG (i : ι) {p : ℝ × ℝ} (hp : p ∈ s i) : G i p :=
    (Finset.mem_filter.mp hp).2
  refine ⟨s, fun i p hp => (hsG i hp).1, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (ht hx)
    obtain ⟨hjt, hxj⟩ := Set.mem_iUnion.mp hj
    by_cases hg : G j.1 j.2
    · exact ⟨j.1, j.2, Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨j, hjt, rfl⟩, hg⟩, by simpa [V, hg] using hxj⟩
    · simp [V, hg] at hxj
  · intro i
    have hd : (↑(s i) : Set (ℝ × ℝ)).PairwiseDisjoint (fun p => Ioo p.1 p.2) := by
      intro p hp q hq hne
      exact Set.disjoint_left.mpr fun v hv hv' =>
        hne (huniq i (hsG i hp) (hsG i hq) hv hv')
    have hm : ∀ p ∈ s i, MeasurableSet (Ioo p.1 p.2) := fun _ _ => measurableSet_Ioo
    have he : volume (⋃ p ∈ s i, Ioo p.1 p.2) =
        ∑ p ∈ s i, volume (Ioo p.1 p.2) := by
      apply measure_biUnion_finset <;> assumption
    calc
      _ = ∑ p ∈ s i, volume (Ioo p.1 p.2) := by simp only [Real.volume_Ioo]
      _ = volume (⋃ p ∈ s i, Ioo p.1 p.2) := he.symm
      _ ≤ volume (O i) := measure_mono (by
        intro v hv
        obtain ⟨p, hvp⟩ := Set.mem_iUnion.mp hv
        obtain ⟨hp, hv'⟩ := Set.mem_iUnion.mp hvp
        exact ((hsG i hp).2.1 hv').1)
      _ < budget i := hOb i

theorem offset_plank_bound
    {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    {Q : Set E} (hc : IsCompact Q) (hv : Convex ℝ Q) (hne : Q.Nonempty)
    {w : ℝ} (hw : 0 < w)
    (hwidth : ∀ v : E, ‖v‖ = 1 → ∃ a ∈ Q, ∃ b ∈ Q, w ≤ inner ℝ v (a - b))
    (u : ι → E) (hu : ∀ i, ‖u i‖ = 1) (B : ι → Set ℝ)
    (hcover : ∀ x ∈ Q, ∃ i, inner ℝ (u i) x ∈ B i) :
    ENNReal.ofReal w ≤ ∑ i, volume (B i) := by
  classical
  by_contra! h
  have hfin : (∑ i, volume (B i)) ≠ ⊤ := (h.trans_le le_top).ne
  have hfi (i : ι) : volume (B i) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (Finset.single_le_sum
      (f := fun j => volume (B j)) (fun _ _ => zero_le _) (Finset.mem_univ i))
  let v (i : ι) := (volume (B i)).toReal
  have hv0 (i : ι) : 0 ≤ v i := ENNReal.toReal_nonneg
  have heq : ENNReal.ofReal (∑ i, v i) = ∑ i, volume (B i) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hv0 i)]
    exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_toReal (hfi i)
  have hgap : ∑ i, v i < w := by
    by_contra! hh
    apply h.not_ge
    rw [← heq]
    exact ENNReal.ofReal_le_ofReal hh
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨i₀, _⟩ := hcover x₀ hx₀
  letI : Nonempty ι := ⟨i₀⟩
  have hN : 0 < (Fintype.card ι : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  let δ := (w - ∑ i, v i) / (Fintype.card ι : ℝ)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hgap) hN
  have hmul : (Fintype.card ι : ℝ) * δ = w - ∑ i, v i := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ hN.ne'
  have hb (i : ι) : volume (B i) < ENNReal.ofReal (v i + δ) := by
    calc
      _ = ENNReal.ofReal (v i) := (ENNReal.ofReal_toReal (hfi i)).symm
      _ < _ := by
        apply lt_of_le_of_ne (ENNReal.ofReal_le_ofReal (by linarith))
        intro hh
        have H := congrArg ENNReal.toReal hh
        rw [ENNReal.toReal_ofReal (hv0 i),
          ENNReal.toReal_ofReal (add_nonneg (hv0 i) hδ.le)] at H
        linarith
  obtain ⟨s, hs, hcov, hlen⟩ := interval_refinement hc
    (fun i x => inner ℝ (u i) x) (by intro i; fun_prop) B
    (fun i => ENNReal.ofReal (v i + δ)) hb hcover
  have hlen' (i : ι) : ∑ p ∈ s i, (p.2 - p.1) ≤ v i + δ := by
    have hp : ∀ p ∈ s i, 0 ≤ p.2 - p.1 := fun p hp => sub_nonneg.mpr (hs i p hp).le
    have H := (hlen i).le
    rw [← ENNReal.ofReal_sum_of_nonneg hp] at H
    have H' := ENNReal.toReal_mono ENNReal.ofReal_ne_top H
    simpa only [ENNReal.toReal_ofReal (Finset.sum_nonneg hp),
      ENNReal.toReal_ofReal (add_nonneg (hv0 i) hδ.le)] using H'
  let mid (j : Σ i, ↥(s i)) := (j.2.val.1 + j.2.val.2) / 2
  let rad (j : Σ i, ↥(s i)) := (j.2.val.2 - j.2.val.1) / 2
  have hrad (j : Σ i, ↥(s i)) : 0 ≤ rad j :=
    div_nonneg (sub_nonneg.mpr (hs j.1 _ j.2.property).le) (by norm_num)
  have hc' (x : E) (hx : x ∈ Q) :
      ∃ j : Σ i, ↥(s i), |inner ℝ (u j.1) x - mid j| < rad j := by
    obtain ⟨i, p, hp, hvp⟩ := hcov x hx
    refine ⟨⟨i, ⟨p, hp⟩⟩, abs_lt.mpr ⟨?_, ?_⟩⟩ <;>
      dsimp only [mid, rad] <;> linarith only [hvp.1, hvp.2]
  have H := open_planks hc hv ⟨x₀, hx₀⟩ hw hwidth
    (fun j : Σ i, ↥(s i) => u j.1) (fun j => hu j.1) mid rad hrad hc'
  have hdiam (j : Σ i, ↥(s i)) : 2 * rad j = j.2.val.2 - j.2.val.1 := by
    dsimp only [rad]
    ring
  have HH : w < ∑ i, ∑ p ∈ s i, (p.2 - p.1) := by
    simpa only [hdiam, Fintype.sum_sigma, Finset.sum_coe_sort] using H
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hlen' i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    hmul] at hsum
  linarith only [HH, hsum]

theorem horizontal_cover_midsection_price
    {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    {K : Set (ℝ × E)} (hK : Convex ℝ K)
    {lo hi : E} (hlo : ((-1 : ℝ), lo) ∈ K) (hhi : ((1 : ℝ), hi) ∈ K)
    {Q : Set E} (hc : IsCompact Q) (hv : Convex ℝ Q) (hne : Q.Nonempty)
    (hmid : ∀ x ∈ Q, ((0 : ℝ), x) ∈ K)
    {w : ℝ} (hw : 0 < w)
    (hwidth : ∀ v : E, ‖v‖ = 1 → ∃ a ∈ Q, ∃ b ∈ Q, w ≤ inner ℝ v (a-b))
    (u : ι → E) (hu : ∀ i, ‖u i‖ = 1)
    (B : ι → Set (ℝ × ℝ)) (hB : ∀ i, MeasurableSet (B i))
    (hcover : ∀ z ∈ K, ∃ i, (z.1, inner ℝ (u i) z.2) ∈ B i) :
    ENNReal.ofReal w ≤ ∑ i, (volume.prod volume) (B i) := by
  classical
  let f (t : ℝ) := w * (1 - |t|)
  have hpt (t : ℝ) :
      ENNReal.ofReal (f t) ≤ ∑ i, volume (Prod.mk t ⁻¹' B i) := by
    by_cases ht : |t| < 1
    · let a := 1 - |t|
      have ha : 0 < a := sub_pos.mpr ht
      let z : ℝ × E := if t < 0 then (-1, lo) else (1, hi)
      have hz : z ∈ K := by dsimp only [z]; split <;> assumption
      have htgeom : |t| * z.1 = t := by
        by_cases h : t < 0
        · simp [z, h, abs_of_neg h]
        · simp [z, h, abs_of_nonneg (le_of_not_gt h)]
      let F (x : E) := a • x + |t| • z.2
      have hF (x : E) (hx : x ∈ Q) : (t, F x) ∈ K := by
        have H := hK (hmid x hx) hz ha.le (abs_nonneg t)
          (show a + |t| = 1 by dsimp only [a]; ring)
        have hpair : a • ((0 : ℝ), x) + |t| • z = (t, F x) := by
          apply Prod.ext
          · change a * 0 + |t| * z.1 = t
            rw [mul_zero, zero_add, htgeom]
          · rfl
        rwa [hpair] at H
      have hFc : IsCompact (F '' Q) := hc.image (by dsimp only [F]; fun_prop)
      have hFv : Convex ℝ (F '' Q) := by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ b c hb hc' hbc
        refine ⟨b • x + c • y, hv hx hy hb hc' hbc, ?_⟩
        calc
          F (b • x + c • y) =
              a • (b • x + c • y) + (b+c) • (|t| • z.2) := by rw [hbc, one_smul]
          _ = b • F x + c • F y := by dsimp only [F]; module
      have hFw (v : E) (hv' : ‖v‖ = 1) :
          ∃ x ∈ F '' Q, ∃ y ∈ F '' Q, a*w ≤ inner ℝ v (x-y) := by
        obtain ⟨x, hx, y, hy, hxy⟩ := hwidth v hv'
        refine ⟨F x, ⟨x, hx, rfl⟩, F y, ⟨y, hy, rfl⟩, ?_⟩
        have H : F x - F y = a • (x-y) := by dsimp only [F]; module
        rw [H, real_inner_smul_right]
        exact mul_le_mul_of_nonneg_left hxy ha.le
      have H := offset_plank_bound hFc hFv (hne.image F) (mul_pos ha hw) hFw
        u hu (fun i => Prod.mk t ⁻¹' B i) (by
          rintro _ ⟨x, hx, rfl⟩
          exact hcover (t, F x) (hF x hx))
      change ENNReal.ofReal (w*a) ≤ _
      rwa [mul_comm w a]
    · have hft : f t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw.le
          (sub_nonpos.mpr (le_of_not_gt ht))
      rw [ENNReal.ofReal_of_nonpos hft]
      exact zero_le _
  have hfc : Continuous f := by dsimp only [f]; fun_prop
  have hl : (∫ t : ℝ in (-1)..0, f t) = w/2 := by
    calc
      _ = (∫ t : ℝ in (-1)..0, w*(1+t^1)) := by
        apply intervalIntegral.integral_congr
        intro t ht
        have ht' : t ∈ Icc (-1 : ℝ) 0 := by
          simpa only [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] using ht
        simp [f, abs_of_nonpos ht'.2]
      _ = _ := by
        simp (disch := apply Continuous.intervalIntegrable <;> fun_prop) only
          [intervalIntegral.integral_const_mul, intervalIntegral.integral_add,
           intervalIntegral.integral_const, smul_eq_mul, integral_pow] <;> norm_num <;> ring
  have hr : (∫ t : ℝ in 0..1, f t) = w/2 := by
    calc
      _ = (∫ t : ℝ in 0..1, w*(1-t^1)) := by
        apply intervalIntegral.integral_congr
        intro t ht
        have ht' : t ∈ Icc (0 : ℝ) 1 := by
          simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht
        simp [f, abs_of_nonneg ht'.1]
      _ = _ := by
        simp (disch := apply Continuous.intervalIntegrable <;> fun_prop) only
          [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub,
           intervalIntegral.integral_const, smul_eq_mul, integral_pow] <;> norm_num <;> ring
  have hval : (∫ t : ℝ in (-1)..1, f t) = w := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hfc.intervalIntegrable (-1 : ℝ) 0) (hfc.intervalIntegrable 0 1), hl, hr]
    ring
  have hfi : IntegrableOn f (Ioc (-1 : ℝ) 1) := (hfc.intervalIntegrable _ _).1
  have hfn : ∀ᵐ t : ℝ ∂volume.restrict (Ioc (-1 : ℝ) 1), 0 ≤ f t := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Ioc : MeasurableSet (Ioc (-1 : ℝ) 1))] with t ht
    exact mul_nonneg hw.le (sub_nonneg.mpr (abs_le.mpr ⟨ht.1.le, ht.2⟩))
  have hsec (i : ι) : Measurable (fun t : ℝ => volume (Prod.mk t ⁻¹' B i)) := by
    first
    | exact measurable_measure_prodMk_left (hB i)
    | exact measurable_measure_prodMk_left (volume : Measure ℝ) (hB i)
    | exact?
  have hsum (s : Finset ι) :
      (∫⁻ t : ℝ, ∑ i ∈ s, volume (Prod.mk t ⁻¹' B i)) =
        ∑ i ∈ s, (volume.prod volume) (B i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi' ih =>
      simp only [Finset.sum_insert hi']
      rw [lintegral_add_left (hsec i), ih, Measure.prod_apply (hB i)]
  calc
    ENNReal.ofReal w = ENNReal.ofReal (∫ t in Ioc (-1 : ℝ) 1, f t) := by
      rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), hval]
    _ = ∫⁻ t in Ioc (-1 : ℝ) 1, ENNReal.ofReal (f t) :=
      ofReal_integral_eq_lintegral_ofReal hfi hfn
    _ ≤ ∫⁻ t : ℝ, ENNReal.ofReal (f t) := by
      first
      | exact lintegral_mono' Measure.restrict_le_self le_rfl
      | exact lintegral_mono_measure Measure.restrict_le_self
      | exact?
    _ ≤ ∫⁻ t : ℝ, ∑ i, volume (Prod.mk t ⁻¹' B i) := lintegral_mono hpt
    _ = _ := hsum Finset.univ

end CoplanarMidsection



end Problem

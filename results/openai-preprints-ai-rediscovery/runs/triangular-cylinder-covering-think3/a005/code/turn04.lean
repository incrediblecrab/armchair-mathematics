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

open scoped ENNReal
open Filter Topology

private def frameDot {k : Type*} [Field k] (x y : Fin 3 → k) : k :=
  ∑ i, x i * y i

private def frameFlip {k : Type*} [Field k] (v x : Fin 3 → k) : Fin 3 → k :=
  fun i => x i - (2 * frameDot v x / frameDot v v) * v i

private def frameCast (v : Fin 3 → ℚ) : Fin 3 → ℝ := fun i => (v i : ℝ)

private theorem frameCast_flip (v x : Fin 3 → ℚ) :
    frameCast (frameFlip v x) = frameFlip (frameCast v) (frameCast x) := by
  funext i
  simp [frameCast, frameFlip, frameDot]

private theorem frameFlip_zero (x : Fin 3 → ℝ) :
    frameFlip (fun _ => (0 : ℝ)) x = x := by
  funext i
  simp [frameFlip]

private theorem frameDot_ne (v : Fin 3 → ℝ) (hv : v ≠ 0) : frameDot v v ≠ 0 := by
  intro H
  apply hv
  funext i
  have hi := Finset.single_le_sum (f := fun j => v j * v j)
    (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)
  change v i * v i ≤ frameDot v v at hi
  rw [H] at hi
  rcases mul_eq_zero.mp (le_antisymm hi (mul_self_nonneg _)) with h | h <;> exact h

private theorem frameFlip_pres (v x y : Fin 3 → ℝ) :
    frameDot (frameFlip v x) (frameFlip v y) = frameDot x y := by
  by_cases h : v = 0
  · subst v
    simp [frameFlip, frameDot]
  · have hd := frameDot_ne v h
    have H (s t : ℝ) :
        frameDot (fun i => x i - s * v i) (fun i => y i - t * v i) =
          frameDot x y - s * frameDot v y - t * frameDot v x + s*t*frameDot v v := by
      simp [frameDot, Fin.sum_univ_succ]
      ring
    unfold frameFlip
    rw [H]
    field_simp [hd] <;> ring

private theorem frameFlip_target (x y : Fin 3 → ℝ)
    (hx : frameDot x x = 1) (hy : frameDot y y = 1) :
    frameFlip (fun i => x i - y i) x = y := by
  by_cases h : x = y
  · subst y
    simpa only [sub_self] using frameFlip_zero x
  · let v : Fin 3 → ℝ := fun i => x i - y i
    have hv : v ≠ 0 := by
      intro h0
      apply h
      funext i
      exact sub_eq_zero.mp (show x i - y i = 0 from congrFun h0 i)
    have hd := frameDot_ne v hv
    have H : 2 * frameDot v x = frameDot v v := by
      simp [v, frameDot, Fin.sum_univ_succ] at hx hy ⊢
      nlinarith only [hx, hy]
    have hr : 2 * frameDot v x / frameDot v v = 1 :=
      (div_eq_iff hd).2 (by simpa only [one_mul] using H)
    funext i
    change x i - (2 * frameDot v x / frameDot v v) * (x i - y i) = y i
    rw [hr, one_mul]
    ring

private theorem frameDot_limit {p q : ℕ → Fin 3 → ℝ} {a b : Fin 3 → ℝ}
    (hp : Tendsto p atTop (𝓝 a)) (hq : Tendsto q atTop (𝓝 b)) :
    Tendsto (fun n => frameDot (p n) (q n)) atTop (𝓝 (frameDot a b)) := by
  have h (i : Fin 3) : Tendsto (fun n => p n i * q n i) atTop (𝓝 (a i * b i)) :=
    (tendsto_pi_nhds.mp hp i).mul (tendsto_pi_nhds.mp hq i)
  first
  | exact tendsto_finset_sum _ fun i _ => h i
  | simpa [frameDot, Fin.sum_univ_succ, Pi.add_apply] using ((h 0).add ((h 1).add (h 2)))

private theorem frameFlip_rational_sequence (v : Fin 3 → ℝ) :
    ∃ V : ℕ → Fin 3 → ℚ, ∀ (x : ℕ → Fin 3 → ℝ) (y : Fin 3 → ℝ),
      Tendsto x atTop (𝓝 y) →
      Tendsto (fun n => frameFlip (frameCast (V n)) (x n)) atTop (𝓝 (frameFlip v y)) := by
  by_cases h : v = 0
  · subst v
    refine ⟨fun _ _ => 0, ?_⟩
    intro x y hxy
    have h0 : frameCast (fun _ => (0 : ℚ)) = (fun _ => (0 : ℝ)) := by
      funext i
      simp [frameCast]
    change Tendsto (fun n => frameFlip (frameCast (fun _ => (0 : ℚ))) (x n))
      atTop (𝓝 (frameFlip (fun _ => (0 : ℝ)) y))
    simpa only [h0, frameFlip_zero] using hxy
  · have seq (i : Fin 3) : ∃ u : ℕ → ℚ, Tendsto (fun n => (u n : ℝ)) atTop (𝓝 (v i)) := by
      first
      | exact Rat.denseRange_cast.exists_seq_tendsto (v i)
      | have hd : DenseRange (fun q : ℚ => (q : ℝ)) := by exact?
        exact hd.exists_seq_tendsto (v i)
      | have hz : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
          first | exact tendsto_one_div_add_atTop_nhds_zero_nat | exact?
        have H (n : ℕ) : ∃ q : ℚ, v i < (q : ℝ) ∧ (q : ℝ) < v i + 1/((n:ℝ)+1) :=
          exists_rat_btwn (lt_add_of_pos_right _ (by positivity))
        choose q hq hq' using H
        refine ⟨q, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
          (fun n => (hq n).le) (fun n => (hq' n).le)⟩
        simpa using (tendsto_const_nhds (x := v i)).add hz
    choose u hu using seq
    let V (n : ℕ) (i : Fin 3) : ℚ := u i n
    let U (n : ℕ) := frameCast (V n)
    have hvu : Tendsto U atTop (𝓝 v) := tendsto_pi_nhds.mpr hu
    refine ⟨V, ?_⟩
    intro x y hxy
    have hscale : Tendsto (fun n => 2 * frameDot (U n) (x n) / frameDot (U n) (U n))
        atTop (𝓝 (2 * frameDot v y / frameDot v v)) :=
      (tendsto_const_nhds.mul (frameDot_limit hvu hxy)).div
        (frameDot_limit hvu hvu) (frameDot_ne v h)
    apply tendsto_pi_nhds.mpr
    intro i
    exact (tendsto_pi_nhds.mp hxy i).sub (hscale.mul (hu i))

theorem rational_orthonormal_chart_rows
    (a b : Fin 3 → ℝ) (ha : ∑ i, a i * a i = 1)
    (hb : ∑ i, b i * b i = 1) (hab : ∑ i, a i * b i = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A B : Fin 3 → ℚ,
      (∑ i, (A i : ℝ) * (A i : ℝ)) = 1 ∧
      (∑ i, (B i : ℝ) * (B i : ℝ)) = 1 ∧
      (∑ i, (A i : ℝ) * (B i : ℝ)) = 0 ∧
      (∀ i, |(A i : ℝ) - a i| < ε) ∧ (∀ i, |(B i : ℝ) - b i| < ε) := by
  let e : Fin 3 → ℚ := ![1,0,0]
  let f : Fin 3 → ℚ := ![0,1,0]
  have he : frameDot (frameCast e) (frameCast e) = 1 := by
    norm_num [frameDot, frameCast, e, Fin.sum_univ_succ]
  have hf : frameDot (frameCast f) (frameCast f) = 1 := by
    norm_num [frameDot, frameCast, f, Fin.sum_univ_succ]
  have hef : frameDot (frameCast e) (frameCast f) = 0 := by
    norm_num [frameDot, frameCast, e, f, Fin.sum_univ_succ]
  have hfe : frameDot (frameCast f) (frameCast e) = 0 := by
    norm_num [frameDot, frameCast, e, f, Fin.sum_univ_succ]
  let v : Fin 3 → ℝ := fun i => frameCast e i - a i
  let g := frameFlip v (frameCast f)
  let w : Fin 3 → ℝ := fun i => g i - b i
  have hva : frameFlip v (frameCast e) = a := frameFlip_target _ _ he ha
  have hg : frameDot g g = 1 := (frameFlip_pres _ _ _).trans hf
  have hwb : frameFlip w g = b := frameFlip_target _ _ hg hb
  have hga : frameDot g a = 0 := by
    have H := frameFlip_pres v (frameCast f) (frameCast e)
    rw [hva] at H
    exact H.trans hfe
  have hba : frameDot b a = 0 := by
    calc
      _ = frameDot a b := Finset.sum_congr rfl fun i _ => mul_comm _ _
      _ = 0 := hab
  have hwa₀ : frameDot w a = 0 := by
    change (∑ i, (g i - b i) * a i) = 0
    simp only [sub_mul, Finset.sum_sub_distrib]
    change frameDot g a - frameDot b a = 0
    rw [hga, hba, sub_zero]
  have hwa : frameFlip w (frameFlip v (frameCast e)) = a := by
    rw [hva]
    funext i
    simp [frameFlip, hwa₀]
  obtain ⟨V, hV⟩ := frameFlip_rational_sequence v
  obtain ⟨W, hW⟩ := frameFlip_rational_sequence w
  let A (n : ℕ) := frameFlip (W n) (frameFlip (V n) e)
  let B (n : ℕ) := frameFlip (W n) (frameFlip (V n) f)
  have tA : Tendsto (fun n => frameCast (A n)) atTop (𝓝 a) := by
    simpa only [A, frameCast_flip, hwa] using
      hW _ _ (hV (fun _ => frameCast e) _ tendsto_const_nhds)
  have tB : Tendsto (fun n => frameCast (B n)) atTop (𝓝 b) := by
    have hh : frameFlip w (frameFlip v (frameCast f)) = b := hwb
    simpa only [B, frameCast_flip, hh] using
      hW _ _ (hV (fun _ => frameCast f) _ tendsto_const_nhds)
  have close (S : ℕ → Fin 3 → ℚ) (s : Fin 3 → ℝ)
      (hS : Tendsto (fun n => frameCast (S n)) atTop (𝓝 s)) :
      ∀ᶠ n in atTop, ∀ i, |(S n i : ℝ) - s i| < ε := by
    apply Filter.eventually_all.mpr
    intro i
    simpa only [Real.dist_eq, frameCast] using
      (Metric.tendsto_nhds.mp (tendsto_pi_nhds.mp hS i) ε hε)
  obtain ⟨n, hnA, hnB⟩ := ((close A a tA).and (close B b tB)).exists
  refine ⟨A n, B n, ?_, ?_, ?_, hnA, hnB⟩
  · change frameDot (frameCast (A n)) (frameCast (A n)) = 1
    simpa only [A, frameCast_flip, frameFlip_pres] using he
  · change frameDot (frameCast (B n)) (frameCast (B n)) = 1
    simpa only [B, frameCast_flip, frameFlip_pres] using hf
  · change frameDot (frameCast (A n)) (frameCast (B n)) = 0
    simpa only [A, B, frameCast_flip, frameFlip_pres] using hef

private theorem rational_square_margin
    {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {m : ℕ} (F : Fin m → X → ℝ × ℝ) (hF : ∀ i, Continuous (F i))
    (B : Fin m → Set (ℝ × ℝ)) (L : Fin m → ℝ≥0∞)
    (hL : ∀ i, volume (B i) < L i)
    (hc : ∀ x ∈ K, ∃ i, F i x ∈ B i) :
    let square := fun q : (ℚ × ℚ) × ℚ =>
      Metric.ball ((q.1.1 : ℝ), (q.1.2 : ℝ)) (q.2 : ℝ)
    ∃ (S : Fin m → Finset ((ℚ × ℚ) × ℚ)) (δ : ℝ), 0 < δ ∧
      (∀ i, volume (⋃ q ∈ S i, square q) < L i) ∧
      ∀ x ∈ K, ∃ i, ∃ q ∈ S i, Metric.ball (F i x) δ ⊆ square q := by
  classical
  intro square
  have outer (i : Fin m) :
      ∃ U : Set (ℝ × ℝ), B i ⊆ U ∧ IsOpen U ∧ volume U < L i :=
    exists_isOpen_lt_of_lt (B i) (L i) (hL i)
  choose U hBU hU hUL using outer
  have fit (i : Fin m) (y : ℝ × ℝ) (hy : y ∈ U i) :
      ∃ q : (ℚ × ℚ) × ℚ, 0 < (q.2 : ℝ) ∧
        dist y ((q.1.1 : ℝ), (q.1.2 : ℝ)) < (q.2 : ℝ) / 2 ∧ square q ⊆ U i := by
    obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.mp (hU i) y hy
    obtain ⟨r, hr, hrd⟩ := exists_rat_btwn (show (0 : ℝ) < d / 2 by positivity)
    obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (show y.1 < y.1 + (r : ℝ)/2 by linarith)
    obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (show y.2 < y.2 + (r : ℝ)/2 by linarith)
    let o : ℝ × ℝ := ((a : ℝ), (b : ℝ))
    have hyo : dist y o < (r : ℝ)/2 := by
      change max (dist y.1 (a : ℝ)) (dist y.2 (b : ℝ)) < _
      simp only [max_lt_iff, Real.dist_eq, abs_lt]
      constructor <;> constructor <;> linarith
    refine ⟨((a,b),r), hr, hyo, ?_⟩
    intro z hz
    apply hball
    change dist z y < d
    change dist z o < (r : ℝ) at hz
    calc
      dist z y ≤ dist z o + dist o y := dist_triangle _ _ _
      _ < d := by rw [dist_comm o y]; linarith
  let J := {p : Fin m × ((ℚ × ℚ) × ℚ) //
    0 < (p.2.2 : ℝ) ∧ square p.2 ⊆ U p.1}
  let V (j : J) : Set X := F j.val.1 ⁻¹'
    Metric.ball ((j.val.2.1.1 : ℝ), (j.val.2.1.2 : ℝ)) ((j.val.2.2 : ℝ)/2)
  have hVo (j : J) : IsOpen (V j) := Metric.isOpen_ball.preimage (hF _)
  have hKV : K ⊆ ⋃ j : J, V j := by
    intro x hx
    obtain ⟨i, hi⟩ := hc x hx
    obtain ⟨q, hr, hm, hs⟩ := fit i _ (hBU i hi)
    exact Set.mem_iUnion.mpr ⟨⟨(i,q), hr, hs⟩, hm⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover V hVo hKV
  let S (i : Fin m) : Finset ((ℚ × ℚ) × ℚ) :=
    (s.filter fun j => j.val.1 = i).image fun j => j.val.2
  have hSU (i : Fin m) : (⋃ q ∈ S i, square q) ⊆ U i := by
    intro y hy
    simp only [Set.mem_iUnion] at hy
    obtain ⟨q, hq, hy⟩ := hy
    change q ∈ (s.filter fun j : J => j.val.1 = i).image (fun j => j.val.2) at hq
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
    have he : j.val.1 = i := (Finset.mem_filter.mp hj).2
    simpa only [he] using j.property.2 hy
  have margin (t : Finset J) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ j ∈ t, δ ≤ (j.val.2.2 : ℝ)/2 := by
    induction t using Finset.induction_on with
    | empty => exact ⟨1, by norm_num, by simp⟩
    | @insert j t hj ih =>
      obtain ⟨d, hd, ht⟩ := ih
      refine ⟨min d ((j.val.2.2 : ℝ)/2), lt_min hd (half_pos j.property.1), ?_⟩
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (ht p hp)
  obtain ⟨δ, hδ, hδs⟩ := margin s
  refine ⟨S, δ, hδ, fun i => (measure_mono (hSU i)).trans_lt (hUL i), ?_⟩
  intro x hx
  have hx' := hs hx
  simp only [Set.mem_iUnion] at hx'
  obtain ⟨j, hj, hv⟩ := hx'
  have hmem : j.val.2 ∈ S j.val.1 :=
    Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, rfl⟩, rfl⟩
  refine ⟨j.val.1, j.val.2, hmem, ?_⟩
  let o : ℝ × ℝ := ((j.val.2.1.1 : ℝ), (j.val.2.1.2 : ℝ))
  change dist (F j.val.1 x) o < (j.val.2.2 : ℝ)/2 at hv
  intro y hy
  change dist y (F j.val.1 x) < δ at hy
  change dist y o < (j.val.2.2 : ℝ)
  calc
    dist y o ≤ dist y (F j.val.1 x) + dist (F j.val.1 x) o := dist_triangle _ _ _
    _ < _ := by linarith [hδs j hj]

private theorem coordBox_mem_of_corner_mem
    {ι : Type*} [Fintype ι] {C : Set (ι → ℝ)} (hC : Convex ℝ C)
    (l u y : ι → ℝ) (hlu : ∀ i, l i < u i)
    (hy : ∀ i, l i ≤ y i ∧ y i ≤ u i)
    (hv : ∀ b : ι → Bool, (fun i => if b i = true then u i else l i) ∈ C) :
    y ∈ C := by
  classical
  let V (t : Finset ι) (b : ι → Bool) : ι → ℝ :=
    fun i => if i ∈ t then y i else if b i = true then u i else l i
  have H (t : Finset ι) : ∀ b : ι → Bool, V t b ∈ C := by
    induction t using Finset.induction_on with
    | empty =>
      intro b
      simpa [V] using hv b
    | @insert j t hj ih =>
      intro b
      let k := (y j - l j) / (u j - l j)
      have hd := sub_pos.mpr (hlu j)
      have hk : 0 ≤ k := div_nonneg (sub_nonneg.mpr (hy j).1) hd.le
      have hk' : k ≤ 1 := (div_le_one hd).2 (sub_le_sub_right (hy j).2 _)
      have hmul : k * (u j - l j) = y j - l j := div_mul_cancel₀ _ hd.ne'
      let b₀ := Function.update b j false
      let b₁ := Function.update b j true
      have hc := hC (ih b₀) (ih b₁) (sub_nonneg.mpr hk') hk
        (show 1 - k + k = 1 by ring)
      have e : (1-k) • V t b₀ + k • V t b₁ = V (insert j t) b := by
        funext i
        change (1-k) * V t b₀ i + k * V t b₁ i = V (insert j t) b i
        by_cases hij : i = j
        · subst i
          simp [V, hj, b₀, b₁] <;> linarith only [hmul]
        · by_cases hi : i ∈ t <;> cases hb : b i <;>
            simp [V, b₀, b₁, hij, hi, Function.update_of_ne, hb] <;> ring
      simpa only [e] using hc
  simpa [V] using H Finset.univ (fun _ => false)

theorem compact_convex_outer_rational_hull
    {ι : Type*} [Fintype ι] {K : Set (ι → ℝ)}
    (hK : IsCompact K) (hconv : Convex ℝ K) {η : ℝ} (hη : 0 < η) :
    ∃ V : Finset (ι → ℚ),
      let P := convexHull ℝ ((fun q : ι → ℚ => fun i => (q i : ℝ)) '' (V : Set (ι → ℚ)))
      K ⊆ interior P ∧ ∀ z ∈ P, ∃ x ∈ K, ∀ i, |z i - x i| ≤ η := by
  classical
  have lower (x : K) (i : ι) :
      ∃ l : ℚ, x.val i - η < (l : ℝ) ∧ (l : ℝ) < x.val i :=
    exists_rat_btwn (sub_lt_self _ hη)
  have upper (x : K) (i : ι) :
      ∃ u : ℚ, x.val i < (u : ℝ) ∧ (u : ℝ) < x.val i + η :=
    exists_rat_btwn (lt_add_of_pos_right _ hη)
  choose lo hlo hlo' using lower
  choose hi hhi hhi' using upper
  let B (x : K) : Set (ι → ℝ) :=
    ⋂ i, {z | (lo x i : ℝ) < z i ∧ z i < (hi x i : ℝ)}
  have bo (x : K) : IsOpen (B x) := by
    apply isOpen_iInter_of_finite
    intro i
    have he : Continuous (fun z : ι → ℝ => z i) := continuous_apply i
    have hl : IsOpen {z : ι → ℝ | (lo x i : ℝ) < z i} := isOpen_lt continuous_const he
    have hu : IsOpen {z : ι → ℝ | z i < (hi x i : ℝ)} := isOpen_lt he continuous_const
    exact hl.inter hu
  have hKB : K ⊆ ⋃ x : K, B x := by
    intro z hz
    let x : K := ⟨z, hz⟩
    exact Set.mem_iUnion.mpr ⟨x, Set.mem_iInter.mpr fun i => ⟨hlo' x i, hhi x i⟩⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover B bo hKB
  let corner (x : K) (b : ι → Bool) (i : ι) : ℚ :=
    if b i = true then hi x i else lo x i
  let V : Finset (ι → ℚ) := s.biUnion fun x => Finset.univ.image (corner x)
  let realPt (q : ι → ℚ) : ι → ℝ := fun i => (q i : ℝ)
  let P := convexHull ℝ (realPt '' (V : Set (ι → ℚ)))
  refine ⟨V, ?_⟩
  change K ⊆ interior P ∧ ∀ z ∈ P, ∃ x ∈ K, ∀ i, |z i - x i| ≤ η
  have hcorner (x : K) (hx : x ∈ s) (b : ι → Bool) : realPt (corner x b) ∈ P := by
    apply subset_convexHull ℝ _
    refine ⟨corner x b, ?_, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩⟩
  have boxin (x : K) (hx : x ∈ s) : B x ⊆ P := by
    intro y hy
    have H (i : ι) : (lo x i : ℝ) < y i ∧ y i < (hi x i : ℝ) :=
      Set.mem_iInter.mp hy i
    apply coordBox_mem_of_corner_mem (convex_convexHull ℝ _)
      (fun i => (lo x i : ℝ)) (fun i => (hi x i : ℝ)) y
    · exact fun i => (hlo' x i).trans (hhi x i)
    · exact fun i => ⟨(H i).1.le, (H i).2.le⟩
    · intro b
      have e : realPt (corner x b) =
          fun i => if b i = true then (hi x i : ℝ) else (lo x i : ℝ) := by
        funext i
        by_cases h : b i = true <;> simp [realPt, corner, h]
      rw [← e]
      exact hcorner x hx b
  constructor
  · intro y hy
    have hh := hs hy
    simp only [Set.mem_iUnion] at hh
    obtain ⟨x, hx, hm⟩ := hh
    exact (interior_maximal (boxin x hx) (bo x)) hm
  · let T : Set (ι → ℝ) := {z | ∃ x ∈ K, ∀ i, |z i - x i| ≤ η}
    have hT : Convex ℝ T := by
      intro z hz w hw a b ha hb hab
      obtain ⟨x, hx, hzx⟩ := hz
      obtain ⟨y, hy, hwy⟩ := hw
      refine ⟨a • x + b • y, hconv hx hy ha hb hab, ?_⟩
      intro i
      change |(a*z i + b*w i) - (a*x i + b*y i)| ≤ η
      calc
        _ = |a*(z i-x i) + b*(w i-y i)| := by congr 1; ring
        _ ≤ |a*(z i-x i)| + |b*(w i-y i)| := abs_add_le _ _
        _ = a*|z i-x i| + b*|w i-y i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a*η + b*η := add_le_add (mul_le_mul_of_nonneg_left (hzx i) ha)
          (mul_le_mul_of_nonneg_left (hwy i) hb)
        _ = η := by rw [← add_mul, hab, one_mul]
    have hVT : realPt '' (V : Set (ι → ℚ)) ⊆ T := by
      rintro _ ⟨q, hq, rfl⟩
      change q ∈ s.biUnion (fun x => Finset.univ.image (corner x)) at hq
      obtain ⟨x, _, hqx⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hqx
      refine ⟨x.val, x.property, ?_⟩
      intro i
      have hlu := (hlo' x i).trans (hhi x i)
      have bounds : (lo x i : ℝ) ≤ realPt (corner x b) i ∧
          realPt (corner x b) i ≤ (hi x i : ℝ) := by
        by_cases h : b i = true <;> simp [realPt, corner, h, hlu.le]
      exact abs_le.mpr ⟨by linarith [bounds.1, hlo x i], by linarith [bounds.2, hhi' x i]⟩
    exact fun _ hz => convexHull_min hVT hT hz

set_option maxHeartbeats 1200000 in
theorem rational_orthonormal_polytope_square_cover
    {K : Set (Fin 3 → ℝ)} (hK : IsCompact K) (hconv : Convex ℝ K) {m : ℕ}
    (a b : Fin m → Fin 3 → ℝ)
    (ha : ∀ i, (∑ j, a i j * a i j) = 1) (hb : ∀ i, (∑ j, b i j * b i j) = 1)
    (hab : ∀ i, (∑ j, a i j * b i j) = 0)
    (B : Fin m → Set (ℝ × ℝ)) (L : Fin m → ℝ≥0∞) (hL : ∀ i, volume (B i) < L i)
    (hc : ∀ x ∈ K, ∃ i, ((∑ j, a i j * x j), (∑ j, b i j * x j)) ∈ B i) :
    ∃ (V : Finset (Fin 3 → ℚ)) (A D : Fin m → Fin 3 → ℚ)
      (S : Fin m → Finset ((ℚ × ℚ) × ℚ)),
      let Q := convexHull ℝ ((fun q : Fin 3 → ℚ => fun j => (q j : ℝ)) '' (V : Set _))
      let U := fun i : Fin m => ⋃ (q : (ℚ × ℚ) × ℚ) (_ : q ∈ S i),
        Metric.ball ((q.1.1 : ℝ), (q.1.2 : ℝ)) (q.2 : ℝ)
      K ⊆ interior Q ∧
      (∀ i, (∑ j, (A i j : ℝ) * (A i j : ℝ)) = 1 ∧
            (∑ j, (D i j : ℝ) * (D i j : ℝ)) = 1 ∧
            (∑ j, (A i j : ℝ) * (D i j : ℝ)) = 0) ∧
      (∀ i, volume (U i) < L i) ∧
      ∀ z ∈ Q, ∃ i, ((∑ j, (A i j : ℝ) * z j), (∑ j, (D i j : ℝ) * z j)) ∈ U i := by
  classical
  let F (i : Fin m) (x : Fin 3 → ℝ) := (frameDot (a i) x, frameDot (b i) x)
  have hF (i : Fin m) : Continuous (F i) := by
    unfold F frameDot
    fun_prop
  obtain ⟨S, δ, hδ, hvol, hmargin⟩ := rational_square_margin hK F hF B L hL hc
  let size (x : Fin 3 → ℝ) : ℝ := ∑ j, |x j|
  have hsize : Continuous size := by
    unfold size
    fun_prop
  obtain ⟨R, hR⟩ := (hK.image hsize).bddAbove
  let T := max R 1
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let ε := (δ/4)/T
  have hε : 0 < ε := div_pos (by positivity) hT
  have heT : ε*T = δ/4 := div_mul_cancel₀ _ hT.ne'
  have hex (i : Fin m) := rational_orthonormal_chart_rows (a i) (b i)
    (ha i) (hb i) (hab i) hε
  choose A D hAn hDn hAD hAa hDb using hex
  obtain ⟨V, hVin, hnear⟩ := compact_convex_outer_rational_hull hK hconv
    (η := δ/12) (by positivity)
  have doterr (d t z x : Fin 3 → ℝ) (hd : frameDot d d = 1)
      (hh : ∀ j, |d j - t j| < ε) (hz : ∀ j, |z j - x j| ≤ δ/12) (hx : x ∈ K) :
      |frameDot d z - frameDot t x| < δ := by
    have hu (j : Fin 3) : |d j| ≤ 1 := by
      have H := Finset.single_le_sum (f := fun i => d i * d i)
        (fun i _ => mul_self_nonneg (d i)) (Finset.mem_univ j)
      change d j * d j ≤ frameDot d d at H
      rw [hd] at H
      nlinarith only [H, sq_abs (d j), sq_nonneg (|d j| - 1)]
    have hj (j : Fin 3) :
        |d j * z j - t j * x j| ≤ δ/12 + ε*|x j| := by
      calc
        _ = |d j * (z j - x j) + (d j - t j) * x j| := by congr 1; ring
        _ ≤ |d j * (z j - x j)| + |(d j - t j) * x j| := abs_add_le _ _
        _ = |d j| * |z j - x j| + |d j - t j| * |x j| := by rw [abs_mul, abs_mul]
        _ ≤ 1*(δ/12) + ε*|x j| := add_le_add
          (mul_le_mul (hu j) (hz j) (abs_nonneg _) zero_le_one)
          (mul_le_mul_of_nonneg_right (hh j).le (abs_nonneg _))
        _ = _ := by ring
    have hxR : size x ≤ R := hR ⟨x, hx, rfl⟩
    have hs : (∑ j, |x j|) ≤ T := hxR.trans (le_max_left _ _)
    have H : |frameDot d z - frameDot t x| ≤ 3*(δ/12) + ε*(∑ j, |x j|) := by
      calc
        _ = |∑ j, (d j * z j - t j * x j)| := by simp only [frameDot, Finset.sum_sub_distrib]
        _ ≤ ∑ j, |d j * z j - t j * x j| := by
          simpa only [Real.norm_eq_abs] using
            norm_sum_le Finset.univ (fun j : Fin 3 => d j * z j - t j * x j)
        _ ≤ ∑ j : Fin 3, (δ/12 + ε*|x j|) := Finset.sum_le_sum fun j _ => hj j
        _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          simp [nsmul_eq_mul]
    linarith only [H, mul_le_mul_of_nonneg_left hs hε.le, heT, hδ]
  refine ⟨V, A, D, S, hVin, fun i => ⟨hAn i, hDn i, hAD i⟩, hvol, ?_⟩
  intro z hz
  obtain ⟨x, hx, hzx⟩ := hnear z hz
  obtain ⟨i, q, hq, hsub⟩ := hmargin x hx
  refine ⟨i, Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hq, hsub ?_⟩⟩⟩
  change max (dist (frameDot (frameCast (A i)) z) (frameDot (a i) x))
    (dist (frameDot (frameCast (D i)) z) (frameDot (b i) x)) < δ
  simp only [max_lt_iff, Real.dist_eq]
  exact ⟨doterr _ _ z x (hAn i) (hAa i) hzx hx, doterr _ _ z x (hDn i) (hDb i) hzx hx⟩



end Problem

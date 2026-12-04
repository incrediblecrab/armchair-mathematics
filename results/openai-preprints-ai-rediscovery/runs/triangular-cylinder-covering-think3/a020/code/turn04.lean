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

open scoped RealInnerProductSpace Matrix
open Submodule

namespace RailSheet

private abbrev E := EuclideanSpace ℝ (Fin 2)

private noncomputable def det3 (u v w : Space) : ℝ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) +
  u 1 * (v 2 * w 0 - v 0 * w 2) +
  u 2 * (v 0 * w 1 - v 1 * w 0)

private noncomputable def param {F : Type*} [AddCommGroup F] [Module ℝ F]
    (p v w : F) (x : E) : F := p + x 0 • v + x 1 • w

private noncomputable def paramL {F : Type*} [AddCommGroup F] [Module ℝ F]
    (v w : F) : E →ₗ[ℝ] F where
  toFun x := x 0 • v + x 1 • w
  map_add' x y := by
    change (x 0 + y 0) • v + (x 1 + y 1) • w =
      (x 0 • v + x 1 • w) + (y 0 • v + y 1 • w)
    simp only [add_smul]
    abel
  map_smul' r x := by
    change (r * x 0) • v + (r * x 1) • w = r • (x 0 • v + x 1 • w)
    rw [smul_add, smul_smul, smul_smul]

private theorem frame_area (e : E →ₗᵢ[ℝ] Space) (z : Space) (v w : E) (S : Set E) :
    area ((fun x : E => z + e (x 0 • v + x 1 • w)) '' S) =
      Real.sqrt (inner ℝ v v * inner ℝ w w - (inner ℝ v w)^2) *
        (volume S).toReal := by
  classical
  let L := paramL v w
  have hd : L.det = v 0 * w 1 - w 0 * v 1 := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
      Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, L, paramL]
  have dot (a b : E) : inner ℝ a b = a 0*b 0+a 1*b 1 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, mul_comm]
  have hg : inner ℝ v v * inner ℝ w w - (inner ℝ v w)^2 = L.det^2 := by
    rw [dot v v, dot w w, dot v w, hd]
    ring
  have hL : volume (L '' S) = ENNReal.ofReal |L.det| * volume S :=
    Measure.addHaar_image_linearMap volume L S
  let f (y : E) := z + e y
  have hi : Isometry f := (isometry_add_left z).comp e.isometry
  have hS : (fun x : E => z + e (x 0 • v + x 1 • w)) '' S = f '' (L '' S) := by
    rw [Set.image_image]
    rfl
  have hv : (Measure.euclideanHausdorffMeasure (Module.finrank ℝ E) :
      Measure E) = volume := InnerProductSpace.euclideanHausdorffMeasure_eq_volume
  have hdim : Module.finrank ℝ E = 2 := by simp [E]
  rw [hdim] at hv
  rw [hS, area, hi.euclideanHausdorffMeasure_image, hv, hL, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), hg, Real.sqrt_sq_eq_abs]

private theorem param_price (u p v w : Space) (hu : ‖u‖ = 1) (S : Set E) :
    shadowArea (param p v w '' S) u = |det3 u v w| * (volume S).toReal := by
  classical
  have hne : u ≠ 0 := by rintro rfl; simp at hu
  let V : Submodule ℝ Space := (ℝ ∙ u)ᗮ
  have hdim : Module.finrank ℝ V = 2 := by
    have H : Module.finrank ℝ (ℝ ∙ u) + Module.finrank ℝ V =
        Module.finrank ℝ Space := (ℝ ∙ u).finrank_add_finrank_orthogonal
    have hline : Module.finrank ℝ (ℝ ∙ u) = 1 := finrank_span_singleton hne
    have hthree : Module.finrank ℝ Space = 3 := by simp [Space]
    omega
  have hperp (a : Space) : inner ℝ u (projection u a) = 0 := by
    simp [projection, inner_sub_right, real_inner_smul_right, hu]
  have hmem (a : Space) : projection u a ∈ V := by
    intro x hx
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    simp [real_inner_smul_left, hperp]
  let B : OrthonormalBasis (Fin 2) ℝ V := (stdOrthonormalBasis ℝ V).reindex (finCongr hdim)
  let e : E →ₗᵢ[ℝ] Space := V.subtypeₗᵢ.comp B.repr.symm.toLinearIsometry
  let q := B.repr ⟨projection u v, hmem v⟩
  let t := B.repr ⟨projection u w, hmem w⟩
  have hq : e q = projection u v := by simp [e, q]
  have ht : e t = projection u w := by simp [e, t]
  have dot (a b : Space) : inner ℝ a b =
      a 0*b 0+a 1*b 1+a 2*b 2 := by
    simp [PiLp.inner_apply, Fin.sum_univ_succ, RCLike.inner_apply, mul_comm, add_assoc]
  have gram (a b : Space) : (det3 u a b)^2 =
      inner ℝ u u * (inner ℝ a a * inner ℝ b b - (inner ℝ a b)^2) -
      inner ℝ a a * (inner ℝ u b)^2 - inner ℝ b b * (inner ℝ u a)^2 +
      2 * inner ℝ u a * inner ℝ u b * inner ℝ a b := by
    simp only [det3, dot]
    ring
  have coord (a : Space) (i : Fin 3) : projection u a i = a i-inner ℝ u a*u i := rfl
  have hdet : det3 u (projection u v) (projection u w) = det3 u v w := by
    simp only [det3, coord]
    ring
  have hGram : inner ℝ q q * inner ℝ t t - (inner ℝ q t)^2 = (det3 u v w)^2 := by
    have H := gram (projection u v) (projection u w)
    rw [hdet, hperp v, hperp w, real_inner_self_eq_norm_sq u, hu, ← hq, ← ht] at H
    simpa [e.inner_map_map] using H.symm
  unfold shadowArea
  rw [Set.image_image]
  calc
    _ = area ((fun x : E => projection u p + e (x 0 • q + x 1 • t)) '' S) := by
      apply congrArg area
      apply Set.image_congr
      intro x _
      change projection u (p + x 0 • v + x 1 • w) =
        projection u p + e (x 0 • q + x 1 • t)
      rw [map_add, map_smul, map_smul, hq, ht]
      simp only [projection, inner_add_right, real_inner_smul_right, smul_sub,
        smul_smul, add_smul]
      abel
    _ = _ := by rw [frame_area, hGram, Real.sqrt_sq_eq_abs]

private theorem sheet_price {K : Set Space} {m : ℕ} (C : Fin m → Cylinder)
    (hc : Covers K C) (S : Set E) (p v w : Space) (hin : param p v w '' S ⊆ K)
    {r : ℝ} (hr : 0 ≤ r) (haxis : ∀ i, r ≤ |det3 (C i).axis v w|) :
    r*(volume S).toReal ≤ totalArea C := by
  classical
  have hn : 0 ≤ totalArea C :=
    Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)
  by_cases hfin : volume S = ⊤
  · simpa [hfin] using hn
  let D (i : Fin m) := S ∩ (param p v w ⁻¹' (C i).carrier)
  have hD (i) : volume (D i) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (measure_mono Set.inter_subset_left)
  have cov : S ⊆ ⋃ i, D i := by
    intro x hx
    obtain ⟨i,hi⟩ := hc _ (hin ⟨x,hx,rfl⟩)
    exact Set.mem_iUnion.mpr ⟨i,hx,hi⟩
  have hsum : volume S ≤ ENNReal.ofReal (∑ i, (volume (D i)).toReal) := by
    calc
      _ ≤ volume (⋃ i, D i) := measure_mono cov
      _ ≤ ∑ i, volume (D i) := by simpa only [tsum_fintype] using measure_iUnion_le D
      _ = _ := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        · exact Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_toReal (hD i)).symm
        · exact fun _ _ => ENNReal.toReal_nonneg
  have hs : (volume S).toReal ≤ ∑ i, (volume (D i)).toReal := by
    simpa only [ENNReal.toReal_ofReal (Finset.sum_nonneg
      (fun _ _ => ENNReal.toReal_nonneg))] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum
  calc
    _ ≤ r * ∑ i, (volume (D i)).toReal := mul_le_mul_of_nonneg_left hs hr
    _ = _ := Finset.mul_sum ..
    _ ≤ totalArea C := by
      apply Finset.sum_le_sum
      intro i _
      calc
        _ ≤ |det3 (C i).axis v w| * (volume (D i)).toReal :=
          mul_le_mul_of_nonneg_right (haxis i) ENNReal.toReal_nonneg
        _ = shadowArea (param p v w '' D i) (C i).axis :=
          (param_price _ _ _ _ (C i).unit_axis _).symm
        _ ≤ area (C i).base := by
          apply ENNReal.toReal_mono (C i).finite_area
          apply measure_mono
          rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
          have H : param p v w x ∈ (C i).carrier := hx.2
          rwa [quarterGrid_carrier_eq_preimage] at H

private noncomputable def chart (a b c : Space) : E →ᵃ[ℝ] Space where
  toFun := param a (b-a) (c-a)
  linear := paramL (b-a) (c-a)
  map_vadd' y x := by
    change a + (x 0 + y 0) • (b-a) + (x 1 + y 1) • (c-a) =
      (x 0 • (b-a) + x 1 • (c-a)) + (a + y 0 • (b-a) + y 1 • (c-a))
    simp only [add_smul]
    abel

private def x₀ : E := WithLp.toLp 2 ![(1:ℝ),0]
private def x₁ : E := WithLp.toLp 2 ![(0:ℝ),1]
private def refTri : Set E := convexHull ℝ {0,x₀,x₁}

private theorem tri_image (a b c : Space) :
    param a (b-a) (c-a) '' refTri = convexHull ℝ {a,b,c} := by
  have h0 : chart a b c 0 = a := by
    change a + (0:ℝ) • (b-a) + (0:ℝ) • (c-a) = a
    simp
  have h1 : chart a b c x₀ = b := by
    change a + (1:ℝ) • (b-a) + (0:ℝ) • (c-a) = b
    simp
  have h2 : chart a b c x₁ = c := by
    change a + (0:ℝ) • (b-a) + (1:ℝ) • (c-a) = c
    simp
  change chart a b c '' convexHull ℝ {0,x₀,x₁} = _
  rw [(chart a b c).image_convexHull]
  simp only [Set.image_insert_eq, Set.image_singleton, h0, h1, h2]

private noncomputable def projL (u : Space) : Space →ₗ[ℝ] Space where
  toFun := projection u
  map_add' x y := by
    simp only [projection,inner_add_right,add_smul]
    abel
  map_smul' r x := by
    change projection u (r • x) = r • projection u x
    simp only [projection,real_inner_smul_right,smul_sub,smul_smul]

private theorem price_collapse (a b c d u : Space) (hu : ‖u‖ = 1)
    (h : projection u '' {a,b,c,d} = projection u '' {a,c,d}) :
    shadowArea (convexHull ℝ {a,b,c,d}) u =
      |det3 u (c-a) (d-a)| * (volume refTri).toReal := by
  rw [← param_price u a (c-a) (d-a) hu refTri, tri_image]
  apply congrArg area
  change (projL u).toAffineMap '' convexHull ℝ {a,b,c,d} =
    (projL u).toAffineMap '' convexHull ℝ {a,c,d}
  rw [(projL u).toAffineMap.image_convexHull, (projL u).toAffineMap.image_convexHull]
  exact congrArg (convexHull ℝ) h

private theorem min_le_shadow (K : Set Space) (u : Space) (hu : ‖u‖ = 1) :
    minShadowArea K ≤ shadowArea K u :=
  csInf_le ⟨0, by rintro _ ⟨_,_,rfl⟩; exact ENNReal.toReal_nonneg⟩ ⟨u,hu,rfl⟩

private theorem shift (u x : Space) (hu : ‖u‖ = 1) (t : ℝ) :
    projection u (x+t•u) = projection u x := by
  simp only [projection, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hu, one_pow, mul_one, add_smul]
  abel

private theorem addC (x y : Space) (i : Fin 3) : (x+y) i = x i + y i := rfl
private theorem subC (x y : Space) (i : Fin 3) : (x-y) i = x i - y i := rfl
private theorem smulC (r : ℝ) (x : Space) (i : Fin 3) : (r•x) i = r*x i := rfl

private noncomputable def detL (v w : Space) : Space →ₗ[ℝ] ℝ where
  toFun u := det3 u v w
  map_add' u t := by simp only [det3,addC]; ring
  map_smul' t u := by
    change det3 (t • u) v w = t * det3 u v w
    simp only [det3,smulC]
    ring

private theorem half_of_sheet_directions (a b c d : Space) {m : ℕ}
    (C : Fin m → Cylinder) (hc : Covers (convexHull ℝ {a,b,c,d}) C)
    (hdir : ∀ i, minShadowArea (convexHull ℝ {a,b,c,d}) ≤
      2 * |det3 (C i).axis (c-a) ((1/2 : ℝ) • b + (1/2 : ℝ) • d - a)| *
        (volume refTri).toReal) :
    minShadowArea (convexHull ℝ {a,b,c,d}) / 2 ≤ totalArea C := by
  classical
  let K := convexHull ℝ ({a,b,c,d} : Set Space)
  let z := (1/2 : ℝ) • b + (1/2 : ℝ) • d
  have ha : a ∈ K := subset_convexHull ℝ _ (by simp)
  have hb : b ∈ K := subset_convexHull ℝ _ (by simp)
  have hc' : c ∈ K := subset_convexHull ℝ _ (by simp)
  have hd : d ∈ K := subset_convexHull ℝ _ (by simp)
  have hz : z ∈ K := (convex_convexHull ℝ _) hb hd
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hin : param a (c-a) (z-a) '' refTri ⊆ K := by
    rw [tri_image]
    apply convexHull_min _ (convex_convexHull ℝ _)
    intro x hx
    rcases (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hx :
      x = a ∨ x = c ∨ x = z) with rfl | rfl | rfl
    · exact ha
    · exact hc'
    · exact hz
  let J (i : Fin m) := |det3 (C i).axis (c-a) (z-a)|
  obtain ⟨o,_⟩ := hc a ha
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ J ⟨o,Finset.mem_univ _⟩
  have hp := sheet_price C hc refTri a (c-a) (z-a) hin
    (r := J j) (abs_nonneg _) (fun i => hj i (Finset.mem_univ i))
  have hdj : minShadowArea K ≤ 2 * J j * (volume refTri).toReal := hdir j
  change minShadowArea K / 2 ≤ totalArea C
  linarith only [hdj,hp]

theorem opposite_edge_cylinder_cover (a b c d : Space) {m : ℕ}
    (C : Fin m → Cylinder) (hc : Covers (convexHull ℝ {a,b,c,d}) C)
    (hax : ∀ i, (∃ t : ℝ, b = a + t • (C i).axis) ∨
                (∃ t : ℝ, d = c + t • (C i).axis)) :
    minShadowArea (convexHull ℝ {a,b,c,d}) / 2 ≤ totalArea C := by
  apply half_of_sheet_directions a b c d C hc
  intro i
  let u := (C i).axis
  let z := (1/2 : ℝ) • b + (1/2 : ℝ) • d
  have hu : ‖u‖ = 1 := (C i).unit_axis
  apply (min_le_shadow _ u hu).trans
  apply le_of_eq
  rcases hax i with ⟨t,ht⟩ | ⟨t,ht⟩
  · have hpb : projection u b = projection u a := ht ▸ shift u a hu t
    have H := price_collapse a b c d u hu (by
      ext x
      simp only [Set.image_insert_eq,Set.image_singleton,hpb,Set.mem_insert_iff,
        Set.mem_singleton_iff]
      tauto)
    have hdet : 2*det3 u (c-a) (z-a) = det3 u (c-a) (d-a) := by
      change b = a+t•u at ht
      simp only [z, ht, det3, addC, subC, smulC]
      ring
    have Habs := congrArg abs hdet
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at Habs
    exact H.trans (congrArg (fun x : ℝ => x*(volume refTri).toReal) Habs.symm)
  · have hpd : projection u d = projection u c := ht ▸ shift u c hu t
    have H := price_collapse a d c b u hu (by
      ext x
      simp only [Set.image_insert_eq,Set.image_singleton,hpd,Set.mem_insert_iff,
        Set.mem_singleton_iff]
      tauto)
    have hset : ({a,d,c,b} : Set Space) = {a,b,c,d} := by ext x; simp; tauto
    rw [hset] at H
    have hdet : 2*det3 u (c-a) (z-a) = det3 u (c-a) (b-a) := by
      change d = c+t•u at ht
      simp only [z, ht, det3, addC, subC, smulC]
      ring
    have Habs := congrArg abs hdet
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at Habs
    exact H.trans (congrArg (fun x : ℝ => x*(volume refTri).toReal) Habs.symm)

private theorem edge_budget (p q r s : Space) :
    minShadowArea (convexHull ℝ {p,q,r,s}) * ‖q-p‖ ≤
      |det3 (q-p) (r-p) (s-p)| * (volume refTri).toReal := by
  by_cases h : q-p = 0
  · rw [h,norm_zero,mul_zero]
    exact mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg
  have hn : 0 < ‖q-p‖ := norm_pos_iff.mpr h
  let u := ‖q-p‖⁻¹ • (q-p)
  have hu : ‖u‖ = 1 := by
    rw [show ‖u‖ = ‖(‖q-p‖⁻¹ : ℝ)‖ * ‖q-p‖ from norm_smul _ _,
      Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hn.le),inv_mul_cancel₀ hn.ne']
  have he : ‖q-p‖ • u = q-p := by simp [u,smul_smul,hn.ne']
  have hq : projection u q = projection u p := by
    calc
      projection u q = projection u (p + ‖q-p‖ • u) := by rw [he]; abel_nf
      _ = _ := shift u p hu _
  have H := price_collapse p q r s u hu (by
    ext x
    simp only [Set.image_insert_eq,Set.image_singleton,hq,Set.mem_insert_iff,
      Set.mem_singleton_iff]
    tauto)
  have he' : det3 (q-p) (r-p) (s-p) = ‖q-p‖ * det3 u (r-p) (s-p) := by
    calc
      _ = detL (r-p) (s-p) (‖q-p‖ • u) := by rw [he]; rfl
      _ = _ := (detL (r-p) (s-p)).map_smul _ _
  calc
    _ ≤ shadowArea (convexHull ℝ {p,q,r,s}) u * ‖q-p‖ :=
      mul_le_mul_of_nonneg_right (min_le_shadow _ u hu) hn.le
    _ = _ := by rw [H,he',abs_mul,abs_of_nonneg hn.le]; ring

set_option maxHeartbeats 1000000 in
theorem tetrahedral_edge_cone_cover (a b c d : Space) {m : ℕ}
    (C : Fin m → Cylinder) (hc : Covers (convexHull ℝ {a,b,c,d}) C)
    (hax : ∀ i, ∃ t : Fin 4 → ℝ, (∀ j, 0 ≤ t j) ∧
      ((C i).axis = ∑ j, t j • (![a-b,d-c,d-a,c-b] : Fin 4 → Space) j ∨
       (C i).axis = -(∑ j, t j • (![a-b,d-c,d-a,c-b] : Fin 4 → Space) j))) :
    minShadowArea (convexHull ℝ {a,b,c,d}) / 2 ≤ totalArea C := by
  classical
  let K := convexHull ℝ ({a,b,c,d} : Set Space)
  let M := (volume refTri).toReal
  let z := (1/2 : ℝ) • b + (1/2 : ℝ) • d
  let g : Fin 4 → Space := ![a-b,d-c,d-a,c-b]
  let D := det3 (a-b) (c-a) (z-a)
  have gen (j : Fin 4) : det3 (g j) (c-a) (z-a) = D := by
    fin_cases j <;> simp [g,D,z,det3,subC,addC,smulC] <;> ring
  have edge (p q r s : Space)
      (hs : ({p,q,r,s} : Set Space) = {a,b,c,d})
      (hd : det3 (q-p) (r-p) (s-p) = -(2*D)) :
      minShadowArea K * ‖q-p‖ ≤ 2 * |D| * M := by
    have H := edge_budget p q r s
    rw [hs,hd,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at H
    exact H
  have cap (j : Fin 4) : minShadowArea K * ‖g j‖ ≤ 2 * |D| * M := by
    fin_cases j
    · apply edge b a d c
      · ext x; simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; tauto
      · simp only [D,z,det3,subC,addC,smulC]; ring
    · apply edge c d a b
      · ext x; simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; tauto
      · simp only [D,z,det3,subC,addC,smulC]; ring
    · apply edge a d b c
      · ext x; simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; tauto
      · simp only [D,z,det3,subC,addC,smulC]; ring
    · apply edge b c a d
      · ext x; simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; tauto
      · simp only [D,z,det3,subC,addC,smulC]; ring
  apply half_of_sheet_directions a b c d C hc
  intro i
  let u := (C i).axis
  have hu : ‖u‖ = 1 := (C i).unit_axis
  obtain ⟨t,ht,hdir⟩ := hax i
  change u = (∑ j, t j • g j) ∨ u = -(∑ j, t j • g j) at hdir
  have hn : 0 ≤ minShadowArea K :=
    le_csInf ⟨_,u,hu,rfl⟩ (by rintro _ ⟨_,_,rfl⟩; exact ENNReal.toReal_nonneg)
  have normeq : ‖u‖ = ‖∑ j, t j • g j‖ := by
    rcases hdir with H | H
    · rw [H]
    · rw [H,norm_neg]
  have length : 1 ≤ ∑ j, t j * ‖g j‖ := by
    calc
      1 = ‖∑ j, t j • g j‖ := hu.symm.trans normeq
      _ ≤ ∑ j, ‖t j • g j‖ := norm_sum_le _ _
      _ = _ := Finset.sum_congr rfl fun j _ => by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (ht j)]
  let L := detL (c-a) (z-a)
  have lin : L (∑ j, t j • g j) = (∑ j, t j)*D := by
    rw [map_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul]
    change t j * det3 (g j) (c-a) (z-a) = _
    rw [gen]
  have hd : |L u| = (∑ j, t j) * |D| := by
    have he : |L u| = |L (∑ j, t j • g j)| := by
      rcases hdir with H | H
      · rw [H]
      · rw [H,map_neg,abs_neg]
    rw [he,lin,abs_mul,abs_of_nonneg (Finset.sum_nonneg (s := Finset.univ) fun j _ => ht j)]
  change minShadowArea K ≤ 2 * |L u| * M
  calc
    _ = minShadowArea K * 1 := (mul_one _).symm
    _ ≤ minShadowArea K * ∑ j, t j * ‖g j‖ := mul_le_mul_of_nonneg_left length hn
    _ = ∑ j, t j * (minShadowArea K * ‖g j‖) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ ∑ j, t j * (2 * |D| * M) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (cap j) (ht j)
    _ = _ := by rw [← Finset.sum_mul,hd]; ring

private noncomputable def crossMid (a b c d : Space) : Space :=
  (1/2 : ℝ) • ((d-a)+(c-b))

private theorem oriented_cover (a b c d : Space) {m : ℕ}
    (C : Fin m → Cylinder) (hc : Covers (convexHull ℝ {a,b,c,d}) C)
    (hax : ∀ i, ∃ k x y z : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧
      (C i).axis = k • (x • (a-b) + y • (d-c) + z • crossMid a b c d)) :
    minShadowArea (convexHull ℝ {a,b,c,d}) / 2 ≤ totalArea C := by
  apply tetrahedral_edge_cone_cover a b c d C hc
  intro i
  obtain ⟨k,x,y,z,hx,hy,hz,hu⟩ := hax i
  refine ⟨![|k| * x, |k| * y, |k| * (z/2), |k| * (z/2)], ?_, ?_⟩
  · intro j
    fin_cases j <;> simp <;> positivity
  · rw [hu]
    by_cases hk : 0 ≤ k
    · left
      simp [Fin.sum_univ_succ, abs_of_nonneg hk, crossMid] <;> module
    · right
      simp [Fin.sum_univ_succ, abs_of_neg (lt_of_not_ge hk), crossMid] <;> module

private theorem orient_pair (a b : Space) (x : ℝ) :
    ∃ p q : Space, ((p = a ∧ q = b) ∨ (p = b ∧ q = a)) ∧
      x • (b-a) = |x| • (q-p) := by
  by_cases h : 0 ≤ x
  · exact ⟨a,b,Or.inl ⟨rfl,rfl⟩,by rw [abs_of_nonneg h]⟩
  · exact ⟨b,a,Or.inr ⟨rfl,rfl⟩,by rw [abs_of_neg (lt_of_not_ge h)]; module⟩

private theorem cramer (A B W v : Space) :
    det3 A B W • v =
      det3 v B W • A + det3 A v W • B + det3 A B v • W := by
  ext i
  fin_cases i <;> simp only [addC,smulC,det3] <;> ring

/-- Two opposite edge directions and any one further direction, in the physical metric. -/
set_option maxHeartbeats 1000000 in
theorem tetrahedral_two_edges_one_direction (a b c d v : Space) {m : ℕ}
    (C : Fin m → Cylinder) (hc : Covers (convexHull ℝ {a,b,c,d}) C)
    (hax : ∀ i, (∃ k : ℝ, (C i).axis = k • (b-a)) ∨
                (∃ k : ℝ, (C i).axis = k • (d-c)) ∨
                (∃ k : ℝ, (C i).axis = k • v)) :
    minShadowArea (convexHull ℝ {a,b,c,d}) / 2 ≤ totalArea C := by
  classical
  let A := b-a
  let B := d-c
  let W := crossMid a b c d
  let D := det3 A B W
  by_cases hD : D = 0
  · by_cases hab : b = a
    · apply opposite_edge_cylinder_cover a b c d C hc
      exact fun i => Or.inl ⟨0,by simp [hab]⟩
    · have hlen : 0 < ‖b-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
      have hd : det3 (b-a) (c-a) (d-a) = -D := by
        simp only [D,A,B,W,crossMid,det3,subC,addC,smulC]
        ring
      have hh := edge_budget a b c d
      rw [hd,hD,neg_zero,abs_zero,zero_mul] at hh
      have hmin : minShadowArea (convexHull ℝ {a,b,c,d}) ≤ 0 := by
        by_contra! h
        exact (not_lt_of_ge hh) (mul_pos h hlen)
      have hn : 0 ≤ totalArea C := Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)
      linarith only [hmin,hn]
  obtain ⟨x,y,z,hv⟩ : ∃ x y z : ℝ, v = x • (b-a) + y • (d-c) + z • crossMid a b c d := by
    refine ⟨D⁻¹ * det3 v B W,D⁻¹ * det3 A v W,D⁻¹ * det3 A B v,?_⟩
    calc
      v = D⁻¹ • (det3 A B W • v) := by
        change v = D⁻¹ • (D • v)
        rw [smul_smul,inv_mul_cancel₀ hD,one_smul]
      _ = _ := by rw [cramer A B W v]; simp only [smul_add,smul_smul]; rfl
  obtain ⟨k,X,Y,Z,hZ,Hv⟩ : ∃ k X Y Z : ℝ, 0 ≤ Z ∧
      v = k • (X • (b-a) + Y • (d-c) + Z • crossMid a b c d) := by
    by_cases hz : 0 ≤ z
    · exact ⟨1,x,y,z,hz,by simpa using hv⟩
    · refine ⟨-1,-x,-y,-z,by linarith,?_⟩
      rw [hv]
      module
  obtain ⟨p,q,hpq,hX⟩ := orient_pair a b X
  obtain ⟨r,s,hrs,hY⟩ := orient_pair c d Y
  have hset : ({q,p,r,s} : Set Space) = {a,b,c,d} := by
    rcases hpq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases hrs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      ext e <;> simp only [Set.mem_insert_iff,Set.mem_singleton_iff] <;> tauto
  have hmid : crossMid a b c d = crossMid q p r s := by
    rcases hpq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases hrs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> unfold crossMid <;> module
  obtain ⟨e,he⟩ : ∃ e : ℝ, b-a = e • (q-p) := by
    rcases hpq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨1,by simp⟩
    · exact ⟨-1,by simp⟩
  obtain ⟨f,hf⟩ : ∃ f : ℝ, d-c = f • (s-r) := by
    rcases hrs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨1,by simp⟩
    · exact ⟨-1,by simp⟩
  rw [hX,hY,hmid] at Hv
  rw [← hset] at hc ⊢
  apply oriented_cover q p r s C hc
  intro i
  rcases hax i with ⟨g,hg⟩ | ⟨g,hg⟩ | ⟨g,hg⟩
  · refine ⟨g*e,1,0,0,by norm_num,le_rfl,le_rfl,?_⟩
    rw [hg,he,smul_smul]
    simp
  · refine ⟨g*f,0,1,0,le_rfl,by norm_num,le_rfl,?_⟩
    rw [hg,hf,smul_smul]
    simp
  · refine ⟨g*k,|X|,|Y|,Z,abs_nonneg _,abs_nonneg _,hZ,?_⟩
    rw [hg,Hv,smul_smul]

end RailSheet



end Problem

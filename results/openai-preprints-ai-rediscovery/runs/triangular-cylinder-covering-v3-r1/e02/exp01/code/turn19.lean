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

theorem cut_slice_trapezoid {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ConcaveOn ℝ (Icc a b) f) (hc : ContinuousOn f (Icc a b)) :
    (b-a)*(f a+f b)/2 ≤ ∫ t in a..b, f t := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  let c := (b*f a-a*f b)/(b-a)
  let d := (f b-f a)/(b-a)
  have hi : IntervalIntegrable (fun t : ℝ => d*t) volume a b :=
    (show Continuous (fun t : ℝ => d*t) by fun_prop).intervalIntegrable _ _
  have hci : IntervalIntegrable (fun _ : ℝ => c) volume a b := intervalIntegrable_const
  have hle (t : ℝ) (ht : t ∈ Icc a b) : c+d*t ≤ f t := by
    let x := (b-t)/(b-a)
    let y := (t-a)/(b-a)
    have hd := sub_pos.mpr hlt
    have hxy : x+y=1 := by dsimp [x,y]; field_simp; ring
    have h := hf.2 (show a ∈ Icc a b from ⟨le_rfl,hab⟩)
      (show b ∈ Icc a b from ⟨hab,le_rfl⟩)
      (div_nonneg (sub_nonneg.mpr ht.2) hd.le : 0 ≤ x)
      (div_nonneg (sub_nonneg.mpr ht.1) hd.le : 0 ≤ y) hxy
    simp only [smul_eq_mul] at h
    have he : x*a+y*b=t := by dsimp [x,y]; field_simp; ring
    rw [he] at h
    calc
      c+d*t = x*f a+y*f b := by dsimp [c,d,x,y]; ring
      _ ≤ f t := h
  have hmono := intervalIntegral.integral_mono_on hab (hci.add hi)
    (hc.intervalIntegrable_of_Icc hab) hle
  change (∫ t in a..b, c+d*t) ≤ ∫ t in a..b, f t at hmono
  rw [intervalIntegral.integral_add hci hi, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id, smul_eq_mul] at hmono
  calc
    (b-a)*(f a+f b)/2 = (b-a)*c+d*((b^2-a^2)/2) := by
      dsimp [c,d]; field_simp; ring
    _ ≤ _ := hmono

theorem cut_slice_tent {f : ℝ → ℝ} {H t : ℝ} (ht : t ∈ Icc 0 H)
    (hf : ConcaveOn ℝ (Icc 0 H) f) (hc : ContinuousOn f (Icc 0 H))
    (h₀ : 0 ≤ f 0) (hH : 0 ≤ f H) :
    H*f t/2 ≤ ∫ z in 0..H, f z := by
  have sl : Icc 0 t ⊆ Icc 0 H := fun _ hz => ⟨hz.1,hz.2.trans ht.2⟩
  have sr : Icc t H ⊆ Icc 0 H := fun _ hz => ⟨ht.1.trans hz.1,hz.2⟩
  have hl := cut_slice_trapezoid ht.1 (hf.subset sl (convex_Icc ..)) (hc.mono sl)
  have hr := cut_slice_trapezoid ht.2 (hf.subset sr (convex_Icc ..)) (hc.mono sr)
  have he : (∫ z in 0..t, f z) + (∫ z in t..H, f z) = ∫ z in 0..H, f z :=
    intervalIntegral.integral_add_adjacent_intervals
      ((hc.mono sl).intervalIntegrable_of_Icc ht.1)
      ((hc.mono sr).intervalIntegrable_of_Icc ht.2)
  linarith only [hl,hr,he,mul_nonneg ht.1 h₀,mul_nonneg (sub_nonneg.mpr ht.2) hH]

theorem cut_shallow_truncation_certificate {k l τ : ℝ}
    (hk : 0 ≤ k) (hkl : k ≤ l) (hl : l ≤ 1)
    (hτ : τ ∈ Icc 0 (1/10 : ℝ)) :
    let H := 1 - τ*(1-l)
    let g := fun z : ℝ => Real.sqrt (1-z*(1-z))
    (l < 1 ∧ l ≤ 1-τ ∧ 1-k ≤ 2*H*(1-l)) ∨
    (∃ b : ℝ, 0 < b ∧ b ≤ k ∧ b ≤ 1-τ ∧ k*l ≤ 2*H*b^2) ∨
    (∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ A+B = 1 ∧ A*k+B*l ≤ 1-τ ∧
      A*g k = B*g l ∧ g k + g l ≤ 2*H) := by
  dsimp only
  set H := 1 - τ*(1-l)
  set g := fun z : ℝ => Real.sqrt (1-z*(1-z))
  have hl0 := hk.trans hkl
  have hk1 := hkl.trans hl
  have hH : 9/10 ≤ H := by
    dsimp [H]
    nlinarith only [hτ.2, mul_nonneg hτ.1 hl0]
  by_cases hs : l ≤ 2/5
  · left
    refine ⟨by linarith, by linarith only [hs,hτ.2], ?_⟩
    nlinarith only [hk, hs, hH, mul_nonneg (sub_nonneg.mpr hH) (sub_nonneg.mpr hl)]
  right
  by_cases hb : 2/3 ≤ k
  · left
    refine ⟨min k (1-τ), lt_min (by linarith) (by linarith only [hτ.2]),
      min_le_left _ _, min_le_right _ _, ?_⟩
    rcases le_total k (1-τ) with h | h
    · rw [min_eq_left h]
      have h1 := mul_le_mul_of_nonneg_left hl hk
      have h2 := mul_nonneg (sub_nonneg.mpr hb) hk
      nlinarith only [h1,h2,hk,mul_nonneg (sub_nonneg.mpr hH) (sq_nonneg k)]
    · rw [min_eq_right h]
      have h1 : k*l ≤ 1 := (mul_le_mul_of_nonneg_left hl hk).trans (by simpa using hk1)
      have h2 : (9/10 : ℝ)^2 ≤ (1-τ)^2 := by
        apply pow_le_pow_left₀ (by norm_num)
        linarith only [hτ.2]
      nlinarith only [h1,h2,mul_nonneg (sub_nonneg.mpr hH) (sq_nonneg (1-τ))]
  right
  have hg (z : ℝ) (hz : z ∈ Icc 0 1) :
      1/2 ≤ g z ∧ g z ≤ 1 ∧ (g z)^2 = 1-z*(1-z) := by
    have hh : 0 ≤ 1-z*(1-z) := by nlinarith only [sq_nonneg (z-1/2)]
    have he : (g z)^2 = 1-z*(1-z) := Real.sq_sqrt hh
    have hn : 0 ≤ g z := Real.sqrt_nonneg _
    have hu : 1-z*(1-z) ≤ 1 := by linarith only [mul_nonneg hz.1 (sub_nonneg.mpr hz.2)]
    exact ⟨by nlinarith only [he, hn, sq_nonneg (z-1/2), sq_nonneg (g z-1/2)],
      Real.sqrt_le_one.mpr hu, he⟩
  obtain ⟨hka,hkb,hks⟩ := hg k ⟨hk,hk1⟩
  obtain ⟨hla,hlb,hls⟩ := hg l ⟨hl0,hl⟩
  have hd : 0 < g k + g l := by linarith
  let A := g l / (g k + g l)
  let B := g k / (g k + g l)
  have hA : 1/3 ≤ A := (le_div_iff₀ hd).mpr (by linarith only [hla,hkb])
  have hB : 0 ≤ B := div_nonneg (by linarith only [hka]) hd.le
  have hadd : A+B = 1 := by dsimp [A,B]; field_simp; ring
  refine ⟨A,B,by linarith,hB,hadd,?_,?_,?_⟩
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hk1),
      mul_nonneg hB (sub_nonneg.mpr hl), hadd, le_of_not_ge hb, hτ.2]
  · change g l / (g k + g l) * g k = g k / (g k + g l) * g l
    ring
  · have hgain : l*(1-l) ≤ 2*(1-g l) := by nlinarith only [hls,sq_nonneg (1-g l)]
    have hτl : 4*τ ≤ l := by linarith only [le_of_not_ge hs,hτ.2]
    change g k + g l ≤ 2*(1-τ*(1-l))
    nlinarith only [hgain, hkb, mul_nonneg (sub_nonneg.mpr hτl) (sub_nonneg.mpr hl)]

theorem cut_benchmark_width_integral {f : ℝ → ℝ} {k l p q : ℝ}
    (hk : k ∈ Icc 0 l) (hl : l ≤ 1) (hp : p ≤ 1)
    (hshape : p+q ≤ 1+Real.sqrt 13/4 ∨
      q^2 ≤ (1-l) + l*(13/16) - l*(1-l)*(9/16))
    (hf : ConcaveOn ℝ (Icc 0 1) f) (hc : ContinuousOn f (Icc 0 1))
    (hn : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ f t)
    (hbox : ∃ t ∈ Icc (0:ℝ) 1, 1 ≤ (p+q)*f t)
    (htri : l < 1 → 1-l ≤ (1-k)*f l) :
    1 ≤ 2*(1+Real.sqrt 13/4)*(∫ t in (0:ℝ)..1, f t) := by
  let R := 1+Real.sqrt 13/4
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)
  have hs₀ := Real.sqrt_nonneg 13
  have halter : (l < 1 ∧ 1-k ≤ R*(1-l)) ∨ p+q ≤ R := by
    rcases hshape with h | hq
    · exact Or.inr h
    by_cases h : l ≤ 1/3
    · left
      have hh : 2 ≤ Real.sqrt 13 := by nlinarith only [hs,hs₀,sq_nonneg (Real.sqrt 13-2)]
      refine ⟨by linarith, ?_⟩
      dsimp [R]
      nlinarith only [hk.1,h,hh,mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hl)]
    · right
      have hsq : q^2 ≤ (Real.sqrt 13/4)^2 := by
        nlinarith only [hs,hq,mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr hl)]
      have hle : q ≤ Real.sqrt 13/4 := by
        by_contra! hh
        nlinarith only [hsq,mul_pos (sub_pos.mpr hh)
          (show 0 < q+Real.sqrt 13/4 by linarith only [hs₀,hh])]
      dsimp [R]; linarith only [hle,hp]
  have hpeak : ∃ t ∈ Icc (0:ℝ) 1, 1 ≤ R*f t := by
    rcases halter with ⟨hlt,hb⟩ | hb
    · have hmem : l ∈ Icc (0:ℝ) 1 := ⟨hk.1.trans hk.2,hl⟩
      refine ⟨l,hmem,?_⟩
      by_contra! he
      nlinarith only [htri hlt,mul_le_mul_of_nonneg_right hb (hn l hmem),
        mul_pos (sub_pos.mpr hlt) (sub_pos.mpr he)]
    · obtain ⟨t,ht,he⟩ := hbox
      exact ⟨t,ht,he.trans (mul_le_mul_of_nonneg_right hb (hn t ht))⟩
  obtain ⟨t,ht,he⟩ := hpeak
  have htent := cut_slice_tent ht hf hc (hn 0 (by constructor <;> norm_num))
    (hn 1 (by constructor <;> norm_num))
  change 1 ≤ 2*R*_
  linarith only [he,mul_le_mul_of_nonneg_left htent hR]

theorem cut_benchmark_exact_ratio :
    (1/144 : ℝ) / (2*(Real.sqrt 2/6+Real.sqrt 26/24)*Real.sqrt 2) =
      (4-Real.sqrt 13)/72 := by
  have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h13 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)
  have h26 : Real.sqrt 26 = Real.sqrt 2 * Real.sqrt 13 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  rw [h26, div_eq_iff (by positivity)]
  linear_combination ((4-Real.sqrt 13)*(4+Real.sqrt 13)/864)*(-h2) + h13/432



end Problem

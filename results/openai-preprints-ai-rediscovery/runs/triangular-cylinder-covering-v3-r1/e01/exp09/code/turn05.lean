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

theorem middle_ext_of_unit_marginals
    (μ ν : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 →
      μ.map (fun x => inner ℝ x u) = ν.map (fun x => inner ℝ x u)) : μ = ν := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply, charFun_apply]
  by_cases ht : t = 0
  · simp [ht]
  have ht0 : ‖t‖ ≠ 0 := by simpa using ht
  let u := ‖t‖⁻¹ • t
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, ht0]
  have htu : ‖t‖ • u = t := by simp [u, smul_smul, ht0]
  let L := fun x : EuclideanSpace ℝ (Fin 2) => inner ℝ x u
  have hL : Continuous L := continuous_id.inner continuous_const
  let F := fun y : ℝ => Complex.exp ((↑(‖t‖ * y) : ℂ) * Complex.I)
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hFt (x : EuclideanSpace ℝ (Fin 2)) :
      F (L x) = Complex.exp ((↑(inner ℝ x t) : ℂ) * Complex.I) := by
    have hh : inner ℝ x t = ‖t‖ * inner ℝ x u := by
      calc
        _ = inner ℝ x (‖t‖ • u) := by rw [htu]
        _ = _ := by rw [real_inner_smul_right]
    simp only [F, L, hh]
  calc
    _ = ∫ x, F (L x) ∂μ := by simp only [hFt]
    _ = ∫ y, F y ∂(μ.map L) :=
      (integral_map hL.measurable.aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ y, F y ∂(ν.map L) := by rw [show μ.map L = ν.map L from h u hu]
    _ = ∫ x, F (L x) ∂ν := integral_map hL.measurable.aemeasurable hF.aestronglyMeasurable
    _ = _ := by simp only [hFt]

theorem middle_square_unit_marginals {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (X Y : α → ℝ)
    (hX : Measurable X) (hY : Measurable Y)
    (hxy : ∀ᵐ p ∂μ, X p ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) ∧
      Y p ∈ Icc (-(1 / 2 : ℝ)) (1 / 2))
    (hdom : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 →
      μ.map (fun p => a * X p + b * Y p) ≤ volume)
    (a b : ℝ) (hu : a ^ 2 + b ^ 2 = 1) :
    μ.map (fun p => a * X p + b * Y p) =
      volume.restrict (Icc (-(1 / 2 : ℝ)) (1 / 2)) := by
  let s := Icc (-(1 / 2 : ℝ)) (1 / 2)
  have hs : MeasurableSet s := measurableSet_Icc
  let L := fun (c d : ℝ) (p : α) => c * X p + d * Y p
  have hL (c d : ℝ) : Measurable (L c d) :=
    (measurable_const.mul hX).add (measurable_const.mul hY)
  have hi (c d : ℝ) : Integrable (fun p => (L c d p) ^ 2) μ := by
    refine Integrable.of_bound ?_ ((|c| + |d|) ^ 2) ?_
    · exact ((continuous_pow 2).measurable.comp (hL c d)).aestronglyMeasurable
    · filter_upwards [hxy] with p hp
      have hx : |X p| ≤ 1 := abs_le.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
      have hy : |Y p| ≤ 1 := abs_le.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
      have hl : |L c d p| ≤ |c| + |d| := calc
        _ ≤ |c| * |X p| + |d| * |Y p| := by
          simpa only [L, abs_mul] using abs_add_le (c * X p) (d * Y p)
        _ ≤ |c| * 1 + |d| * 1 := add_le_add
          (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
        _ = _ := by ring
      rw [Real.norm_eq_abs, abs_pow]
      gcongr <;> assumption
  have hm (c d : ℝ) (hu' : c ^ 2 + d ^ 2 = 1) :
      (1 : ℝ) / 12 ≤ (∫ p, (L c d p) ^ 2 ∂μ) ∧
      ((∫ p, (L c d p) ^ 2 ∂μ) ≤ 1 / 12 → μ.map (L c d) = volume.restrict s) := by
    letI : IsProbabilityMeasure (μ.map (L c d)) :=
      ⟨by rw [Measure.map_apply (hL c d) MeasurableSet.univ]; simp⟩
    have hmi : Integrable (fun r : ℝ => r ^ 2) (μ.map (L c d)) :=
      (integrable_map_measure (continuous_pow 2).aestronglyMeasurable
        (hL c d).aemeasurable).2 (hi c d)
    have he : (∫ r, r ^ 2 ∂(μ.map (L c d))) = ∫ p, (L c d p) ^ 2 ∂μ :=
      integral_map (hL c d).aemeasurable (continuous_pow 2).aestronglyMeasurable
    simpa only [he] using middle_measure_second_moment (μ.map (L c d)) (hdom c d hu') hmi
  have hcoord (W : α → ℝ) (hw : Measurable W) (hws : ∀ᵐ p ∂μ, W p ∈ s)
      (hd : μ.map W ≤ volume) : (∫ p, (W p) ^ 2 ∂μ) ≤ 1 / 12 := by
    let g := s.indicator (fun y : ℝ => y ^ 2)
    have hgi : Integrable g volume := (integrable_indicator_iff hs).2
      (continuous_pow 2 : Continuous (fun y : ℝ => y ^ 2)).continuousOn.integrableOn_Icc
    calc
      _ = ∫ p, g (W p) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hws] with p hp
        simp [g, hp]
      _ = ∫ y, g y ∂(μ.map W) :=
        (integral_map hw.aemeasurable (hgi.mono_measure hd).aestronglyMeasurable).symm
      _ ≤ ∫ y, g y := integral_mono_measure hd (Filter.Eventually.of_forall fun y => by
        by_cases hy : y ∈ s <;> simp [g, hy, sq_nonneg]) hgi
      _ = 1 / 12 := by
        change (∫ y : ℝ, s.indicator (fun r : ℝ => r ^ 2) y) = _
        rw [integral_indicator hs]
        dsimp only [s]
        rw [integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2), integral_pow]
        norm_num
  have hx := hcoord X hX (hxy.mono fun _ hp => hp.1) (by simpa using hdom 1 0 (by norm_num))
  have hy := hcoord Y hY (hxy.mono fun _ hp => hp.2) (by simpa using hdom 0 1 (by norm_num))
  have hiX : Integrable (fun p => (X p) ^ 2) μ := by simpa [L] using hi 1 0
  have hiY : Integrable (fun p => (Y p) ^ 2) μ := by simpa [L] using hi 0 1
  have htrace :
      (∫ p, (L a b p) ^ 2 ∂μ) + (∫ p, (L (-b) a p) ^ 2 ∂μ) =
      (∫ p, (X p) ^ 2 ∂μ) + (∫ p, (Y p) ^ 2 ∂μ) := by
    rw [← integral_add (hi a b) (hi (-b) a), ← integral_add hiX hiY]
    apply integral_congr_ae
    filter_upwards with p
    calc
      _ = (a ^ 2 + b ^ 2) * ((X p) ^ 2 + (Y p) ^ 2) := by dsimp [L]; ring
      _ = _ := by rw [hu, one_mul]
  have hperp := (hm (-b) a (by nlinarith [hu])).1
  exact (hm a b hu).2 (by linarith)



end Problem

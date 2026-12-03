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


theorem middle_marginal_second_moment
    (f : ℝ → ℝ) (hf : Integrable f)
    (hf₂ : Integrable (fun x : ℝ => x ^ 2 * f x))
    (hb : ∀ᵐ x : ℝ, f x ∈ Icc (0 : ℝ) 1) (hm : (∫ x : ℝ, f x) = 1) :
    (1 : ℝ) / 12 ≤ (∫ x : ℝ, x ^ 2 * f x) ∧
    ((∫ x : ℝ, x ^ 2 * f x) = 1 / 12 →
      f =ᵐ[volume] (Icc (-(1 / 2 : ℝ)) (1 / 2)).indicator (fun _ => (1 : ℝ))) := by
  let s := Icc (-(1 / 2 : ℝ)) (1 / 2)
  let g := s.indicator (fun _ => (1 : ℝ))
  have hs : MeasurableSet s := measurableSet_Icc
  have hg : Integrable g := by
    apply (integrable_indicator_iff hs).2
    exact (continuous_const : Continuous (fun _ : ℝ => (1 : ℝ))).continuousOn.integrableOn_Icc
  have hg_id : (fun x : ℝ => x ^ 2 * g x) = s.indicator (fun x => x ^ 2) := by
    funext x
    by_cases h : x ∈ s <;> simp [g, h]
  have hg₂ : Integrable (fun x : ℝ => x ^ 2 * g x) := by
    rw [hg_id, integrable_indicator_iff hs]
    exact (continuous_pow 2 : Continuous (fun x : ℝ => x ^ 2)).continuousOn.integrableOn_Icc
  have hgm : (∫ x : ℝ, g x) = 1 := by
    change (∫ x : ℝ, s.indicator (fun _ => (1 : ℝ)) x) = 1
    rw [integral_indicator hs]
    norm_num [s, Measure.real, Real.volume_Icc]
  have hgm₂ : (∫ x : ℝ, x ^ 2 * g x) = 1 / 12 := by
    rw [hg_id, integral_indicator hs]
    dsimp only [s]
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2), integral_pow]
    norm_num
  let d := fun x : ℝ => (x ^ 2 - 1 / 4) * (f x - g x)
  have hd : d = fun x => (x ^ 2 * f x - x ^ 2 * g x) - (1 / 4) * (f x - g x) := by
    funext x
    dsimp [d]
    ring
  have hdi : Integrable d := by
    rw [hd]
    exact (hf₂.sub hg₂).sub ((hf.sub hg).const_mul _)
  have hid : (∫ x : ℝ, d x) = (∫ x : ℝ, x ^ 2 * f x) - 1 / 12 := by
    calc
      (∫ x : ℝ, d x) =
          ∫ x : ℝ, (x ^ 2 * f x - x ^ 2 * g x) - (1 / 4 : ℝ) * (f x - g x) := by
            rw [hd]
      _ = (∫ x : ℝ, x ^ 2 * f x - x ^ 2 * g x) -
          (∫ x : ℝ, (1 / 4 : ℝ) * (f x - g x)) :=
            integral_sub (hf₂.sub hg₂) ((hf.sub hg).const_mul (1 / 4 : ℝ))
      _ = _ := by
        rw [integral_sub hf₂ hg₂, integral_const_mul, integral_sub hf hg, hm, hgm, hgm₂]
        ring
  have hpos : ∀ᵐ x : ℝ, 0 ≤ d x := by
    filter_upwards [hb] with x hx
    by_cases h : x ∈ s
    · have h' : -(1 / 2 : ℝ) ≤ x ∧ x ≤ 1 / 2 := h
      have hw : x ^ 2 - 1 / 4 ≤ 0 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr h'.1) (sub_nonneg.mpr h'.2)]
      simpa [d, g, h] using mul_nonneg_of_nonpos_of_nonpos hw (sub_nonpos.mpr hx.2)
    · have hw : 0 ≤ x ^ 2 - 1 / 4 := by
        by_cases hl : -(1 / 2 : ℝ) ≤ x
        · have hr : ¬ x ≤ (1 / 2 : ℝ) := fun hr => h ⟨hl, hr⟩
          nlinarith [sq_nonneg (x - 1 / 2)]
        · nlinarith [sq_nonneg (x + 1 / 2)]
      simpa [d, g, h] using mul_nonneg hw hx.1
  constructor
  · have hh := integral_nonneg_of_ae hpos
    linarith
  · intro heq
    have hz : (∫ x : ℝ, d x) = 0 := by linarith
    have hae := (integral_eq_zero_iff_of_nonneg_ae hpos hdi).mp hz
    have hn (a : ℝ) : ∀ᵐ x : ℝ, x ≠ a := by simp [ae_iff]
    filter_upwards [hae, hn (-(1 / 2 : ℝ)), hn (1 / 2)] with x hx hl hr
    change (x ^ 2 - 1 / 4) * (f x - g x) = 0 at hx
    rcases mul_eq_zero.mp hx with hx | hx
    · have hh : (x + 1 / 2) * (x - 1 / 2) = 0 := by nlinarith
      rcases mul_eq_zero.mp hh with hh | hh
      · exact (hl (by linarith)).elim
      · exact (hr (by linarith)).elim
    · exact sub_eq_zero.mp hx

theorem middle_marginals_of_orthogonal_trace
    (f g : ℝ → ℝ) (hf : Integrable f) (hg : Integrable g)
    (hf₂ : Integrable (fun x : ℝ => x ^ 2 * f x))
    (hg₂ : Integrable (fun x : ℝ => x ^ 2 * g x))
    (hfb : ∀ᵐ x : ℝ, f x ∈ Icc (0 : ℝ) 1)
    (hgb : ∀ᵐ x : ℝ, g x ∈ Icc (0 : ℝ) 1)
    (hfm : (∫ x : ℝ, f x) = 1) (hgm : (∫ x : ℝ, g x) = 1)
    (htrace : (∫ x : ℝ, x ^ 2 * f x) + (∫ x : ℝ, x ^ 2 * g x) ≤ 1 / 6) :
    f =ᵐ[volume] (Icc (-(1 / 2 : ℝ)) (1 / 2)).indicator (fun _ => (1 : ℝ)) ∧
    g =ᵐ[volume] (Icc (-(1 / 2 : ℝ)) (1 / 2)).indicator (fun _ => (1 : ℝ)) := by
  obtain ⟨hlf, hef⟩ := middle_marginal_second_moment f hf hf₂ hfb hfm
  obtain ⟨hlg, heg⟩ := middle_marginal_second_moment g hg hg₂ hgb hgm
  exact ⟨hef (by linarith), heg (by linarith)⟩



end Problem

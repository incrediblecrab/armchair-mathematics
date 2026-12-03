import Mathlib

namespace Problem

def P : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H], ¬ FiniteDimensional ℂ H → ∀ T : H →L[ℂ] H,
  ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧ ∀ x ∈ M, T x ∈ M


section GramCost

variable {K H : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem gram_resolvent_cost (B : K →L[ℂ] H) (ε : ℝ) (hε : 0 ≤ ε) (e z : H)
    (hz : e = B (ContinuousLinearMap.adjoint B z) + (ε : ℂ) • z) (h : K) :
    ‖e - B (ContinuousLinearMap.adjoint B z + h)‖ ^ 2 +
        ε * ‖ContinuousLinearMap.adjoint B z + h‖ ^ 2 =
      ε * (inner ℂ z e).re + ‖B h‖ ^ 2 + ε * ‖h‖ ^ 2 := by
  let b := ContinuousLinearMap.adjoint B z
  change ‖e - B (b + h)‖ ^ 2 + ε * ‖b + h‖ ^ 2 =
    ε * (inner ℂ z e).re + ‖B h‖ ^ 2 + ε * ‖h‖ ^ 2
  have hz' : e = B b + (ε : ℂ) • z := hz
  have hzb (k : K) : inner ℂ z (B k) = inner ℂ b k :=
    (ContinuousLinearMap.adjoint_inner_left B k z).symm
  have hres : e - B (b + h) = (ε : ℂ) • z - B h := by
    rw [hz', map_add]
    abel
  rw [hres, norm_sub_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ), hz',
    inner_add_right, inner_smul_right, inner_smul_left, hzb h, hzb b,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, norm_smul]
  simp [pow_two, Complex.mul_re, Real.norm_eq_abs, abs_of_nonneg hε] <;> ring

theorem gram_resolvent_sandwich (B : K →L[ℂ] H) (ε : ℝ) (hε : 0 ≤ ε) (e z : H)
    (hz : e = B (ContinuousLinearMap.adjoint B z) + (ε : ℂ) • z) (a : K) :
    ‖e - B (ContinuousLinearMap.adjoint B z)‖ ^ 2 ≤ ε * (inner ℂ z e).re ∧
      ε * (inner ℂ z e).re ≤ ‖e - B a‖ ^ 2 + ε * ‖a‖ ^ 2 := by
  let b := ContinuousLinearMap.adjoint B z
  have h0 := gram_resolvent_cost B ε hε e z hz (0 : K)
  have ha := gram_resolvent_cost B ε hε e z hz (a - b)
  change ‖e - B (b + (a - b))‖ ^ 2 + ε * ‖b + (a - b)‖ ^ 2 =
    ε * (inner ℂ z e).re + ‖B (a - b)‖ ^ 2 + ε * ‖a - b‖ ^ 2 at ha
  rw [show b + (a - b) = a by abel] at ha
  simp at h0
  constructor
  · linarith [mul_nonneg hε (sq_nonneg ‖ContinuousLinearMap.adjoint B z‖)]
  · linarith [sq_nonneg ‖B (a - b)‖, mul_nonneg hε (sq_nonneg ‖a - b‖)]

theorem gram_resolvent_exists [FiniteDimensional ℂ K] (B : K →L[ℂ] H)
    (ε : ℝ) (hε : 0 < ε) (e : H) :
    ∃ z : H, e = B (ContinuousLinearMap.adjoint B z) + (ε : ℂ) • z := by
  let S := (ContinuousLinearMap.adjoint B).comp B + (ε : ℂ) • ContinuousLinearMap.id ℂ K
  have ker0 (a : K) (ha : S a = 0) : a = 0 := by
    change ContinuousLinearMap.adjoint B (B a) + (ε : ℂ) • a = 0 at ha
    have hi : ‖B a‖ ^ 2 + ε * ‖a‖ ^ 2 = 0 := by
      simpa [inner_add_right, ContinuousLinearMap.adjoint_inner_right, inner_smul_right,
        inner_self_eq_norm_sq_to_K, pow_two, Complex.mul_re] using
        congrArg (fun y : K => (inner ℂ a y).re) ha
    by_contra hn
    linarith [sq_nonneg ‖B a‖, mul_pos hε (sq_pos_of_pos (norm_pos_iff.mpr hn))]
  have hinj : Function.Injective S := by
    intro a b hab
    apply sub_eq_zero.mp
    apply ker0
    rw [map_sub, hab, sub_self]
  have iffS : Function.Injective S.toLinearMap ↔ Function.Surjective S.toLinearMap := by
    exact?
  obtain ⟨a, ha⟩ := iffS.mp hinj (ContinuousLinearMap.adjoint B e)
  change ContinuousLinearMap.adjoint B (B a) + (ε : ℂ) • a =
    ContinuousLinearMap.adjoint B e at ha
  have he0 : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have hscalar : (ε : ℂ) • a =
      ContinuousLinearMap.adjoint B e - ContinuousLinearMap.adjoint B (B a) := by
    rw [← ha]
    abel
  let z := (ε : ℂ)⁻¹ • (e - B a)
  have hb : ContinuousLinearMap.adjoint B z = a := by
    change ContinuousLinearMap.adjoint B ((ε : ℂ)⁻¹ • (e - B a)) = a
    rw [map_smul, map_sub, ← hscalar, smul_smul, inv_mul_cancel₀ he0, one_smul]
  refine ⟨z, ?_⟩
  rw [hb]
  change e = B a + (ε : ℂ) • ((ε : ℂ)⁻¹ • (e - B a))
  rw [smul_smul, mul_inv_cancel₀ he0, one_smul]
  abel

end GramCost



end Problem

import Mathlib

namespace Problem

def P : Prop := RiemannHypothesis


-- from e01/library/l00
theorem reflect_nontrivial_zero {s : ℂ} (hz : riemannZeta s = 0)
    (hnt : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) (h1 : s ≠ 1) :
    riemannZeta (1 - s) = 0 := by
  have hs : s ≠ 0 := by
    rintro rfl
    norm_num [riemannZeta_zero] at hz
  have hg : s.Gammaℝ ≠ 0 := by
    intro hg0
    obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp hg0
    cases n with
    | zero => exact hs (by simpa using hn)
    | succ k => exact hnt ⟨k, by simpa [Nat.cast_succ, neg_mul] using hn⟩
  rw [riemannZeta_def_of_ne_zero hs] at hz
  have hc : completedRiemannZeta s = 0 :=
    (div_eq_zero_iff.mp hz).resolve_right hg
  rw [riemannZeta_def_of_ne_zero (sub_ne_zero.mpr (Ne.symm h1)),
    completedRiemannZeta_one_sub, hc, zero_div]

-- from e01/library/l01
theorem P_iff_right_half_strip :
    P ↔ ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → riemannZeta s ≠ 0 := by
  constructor
  · intro h s hhalf htop hz
    have hnt : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, rfl⟩
      norm_num [Complex.mul_re, Complex.add_re] at hhalf <;>
        linarith [show (0 : ℝ) ≤ n by positivity]
    have h1 : s ≠ 1 := by
      rintro rfl
      simpa using htop
    exact (ne_of_gt hhalf) (h s hz hnt h1)
  · intro h s hz hnt h1
    have upper : ∀ z : ℂ, riemannZeta z = 0 → z.re ≤ 1 / 2 := by
      intro z hzero
      apply le_of_not_gt
      intro hright
      have htop : z.re < 1 :=
        lt_of_not_ge (fun hge => riemannZeta_ne_zero_of_one_le_re hge hzero)
      exact h z hright htop hzero
    have href := upper (1 - s) (reflect_nontrivial_zero hz hnt h1)
    rw [Complex.sub_re, Complex.one_re] at href
    linarith [upper s hz]

open Set
open scoped unitInterval

theorem contour_image_contracts {X : Type*} [TopologicalSpace X]
    {K : Set ℂ} (hK : Convex ℝ K) {a : ℂ} (ha : a ∈ K)
    {f : ℂ → ℂ} (hc : ContinuousOn f K) (hn : ∀ z ∈ K, f z ≠ 0)
    (γ : C(X, ℂ)) (hγ : ∀ x, γ x ∈ K)
    (p : C(X, {z : ℂ // z ≠ 0})) (hp : ∀ x, (p x : ℂ) = f (γ x)) :
    p.Homotopic (ContinuousMap.const X ⟨f a, hn a ha⟩) := by
  let g (tx : I × X) : ℂ :=
    (1 - (tx.1 : ℝ)) • γ tx.2 + (tx.1 : ℝ) • a
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hgK (tx : I × X) : g tx ∈ K :=
    hK (hγ tx.2) ha (sub_nonneg.mpr tx.1.property.2) tx.1.property.1
      (sub_add_cancel 1 (tx.1 : ℝ))
  have hc' : Continuous (f ∘ g) := hc.comp_continuous hg hgK
  refine ⟨{ toFun := fun tx => ⟨f (g tx), hn _ (hgK tx)⟩
            continuous_toFun := hc'.subtype_mk _
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · intro x
    apply Subtype.ext
    simpa [g] using (hp x).symm
  · intro x
    apply Subtype.ext
    simp [g]

theorem zero_in_contour_region {X : Type*} [TopologicalSpace X]
    {K : Set ℂ} (hK : Convex ℝ K) {a : ℂ} (ha : a ∈ K)
    (hstrip : ∀ z ∈ K, 1 / 2 < z.re ∧ z.re < 1)
    (γ : C(X, ℂ)) (hγ : ∀ x, γ x ∈ K)
    (q : C(X, {z : ℂ // z ≠ 0}))
    (hq : ∀ x, (q x : ℂ) = riemannZeta (γ x))
    (hess : ∀ v, ¬ q.Homotopic (ContinuousMap.const X v)) :
    ∃ z ∈ K, riemannZeta z = 0 := by
  by_contra! hn
  have hc : ContinuousOn riemannZeta K := by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    apply DifferentiableAt.continuousAt (𝕜 := ℂ)
    apply differentiableAt_riemannZeta
    rintro rfl
    simpa using (hstrip 1 hz).2
  exact hess _ (contour_image_contracts hK ha hc hn γ hγ q hq)



end Problem

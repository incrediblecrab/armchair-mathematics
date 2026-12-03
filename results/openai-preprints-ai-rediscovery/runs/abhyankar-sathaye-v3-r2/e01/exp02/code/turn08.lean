import Mathlib

namespace Problem

def IsCoordinate (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ (φ : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) (i : Fin n), φ (MvPolynomial.X i) = F

def QuotientIsPolynomialRing (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  Nonempty ((MvPolynomial (Fin n) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin (n - 1)) ℂ)

def P : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ F : MvPolynomial (Fin n) ℂ, QuotientIsPolynomialRing n F → IsCoordinate n F


open MvPolynomial in
theorem coordinate_of_affine_graph {n : ℕ} {σ : Type*}
    (i : Fin n) (j : σ → Fin n) (hj : ∀ l, j l ≠ i)
    (p : MvPolynomial σ ℂ) (c : ℂ) (hc : c ≠ 0) :
    IsCoordinate n (C c * X i + rename j p) := by
  classical
  let A := MvPolynomial (Fin n) ℂ
  let H : A := rename j p
  let f : A →ₐ[ℂ] A := aeval (fun l => if l = i then C c * X i + H else X l)
  let g : A →ₐ[ℂ] A := aeval (fun l => if l = i then C c⁻¹ * (X i - H) else X l)
  have hf (l : Fin n) : f (X l) = if l = i then C c * X i + H else X l :=
    MvPolynomial.aeval_X _ _
  have hg (l : Fin n) : g (X l) = if l = i then C c⁻¹ * (X i - H) else X l :=
    MvPolynomial.aeval_X _ _
  have fixH (e : A →ₐ[ℂ] A) (he : ∀ l, l ≠ i → e (X l) = X l) : e H = H := by
    have hh : e.comp (rename j) = (rename j : MvPolynomial σ ℂ →ₐ[ℂ] A) := by
      apply MvPolynomial.algHom_ext
      intro l
      change e ((rename j) (X l)) = (rename j) (X l)
      rw [MvPolynomial.rename_X]
      exact he _ (hj l)
    exact DFunLike.congr_fun hh p
  have hfH := fixH f (fun l hl => by simp [hf, hl])
  have hgH := fixH g (fun l hl => by simp [hg, hl])
  have hfC (r : ℂ) : f (C r) = C r := f.commutes r
  have hgC (r : ℂ) : g (C r) = C r := g.commutes r
  have hc₁ : C c⁻¹ * C c = (1 : A) := by rw [← map_mul, inv_mul_cancel₀ hc, map_one]
  have hc₂ : C c * C c⁻¹ = (1 : A) := by rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  have hfg : f.comp g = AlgHom.id ℂ A := by
    apply MvPolynomial.algHom_ext
    intro l
    change f (g (X l)) = X l
    by_cases hl : l = i
    · subst l
      simp [hf, hg, hfC, hfH, ← mul_assoc, hc₁]
    · simp [hf, hg, hl]
  have hgf : g.comp f = AlgHom.id ℂ A := by
    apply MvPolynomial.algHom_ext
    intro l
    change g (f (X l)) = X l
    by_cases hl : l = i
    · subst l
      simp [hf, hg, hgC, hgH, ← mul_assoc, hc₂]
    · simp [hf, hg, hl]
  refine ⟨AlgEquiv.ofAlgHom f g hfg hgf, i, ?_⟩
  change f (X i) = _
  simpa [H] using hf i

open MvPolynomial in
theorem coordinate_of_graph_generator {n : ℕ} {σ : Type*}
    (i : Fin n) (j : σ → Fin n) (hj : ∀ l, j l ≠ i)
    (p : MvPolynomial σ ℂ) (F : MvPolynomial (Fin n) ℂ)
    (h₁ : X i - rename j p ∣ F) (h₂ : F ∣ X i - rename j p) :
    IsCoordinate n F := by
  classical
  obtain ⟨w, hw⟩ := associated_of_dvd_dvd h₁ h₂
  obtain ⟨c, hc, hwC⟩ : ∃ c : ℂ, c ≠ 0 ∧ (↑w : MvPolynomial (Fin n) ℂ) = C c := by
    refine ⟨_, (MvPolynomial.isUnit_iff.mp w.isUnit).1.ne_zero, ?_⟩
    apply MvPolynomial.ext
    intro m
    by_cases hm : m = 0
    · subst m
      simp
    · have hnil := (MvPolynomial.isUnit_iff.mp w.isUnit).2 m hm
      simpa [coeff_C, hm, Ne.symm hm] using (isNilpotent_iff_eq_zero.mp hnil)
  have hF : F = C c * X i + rename j (-C c * p) := by
    rw [← hw, hwC]
    simp only [map_mul, map_neg, MvPolynomial.rename_C]
    ring
  rw [hF]
  exact coordinate_of_affine_graph i j hj _ c hc

open MvPolynomial in
theorem presentation_kernel_iff_dvd {m n : ℕ}
    (F : MvPolynomial (Fin n) ℂ) (p : Fin n → MvPolynomial (Fin m) ℂ)
    (q : Fin m → MvPolynomial (Fin n) ℂ)
    (hF : aeval p F = 0) (h : ∀ i, F ∣ X i - aeval q (p i))
    (G : MvPolynomial (Fin n) ℂ) :
    aeval p G = 0 ↔ F ∣ G := by
  let I : Ideal (MvPolynomial (Fin n) ℂ) := Ideal.span {F}
  let π := Ideal.Quotient.mkₐ ℂ I
  have hπ : π.comp ((aeval q).comp (aeval p)) = π := by
    apply MvPolynomial.algHom_ext
    intro i
    change π (aeval q (aeval p (X i))) = π (X i)
    rw [MvPolynomial.aeval_X]
    exact (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (h i))).symm
  constructor
  · intro hG
    have hh := DFunLike.congr_fun hπ G
    change π (aeval q (aeval p G)) = π G at hh
    rw [hG, map_zero, map_zero] at hh
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hh.symm)
  · rintro ⟨K, rfl⟩
    rw [map_mul, hF, zero_mul]

open MvPolynomial in
theorem coordinate_of_presentation_chart {m : ℕ}
    (F : MvPolynomial (Fin (m+1)) ℂ) (p : Fin (m+1) → MvPolynomial (Fin m) ℂ)
    (q : Fin m → MvPolynomial (Fin (m+1)) ℂ)
    (hF : aeval p F = 0) (h : ∀ i, F ∣ X i - aeval q (p i))
    (e : MvPolynomial (Fin m) ℂ ≃ₐ[ℂ] MvPolynomial (Fin m) ℂ)
    (hchart : ∀ i : Fin m, p i.succ = e (X i)) : IsCoordinate (m+1) F := by
  let r : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin (m+1)) ℂ :=
    (rename Fin.succ).comp e.symm.toAlgHom
  let G : MvPolynomial (Fin (m+1)) ℂ := X 0 - r (p 0)
  have he : (aeval p).comp (rename Fin.succ) = e.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    change aeval p ((rename Fin.succ) (X i)) = e (X i)
    rw [rename_X, aeval_X, hchart]
  have hr (t : MvPolynomial (Fin m) ℂ) : aeval p (r t) = t :=
    (DFunLike.congr_fun he (e.symm t)).trans (e.apply_symm_apply t)
  have hG : aeval p G = 0 := by
    change aeval p (X 0 - r (p 0)) = 0
    rw [map_sub, aeval_X, hr, sub_self]
  have hdiv (i : Fin (m+1)) : G ∣ X i - aeval (r ∘ X) (p i) := by
    rw [← MvPolynomial.aeval_unique r]
    refine Fin.cases ?_ (fun j => ?_) i
    · exact dvd_refl _
    · change G ∣ X j.succ - rename Fin.succ (e.symm (p j.succ))
      rw [hchart, e.symm_apply_apply, rename_X, sub_self]
      exact dvd_zero _
  apply coordinate_of_graph_generator 0 Fin.succ Fin.succ_ne_zero (e.symm (p 0)) F
  · exact (presentation_kernel_iff_dvd G p (r ∘ X) hG hdiv F).mp hF
  · exact (presentation_kernel_iff_dvd F p q hF h G).mp hG



end Problem

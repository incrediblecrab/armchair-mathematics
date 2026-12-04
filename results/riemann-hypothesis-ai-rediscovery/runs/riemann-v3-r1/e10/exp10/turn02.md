```lean
open Polynomial
open scoped ComplexConjugate BigOperators

noncomputable def foldedLocalQuad (z : ℂ) : ℝ[X] :=
  X ^ 2 - C (2 * z.re) * X + C (Complex.normSq z)

theorem foldedLocalQuad_eval (z w : ℂ) :
    aeval w (foldedLocalQuad z) = (w - z) * (w - conj z) := by
  simp only [foldedLocalQuad, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C]
  change w^2 - (↑(2 * z.re) : ℂ) * w + (↑(Complex.normSq z) : ℂ) = _
  have h : (↑(2 * z.re) : ℂ) = z + conj z := by
    apply Complex.ext <;> simp <;> ring
  rw [h, ← Complex.mul_conj]
  ring

theorem folded_local_annihilator (T : Finset ℂ) (u : ℂ)
    (huT : ∀ z ∈ T, u ≠ z ∧ u ≠ conj z) :
    ∃ B : ℝ[X], (∀ z ∈ T, aeval z B = 0) ∧ aeval u B ≠ 0 := by
  classical
  let B : ℝ[X] := ∏ z ∈ T, foldedLocalQuad z
  have he (w : ℂ) : aeval w B = ∏ z ∈ T, (w - z) * (w - conj z) := by
    simp [B, foldedLocalQuad_eval]
  refine ⟨B, ?_, ?_⟩
  · intro z hz
    rw [he]
    exact Finset.prod_eq_zero hz (by simp)
  · rw [he]
    apply Finset.prod_ne_zero_iff.mpr
    intro z hz
    exact mul_ne_zero (sub_ne_zero.mpr (huT z hz).1) (sub_ne_zero.mpr (huT z hz).2)

theorem folded_local_prescribed_filter (T : Finset ℂ) (u b : ℂ)
    (hu : u.im ≠ 0) (huT : ∀ z ∈ T, u ≠ z ∧ u ≠ conj z) :
    ∃ p : ℝ[X], (∀ z ∈ T, aeval z p = 0) ∧ aeval u p = b := by
  obtain ⟨B, hB, hBu⟩ := folded_local_annihilator T u huT
  let c := b / aeval u B
  let β := c.im / u.im
  let α := c.re - β * u.re
  let L : ℝ[X] := C α + C β * X
  have hL : aeval u L = c := by
    simp only [L, map_add, map_mul, aeval_C, aeval_X]
    change (↑α : ℂ) + (↑β : ℂ) * u = c
    apply Complex.ext
    · simp [α, Complex.add_re, Complex.mul_re]
    · simp [β, Complex.add_im, Complex.mul_im, hu]
  refine ⟨L * B, fun z hz => by rw [map_mul, hB z hz, mul_zero], ?_⟩
  rw [map_mul, hL]
  exact div_mul_cancel₀ _ hBu

theorem folded_local_cauchy_remainder {g : ℂ → ℂ} {R M : ℝ} (hR : 0 < R)
    (hg : DiffContOnCl ℂ g (Metric.ball 0 R))
    (hM : ∀ w ∈ Metric.sphere 0 R, ‖g w‖ ≤ M) (k : ℕ) :
    ‖iteratedDeriv k g 0 / (k.factorial : ℂ)‖ ≤ M / R^k := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR hg hM
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity : 0 < (k.factorial : ℝ))]
  exact h.trans_eq (by ring)
```

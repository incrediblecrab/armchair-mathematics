```lean
open Polynomial
open scoped ComplexConjugate BigOperators

noncomputable def foldedLocalQuad (z : ℂ) : ℝ[X] :=
  X ^ 2 - C (2 * z.re) * X + C (Complex.normSq z)

theorem foldedLocalQuad_eval (z w : ℂ) :
    aeval w (foldedLocalQuad z) = (w - z) * (w - conj z) := by
  simp only [foldedLocalQuad, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C]
  change w^2 - (↑(2 : ℝ) : ℂ) * (↑z.re : ℂ) * w + (↑(Complex.normSq z) : ℂ) = _
  have h : (↑(2 : ℝ) : ℂ) * (↑z.re : ℂ) = z + conj z := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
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

noncomputable def foldedLocalLin (p : ℝ[X]) (a : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑ i ∈ p.support, (p.coeff i : ℂ) * a (k+i)

theorem folded_local_expansion (p : ℝ[X]) (T : Finset ℂ) (d : ℂ → ℂ)
    (m e : ℕ → ℂ) (hm : ∀ k, m k = (∑ z ∈ T, d z * z^(k+1)) + e k) (k : ℕ) :
    foldedLocalLin p m k =
      (∑ z ∈ T, (d z * z^(k+1)) * aeval z p) + foldedLocalLin p e k := by
  classical
  unfold foldedLocalLin
  simp_rw [hm, mul_add, Finset.mul_sum]
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  have he : aeval z p = ∑ i ∈ p.support, (p.coeff i : ℂ) * z^i := by
    rw [aeval_def, eval₂_eq_sum]
    rfl
  rw [he, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show k+i+1 = (k+1)+i by omega, pow_add z (k+1) i]
  ring

theorem folded_local_filtered_bound (p : ℝ[X]) (e : ℕ → ℂ) {M q : ℝ}
    (hM : 0 ≤ M) (hq : 0 ≤ q) (he : ∀ k, ‖e k‖ ≤ M*q^k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖foldedLocalLin p e k‖ ≤ C*q^k := by
  let C := ∑ i ∈ p.support, ‖(p.coeff i : ℂ)‖ * (M*q^i)
  refine ⟨C, Finset.sum_nonneg (fun i _ => by positivity), fun k => ?_⟩
  unfold foldedLocalLin
  apply (norm_sum_le _ _).trans
  dsimp only [C]
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul]
  calc
    _ ≤ ‖(p.coeff i : ℂ)‖ * (M*q^(k+i)) :=
      mul_le_mul_of_nonneg_left (he _) (norm_nonneg _)
    _ = _ := by rw [pow_add]; ring
```

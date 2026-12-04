```lean
namespace ProductBlockSchur

private theorem row_energy (s t : Finset ℕ) (K : ℕ → ℕ → ℝ) (a : ℕ → ℝ)
    (hr : ∀ q ∈ s, ∑ r ∈ t, K q r ≤ 4) :
    (∑ q ∈ s, ∑ r ∈ t, K q r * (a q)^2) ≤ 4 * ∑ q ∈ s, (a q)^2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q hq
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hr q hq) (sq_nonneg _)

theorem bilinear (s t : Finset ℕ) (K : ℕ → ℕ → ℝ) (a b : ℕ → ℝ)
    (hK : ∀ q r, 0 ≤ K q r)
    (hr : ∀ q ∈ s, ∑ r ∈ t, K q r ≤ 4)
    (hc : ∀ r ∈ t, ∑ q ∈ s, K q r ≤ 4) :
    (∑ q ∈ s, ∑ r ∈ t, K q r * (a q * b r)) ≤
      4 * Real.sqrt (∑ q ∈ s, (a q)^2) * Real.sqrt (∑ r ∈ t, (b r)^2) := by
  let P := s ×ˢ t
  let f := fun p : ℕ × ℕ => Real.sqrt (K p.1 p.2) * a p.1
  let g := fun p : ℕ × ℕ => Real.sqrt (K p.1 p.2) * b p.2
  have hf (p : ℕ × ℕ) : (f p)^2 = K p.1 p.2 * (a p.1)^2 := by
    simp only [f, mul_pow, Real.sq_sqrt (hK _ _)]
  have hg (p : ℕ × ℕ) : (g p)^2 = K p.1 p.2 * (b p.2)^2 := by
    simp only [g, mul_pow, Real.sq_sqrt (hK _ _)]
  have hfg (p : ℕ × ℕ) : f p * g p = K p.1 p.2 * (a p.1 * b p.2) := by
    calc
      _ = (Real.sqrt (K p.1 p.2))^2 * (a p.1 * b p.2) := by dsimp [f,g]; ring
      _ = _ := by rw [Real.sq_sqrt (hK _ _)]
  have hA : (∑ p ∈ P, (f p)^2) ≤ 4 * ∑ q ∈ s, (a q)^2 := by
    simp only [hf, P, Finset.sum_product]
    exact row_energy s t K a hr
  have hB : (∑ p ∈ P, (g p)^2) ≤ 4 * ∑ r ∈ t, (b r)^2 := by
    simp only [hg, P, Finset.sum_product]
    rw [Finset.sum_comm]
    exact row_energy t s (fun r q => K q r) b hc
  have hcs : (∑ p ∈ P, f p * g p)^2 ≤
      (∑ p ∈ P, (f p)^2) * ∑ p ∈ P, (g p)^2 := by
    first | exact Finset.sum_mul_sq_le_sq_mul_sq P f g | exact?
  have hsq := hcs.trans (mul_le_mul hA hB
    (Finset.sum_nonneg (fun p _ => sq_nonneg (g p))) (by positivity))
  let U := ∑ q ∈ s, (a q)^2
  let V := ∑ r ∈ t, (b r)^2
  have hU : 0 ≤ U := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hV : 0 ≤ V := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hid : (4*U)*(4*V) = (4*Real.sqrt U*Real.sqrt V)^2 := by
    simp only [mul_pow, Real.sq_sqrt hU, Real.sq_sqrt hV]
    ring
  change _ ≤ (4*U)*(4*V) at hsq
  rw [hid] at hsq
  have hle : (∑ p ∈ P, f p * g p) ≤ 4*Real.sqrt U*Real.sqrt V := by
    calc
      _ ≤ |∑ p ∈ P, f p * g p| := le_abs_self _
      _ = Real.sqrt ((∑ p ∈ P, f p * g p)^2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ _ := Real.sqrt_le_sqrt hsq
      _ = _ := Real.sqrt_sq (by positivity)
  simpa only [hfg, P, Finset.sum_product, U, V] using hle

theorem finite_block (s t : Finset ℕ) (K : ℕ → ℕ → ℝ)
    (a b : ℕ → ℝ) (E : ℕ → ℕ → ℂ) {D L T : ℝ}
    (hD : 0 ≤ D) (hT : 0 < T)
    (hK : ∀ q r, 0 ≤ K q r)
    (hr : ∀ q ∈ s, ∑ r ∈ t, K q r ≤ 4)
    (hc : ∀ r ∈ t, ∑ q ∈ s, K q r ≤ 4)
    (hE : ∀ q ∈ s, ∀ r ∈ t, ‖E q r‖ ≤ (4*D*L^2/T) * (K q r * (a q * b r))) :
    ‖∑ q ∈ s, ∑ r ∈ t, E q r‖ ≤
      (16*D*L^2/T) * Real.sqrt (∑ q ∈ s, (a q)^2) * Real.sqrt (∑ r ∈ t, (b r)^2) := by
  let C := 4*D*L^2/T
  have hC : 0 ≤ C := by dsimp [C]; positivity
  calc
    _ ≤ ∑ q ∈ s, ‖∑ r ∈ t, E q r‖ := norm_sum_le _ _
    _ ≤ ∑ q ∈ s, ∑ r ∈ t, C * (K q r * (a q * b r)) := by
      apply Finset.sum_le_sum
      intro q hq
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (hE q hq))
    _ = C * ∑ q ∈ s, ∑ r ∈ t, K q r * (a q * b r) := by simp only [Finset.mul_sum]
    _ ≤ C * (4 * Real.sqrt (∑ q ∈ s, (a q)^2) * Real.sqrt (∑ r ∈ t, (b r)^2)) :=
      mul_le_mul_of_nonneg_left (bilinear s t K a b hK hr hc) hC
    _ = _ := by dsimp [C]; ring

end ProductBlockSchur
```

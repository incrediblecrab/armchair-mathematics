```lean
namespace FibreSum

noncomputable section
open scoped BigOperators

theorem cwSchur_square {R : Type} [Fintype R] (s b : ℝ) (v z : R → ℝ) :
    s * (b + ∑ r, (2 * z r * v r + s * (z r)^2)) =
      s*b - ∑ r, (v r)^2 + ∑ r, (s * z r + v r)^2 := by
  rw [mul_add, Finset.mul_sum]
  have h : (∑ r, s * (2 * z r * v r + s * (z r)^2)) =
      (∑ r, (s * z r + v r)^2) - ∑ r, (v r)^2 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r _
    ring
  rw [h]
  ring

theorem cwSchur_scalar {R : Type} [Fintype R] (s b : ℝ)
    (hs : 0 ≤ s) (v : R → ℝ) :
    (∀ z : R → ℝ, 0 ≤ b + ∑ r, (2 * z r * v r + s * (z r)^2)) ↔
      0 ≤ b ∧ (∑ r, (v r)^2) ≤ s*b := by
  classical
  constructor
  · intro hp
    refine ⟨by simpa using hp (fun _ => 0), ?_⟩
    by_cases h0 : s = 0
    · subst s
      let E := ∑ r, (v r)^2
      by_contra! hbad
      have hE : 0 < E := by simpa [E] using hbad
      let c := -(b+1)/(2*E)
      have hc : (2*c)*E = -(b+1) := by
        dsimp [c]
        field_simp [hE.ne'] <;> ring
      have hh := hp (fun r => c * v r)
      have he (r : R) : 2 * (c * v r) * v r = (2*c) * (v r)^2 := by ring
      simp only [zero_mul, add_zero, he, ← Finset.mul_sum] at hh
      change 0 ≤ b + (2*c)*E at hh
      rw [hc] at hh
      linarith
    · let z := fun r => -(v r) / s
      have he (r : R) : s * z r + v r = 0 := by
        dsimp [z]
        field_simp [h0] <;> ring
      have hh := mul_nonneg hs (hp z)
      rw [cwSchur_square] at hh
      simpa only [he, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, add_zero,
        sub_nonneg] using hh
  · rintro ⟨hb, hE⟩ z
    by_cases h0 : s = 0
    · subst s
      have hz (r : R) : v r = 0 := by
        have hh := Finset.single_le_sum (s := Finset.univ) (f := fun i => (v i)^2)
          (fun i _ => sq_nonneg (v i)) (Finset.mem_univ r)
        nlinarith only [hh, hE, sq_nonneg (v r)]
      simpa [hz] using hb
    · apply nonneg_of_mul_nonneg_right (a := s) _ (lt_of_le_of_ne hs (Ne.symm h0))
      rw [cwSchur_square]
      exact add_nonneg (sub_nonneg.mpr hE) (Finset.sum_nonneg fun r _ => sq_nonneg _)

theorem cwSchur_of_scaled_test {W R D : Type} [Fintype R]
    (v : W → R → ℝ) (B : W → ℝ) (q y : D → ℝ) (s : ℝ) (hs : 0 ≤ s)
    (transfer : ∀ a b : ℝ, 0 ≤ a →
      (∀ w, a * (∑ r, (v w r)^2) ≤ b * B w) ↔ (∀ d, a * q d ≤ b * y d)) :
    (∀ w : W, ∀ z : R → ℝ,
      0 ≤ B w + ∑ r, (2 * z r * v w r + s * (z r)^2)) ↔
      (∀ d, 0 ≤ y d) ∧ (∀ d, q d ≤ s * y d) := by
  have hY := transfer 0 1 le_rfl
  have hQ := transfer 1 s zero_le_one
  simp only [zero_mul, one_mul] at hY hQ
  rw [← hY, ← hQ]
  constructor
  · intro h
    exact ⟨fun w => ((cwSchur_scalar s (B w) hs (v w)).1 (h w)).1,
      fun w => ((cwSchur_scalar s (B w) hs (v w)).1 (h w)).2⟩
  · rintro ⟨hy, hq⟩ w
    exact (cwSchur_scalar s (B w) hs (v w)).2 ⟨hy w, hq w⟩

end
end FibreSum
```

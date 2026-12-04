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
        field_simp [hE.ne']
      have hh := hp (fun r => c * v r)
      have he (r : R) : 2 * (c * v r) * v r = (2*c) * (v r)^2 := by ring
      simp only [zero_mul, add_zero, he, ← Finset.mul_sum] at hh
      change 0 ≤ b + (2*c)*E at hh
      rw [hc] at hh
      linarith
    · let z := fun r => -(v r) / s
      have he (r : R) : s * z r + v r = 0 := by
        dsimp [z]
        field_simp [h0]
        ring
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
    (transfer : ∀ (a b : ℝ) (_ : 0 ≤ a),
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

def cwSchurMatrix {R J : Type} [DecidableEq R] (s : ℝ) (V : Matrix R J ℝ)
    (B : Matrix J J ℝ) : Matrix (R ⊕ J) (R ⊕ J) ℝ
  | .inl r, .inl k => if r = k then s else 0
  | .inl r, .inr j => V r j
  | .inr i, .inl k => V k i
  | .inr i, .inr j => B i j

theorem cwSchur_form {R J : Type} [Fintype R] [Fintype J] [DecidableEq R]
    (s : ℝ) (V : Matrix R J ℝ) (B : Matrix J J ℝ) (z : R → ℝ) (w : J → ℝ) :
    glueQ (cwSchurMatrix s V B) (Sum.elim z w) =
      glueQ B w + ∑ r, (2 * z r * (∑ i, V r i * w i) + s * (z r)^2) := by
  have hd (r : R) :
      (∑ k, z r * (if r = k then s else 0) * z k) = s * (z r)^2 := by
    rw [Finset.sum_eq_single r]
    · simp only [ite_true, eq_self]
      ring
    · intro k _ h
      simp [Ne.symm h]
    · simp
  have hc (r : R) : (∑ i, z r * V r i * w i) = z r * ∑ i, V r i * w i := by
    simp only [Finset.mul_sum, mul_assoc]
  have he : (∑ i, ∑ r, w i * V r i * z r) = ∑ r, z r * ∑ i, V r i * w i := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have ht (r : R) : 2 * z r * (∑ i, V r i * w i) =
      z r * (∑ i, V r i * w i) + z r * (∑ i, V r i * w i) := by ring
  simp only [glueQ, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, cwSchurMatrix,
    Finset.sum_add_distrib, hd, hc, he, ht]
  ring

theorem cwSchur_hermitian {R J : Type} [DecidableEq R]
    (s : ℝ) (V : Matrix R J ℝ) (B : Matrix J J ℝ) (h : B.IsSymm) :
    (cwSchurMatrix s V B).IsHermitian := by
  ext i j
  change cwSchurMatrix s V B j i = cwSchurMatrix s V B i j
  cases i with
  | inl r =>
    cases j with
    | inl k => simp [cwSchurMatrix, eq_comm]
    | inr j => rfl
  | inr i =>
    cases j with
    | inl k => rfl
    | inr j => exact congrFun (congrFun h i) j

theorem cwSchur_matrix_of_scaled_test {R J D : Type} [Fintype R] [Fintype J] [DecidableEq R]
    (s : ℝ) (V : Matrix R J ℝ) (B : Matrix J J ℝ) (hB : B.IsSymm)
    (q y : D → ℝ) (hs : 0 ≤ s)
    (transfer : ∀ (a b : ℝ) (_ : 0 ≤ a),
      (∀ w : J → ℝ, a * (∑ r, (∑ i, V r i * w i)^2) ≤ b * glueQ B w) ↔
        (∀ d, a * q d ≤ b * y d)) :
    (cwSchurMatrix s V B).PosSemidef ↔ (∀ d, 0 ≤ y d) ∧ (∀ d, q d ≤ s * y d) := by
  rw [← cwSchur_of_scaled_test (fun w r => ∑ i, V r i * w i) (glueQ B) q y s hs transfer,
    Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro h w z
    simpa only [← glueQ_eq, cwSchur_form] using h.2 (Sum.elim z w)
  · intro h
    refine ⟨cwSchur_hermitian s V B hB, ?_⟩
    intro v
    have he : Sum.elim (fun r => v (.inl r)) (fun i => v (.inr i)) = v := by
      funext k
      cases k <;> rfl
    rw [← glueQ_eq, ← he, cwSchur_form]
    exact h _ _

end
end FibreSum
```

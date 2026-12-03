```lean
namespace Problem
namespace RankTwoRefit

open Matrix

variable {V : Type} [Fintype V] [DecidableEq V]

theorem det_update (M B : Matrix V V ℚ) (hMB : M * B = 1)
    (U : Matrix V (Fin 2) ℚ) (W : Matrix (Fin 2) V ℚ) :
    (M + U * W).det = M.det * (1 + W * (B * U)).det := by
  have he : M * (1 + (B * U) * W) = M + U * W := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hMB, Matrix.one_mul]
  rw [← he, Matrix.det_mul, Matrix.det_one_add_mul_comm (B * U) W]

theorem numerator_right (M B : Matrix V V ℚ) (hMB : M * B = 1)
    (U : Matrix V (Fin 2) ℚ) (W : Matrix (Fin 2) V ℚ) :
    let S := 1 + W * (B * U)
    let H := S.det • B - (((B * U) * S.adjugate) * W) * B
    (M + U * W) * H = S.det • 1 := by
  let C := B * U
  let S := 1 + W * C
  let N := M + U * W
  change N * (S.det • B - ((C * S.adjugate) * W) * B) = S.det • 1
  have hNB : N * B = 1 + (U * W) * B := by
    change (M + U * W) * B = _
    rw [Matrix.add_mul, hMB]
  have hNC : N * C = U * S := by
    change N * (B * U) = U * (1 + W * (B * U))
    rw [← Matrix.mul_assoc N B U, hNB, Matrix.add_mul, Matrix.one_mul]
    simp only [Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
  calc
    _ = S.det • (N * B) - (((N * C) * S.adjugate) * W) * B := by
      rw [Matrix.mul_sub, Matrix.mul_smul]
      simp only [Matrix.mul_assoc]
    _ = S.det • 1 := by
      rw [hNC, Matrix.mul_assoc U S S.adjugate, Matrix.mul_adjugate,
        Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul,
        hNB, smul_add, add_sub_cancel_right]

theorem scaled_solution (N H : Matrix V V ℚ) (D : ℚ)
    (hNH : N * H = D • 1) (hD : D ≠ 0) (g : V → ℚ) :
    N *ᵥ (D⁻¹ • (H *ᵥ g)) = g := by
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hNH, Matrix.smul_mulVec,
    Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hD, one_smul]

def NoBoundary (N : Matrix V V ℚ) : Prop :=
  ∀ w : V → ℚ, (∀ i, 0 ≤ w i) → (∃ i, w i = 0) →
    ¬ (∀ i, 0 < (N *ᵥ w) i)

theorem reflects_nonneg (N : Matrix V V ℚ) (hn : NoBoundary N)
    (x : V → ℚ) (hx : ∀ i, 0 < x i) (hg : ∀ i, 0 < (N *ᵥ x) i)
    (z : V → ℚ) (hz : ∀ i, 0 ≤ (N *ᵥ z) i) : ∀ i, 0 ≤ z i := by
  intro i
  by_contra! hi
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image (Finset.univ : Finset V)
    (fun k => z k / x k) ⟨i, Finset.mem_univ _⟩
  let a := z j / x j
  have ha (k : V) : a ≤ z k / x k := hj k (Finset.mem_univ _)
  have han : a < 0 := (ha i).trans_lt (div_neg_of_neg_of_pos hi (hx i))
  let w := z - a • x
  apply hn w
  · intro k
    change 0 ≤ z k - a * x k
    exact sub_nonneg.mpr ((le_div_iff₀ (hx k)).mp (ha k))
  · refine ⟨j, ?_⟩
    change z j - (z j / x j) * x j = 0
    rw [div_mul_cancel₀ _ (hx j).ne', sub_self]
  · intro k
    change 0 < (N *ᵥ (z - a • x)) k
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
    change 0 < (N *ᵥ z) k - a * (N *ᵥ x) k
    exact sub_pos.mpr ((mul_neg_of_neg_of_pos han (hg k)).trans_le (hz k))

-- For a nonsingular insertion no inverse-nonnegativity hypothesis is needed:
-- every strict positive witness forces the independently refitted vector positive.
theorem nonsingular_test (N H : Matrix V V ℚ) (D : ℚ)
    (hn : NoBoundary N) (hNH : N * H = D • 1) (hD : D ≠ 0) :
    (∃ x : V → ℚ, (∀ i, 0 < x i) ∧ (∀ i, 0 < (N *ᵥ x) i)) ↔
      ∀ i, 0 < (D⁻¹ • (H *ᵥ fun _ => 1)) i := by
  let w := D⁻¹ • (H *ᵥ fun _ => 1)
  have hw : N *ᵥ w = fun _ => 1 := scaled_solution N H D hNH hD _
  have hg (i : V) : 0 < (N *ᵥ w) i := by rw [hw]; norm_num
  constructor
  · rintro ⟨x, hx, hxg⟩
    have hnn := reflects_nonneg N hn x hx hxg w (fun i => (hg i).le)
    intro i
    change 0 < w i
    by_contra! h
    exact hn w hnn ⟨i, le_antisymm h (hnn i)⟩ hg
  · intro h
    exact ⟨w, h, hg⟩

end RankTwoRefit
end Problem
```

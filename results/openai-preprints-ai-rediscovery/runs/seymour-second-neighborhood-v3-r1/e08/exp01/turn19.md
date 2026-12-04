```lean
namespace BatchTransfer

open Matrix

variable {V J K : Type} [Fintype V] [Fintype J] [Fintype K]

theorem positive_weights (T : Matrix J J ℚ) (z : J → ℚ)
    (hz : ∀ i, 0 ≤ z i) (hg : ∀ i, 0 < (T *ᵥ z) i) :
    ∃ w : J → ℚ, (∀ i, 0 < w i) ∧ ∀ i, 0 < (T *ᵥ w) i := by
  classical
  let c (i : J) := ∑ j, T i j
  let f (i : J) := (|c i| + 1) / (T *ᵥ z) i
  let t := ∑ i, f i
  have hf (i : J) : 0 ≤ f i := div_nonneg (by positivity) (hg i).le
  have ht : 0 ≤ t := Finset.sum_nonneg fun i _ => hf i
  refine ⟨fun j => z j * t + 1,
    fun j => add_pos_of_nonneg_of_pos (mul_nonneg (hz j) ht) zero_lt_one, ?_⟩
  intro i
  have hle : f i ≤ t :=
    Finset.single_le_sum (f := f) (fun j _ => hf j) (Finset.mem_univ i)
  have hp : |c i| + 1 ≤ t * (T *ᵥ z) i := (div_le_iff₀ (hg i)).mp hle
  change 0 < ∑ j, T i j * (z j * t + 1)
  simp only [mul_add, ← mul_assoc, mul_one, Finset.sum_add_distrib, ← Finset.sum_mul]
  change 0 < (T *ᵥ z) i * t + c i
  linarith only [hp, neg_abs_le (c i), mul_comm t ((T *ᵥ z) i)]

theorem strict_transfer (M : Matrix V V ℚ) (T : Matrix J J ℚ)
    (P Q : Matrix J V ℚ) (hP : ∀ i j, 0 ≤ P i j) (hQ : ∀ i j, 0 ≤ Q i j)
    (hrow : ∀ i, ∃ j, 0 < Q i j)
    (hdom : ∀ i j, (Q * M) i j ≤ (T * P) i j)
    (w : V → ℚ) (hw : ∀ j, 0 < w j) (hg : ∀ j, 0 < (M *ᵥ w) j) :
    ∃ z : J → ℚ, (∀ i, 0 < z i) ∧ ∀ i, 0 < (T *ᵥ z) i := by
  classical
  apply positive_weights T (P *ᵥ w)
  · intro i
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hP i j) (hw j).le
  · intro i
    obtain ⟨j, hj⟩ := hrow i
    have h : 0 < (Q *ᵥ (M *ᵥ w)) i :=
      Finset.sum_pos' (fun k _ => mul_nonneg (hQ i k) (hg k).le)
        ⟨j, Finset.mem_univ j, mul_pos hj (hg j)⟩
    rw [Matrix.mulVec_mulVec] at h ⊢
    exact h.trans_le (Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_right (hdom i k) (hw k).le)

def mix {L : Type} (μ : K → ℚ) (A : K → Matrix L L ℚ) : Matrix L L ℚ :=
  Matrix.of fun i j => ∑ k, μ k * A k i j

theorem corner_transfer (μ : K → ℚ) (hμ : ∀ k, 0 ≤ μ k)
    (M : K → Matrix V V ℚ) (T : K → Matrix J J ℚ) (P Q : Matrix J V ℚ)
    (hP : ∀ i j, 0 ≤ P i j) (hQ : ∀ i j, 0 ≤ Q i j)
    (hrow : ∀ i, ∃ j, 0 < Q i j)
    (hcorner : ∀ k i j, (Q * M k) i j ≤ (T k * P) i j)
    (w : V → ℚ) (hw : ∀ j, 0 < w j) (hg : ∀ j, 0 < (mix μ M *ᵥ w) j) :
    ∃ z : J → ℚ, (∀ i, 0 < z i) ∧ ∀ i, 0 < (mix μ T *ᵥ z) i := by
  classical
  apply strict_transfer (mix μ M) (mix μ T) P Q hP hQ hrow _ w hw hg
  intro i j
  calc
    (Q * mix μ M) i j = ∑ k, μ k * (Q * M k) i j := by
      change (∑ a, Q i a * ∑ k, μ k * M k a j) =
        ∑ k, μ k * ∑ a, Q i a * M k a j
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring
    _ ≤ ∑ k, μ k * (T k * P) i j :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hcorner k i j) (hμ k)
    _ = (mix μ T * P) i j := by
      symm
      change (∑ a, (∑ k, μ k * T k i a) * P a j) =
        ∑ k, μ k * ∑ a, T k i a * P a j
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring

end BatchTransfer
```

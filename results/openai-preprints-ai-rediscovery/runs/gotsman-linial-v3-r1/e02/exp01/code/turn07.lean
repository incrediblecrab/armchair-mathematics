import Mathlib

namespace Problem

abbrev Cube (n : ℕ) := Fin n → Bool

def cubeCoord {n : ℕ} (x : Cube n) (i : Fin n) : ℝ :=
  if x i then 1 else -1

def flipAt {n : ℕ} (i : Fin n) (x : Cube n) : Cube n :=
  Function.update x i (!(x i))

noncomputable def thresholdSign (t : ℝ) : ℝ :=
  if 0 ≤ t then 1 else -1

noncomputable def sensitiveVertices {n : ℕ} (f : Cube n → ℝ) (i : Fin n) :
    Finset (Cube n) := by
  classical
  exact Finset.univ.filter fun x => f x ≠ f (flipAt i x)

noncomputable def averageSensitivity {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  ∑ i : Fin n, ((sensitiveVertices f i).card : ℝ) / (2 : ℝ) ^ n

def IsMultilinear {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ m ∈ p.support, ∀ i : Fin n, m i ≤ 1

noncomputable def polynomialValue {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (x : Cube n) : ℝ :=
  MvPolynomial.eval (cubeCoord x) p

noncomputable def polynomialThreshold {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    Cube n → ℝ :=
  fun x => thresholdSign (polynomialValue p x)

def P : Prop :=
  ∃ C : ℝ, ∀ (n d : ℕ), 1 ≤ n → 1 ≤ d → d ≤ n →
    ∀ p : MvPolynomial (Fin n) ℝ,
      IsMultilinear p → p.totalDegree ≤ d →
        averageSensitivity (polynomialThreshold p) ≤ C * (d : ℝ) * Real.sqrt (n : ℝ)


noncomputable def abSum {n : ℕ} (x : Cube n) : ℝ := ∑ i, cubeCoord x i

private def abSplit (n : ℕ) : Cube (n+1) ≃ Bool × Cube n where
  toFun x := (x 0, fun i => x i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv x := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  right_inv p := by cases p; rfl

private theorem abCard (n : ℕ) : Fintype.card (Cube n) = 2^n := by
  simp [Cube]

private theorem ab_step (n : ℕ) (g : ℝ → ℝ) :
    (∑ x : Cube (n+1), g (abSum x)) =
      ∑ x : Cube n, (g (abSum x - 1) + g (abSum x + 1)) := by
  have hs (b : Bool) (x : Cube n) :
      abSum ((abSplit n).symm (b,x)) = abSum x + (if b then 1 else -1) := by
    unfold abSum
    rw [Fin.sum_univ_succ]
    change (if b then (1 : ℝ) else -1) + (∑ i, cubeCoord x i) =
      (∑ i, cubeCoord x i) + (if b then 1 else -1)
    exact add_comm _ _
  calc
    _ = ∑ p : Bool × Cube n, g (abSum ((abSplit n).symm p)) :=
      ((abSplit n).symm.sum_comp (fun x => g (abSum x))).symm
    _ = _ := by
      simp [Fintype.sum_prod_type, Fintype.sum_bool, hs, Finset.sum_add_distrib,
        sub_eq_add_neg, add_comm]

theorem ab_moments (n : ℕ) :
    (∑ x : Cube n, (abSum x)^2) = (2 : ℝ)^n * n ∧
    (∑ x : Cube n, (abSum x)^4) = (2 : ℝ)^n * (3*(n:ℝ)^2 - 2*n) := by
  induction n with
  | zero => simp [abSum, Cube]
  | succ n ih =>
    constructor
    · calc
        _ = ∑ x : Cube n, ((abSum x - 1)^2 + (abSum x + 1)^2) :=
          ab_step n (fun s => s^2)
        _ = ∑ x : Cube n, (2*(abSum x)^2 + 2) := by
          apply Finset.sum_congr rfl
          intro x _
          ring
        _ = _ := by
          simp [Finset.sum_add_distrib, ← Finset.mul_sum, ih.1, abCard] <;>
            push_cast <;> simp only [pow_succ (2 : ℝ) n] <;> ring
    · calc
        _ = ∑ x : Cube n, ((abSum x - 1)^4 + (abSum x + 1)^4) :=
          ab_step n (fun s => s^4)
        _ = ∑ x : Cube n, (2*(abSum x)^4 + 12*(abSum x)^2 + 2) := by
          apply Finset.sum_congr rfl
          intro x _
          ring
        _ = _ := by
          simp [Finset.sum_add_distrib, ← Finset.mul_sum, ih.1, ih.2, abCard] <;>
            push_cast <;> simp only [pow_succ (2 : ℝ) n] <;> ring

theorem ab_outer (k : ℕ) (hk : 0 < k) :
    3 * (2 : ℝ)^k ≤ 32 * ∑ x : Cube k,
      if (k : ℝ) ≤ 2*(abSum x)^2 then (1 : ℝ) else 0 := by
  classical
  have h (x : Cube k) :
      17*(k:ℝ)*(abSum x)^2 - 2*(abSum x)^4 - 8*(k:ℝ)^2 ≤
        32*(k:ℝ)^2 * (if (k:ℝ) ≤ 2*(abSum x)^2 then (1:ℝ) else 0) := by
    split_ifs with hx
    · nlinarith [sq_nonneg (4*(abSum x)^2 - 17*k), sq_nonneg (k:ℝ)]
    · have h₁ : 2*(abSum x)^2 - k ≤ 0 := by linarith
      have h₂ : 0 ≤ 8*(k:ℝ) - (abSum x)^2 := by linarith [Nat.cast_nonneg (R := ℝ) k]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg h₁ h₂]
  have H := Finset.sum_le_sum (s := Finset.univ) (fun x _ => h x)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, abCard, nsmul_eq_mul, (ab_moments k).1, (ab_moments k).2,
    Nat.cast_pow, Nat.cast_ofNat] at H
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  by_contra! hf
  have hb := mul_pos (sub_pos.mpr hf) (sq_pos_of_pos hk')
  nlinarith [mul_nonneg (show 0 ≤ (2:ℝ)^k by positivity) hk'.le]



end Problem

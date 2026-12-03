import Mathlib

namespace Problem

abbrev RealL2 := lp (fun _ : ℕ => ℝ) 2

def DoublingAtMost (S : Set RealL2) (bound : ℕ) : Prop :=
  ∀ x : S, ∀ r : ℝ, 0 < r →
    ∃ centers : Finset S, centers.card ≤ bound ∧
      ∀ y : S, dist y x < r → ∃ c ∈ centers, dist y c < r / 2

def IsDoubling (S : Set RealL2) : Prop :=
  ∃ bound : ℕ, DoublingAtMost S bound

def AdmitsBiLipschitzEmbedding (S : Set RealL2) (k : ℕ) : Prop :=
  ∃ f : S → EuclideanSpace ℝ (Fin k),
    ∃ a : ℝ, 0 < a ∧ ∃ D : ℝ, 1 ≤ D ∧
      ∀ x y : S, a * dist x y ≤ dist (f x) (f y) ∧
        dist (f x) (f y) ≤ D * a * dist x y

def P : Prop :=
  ∀ S : Set RealL2, IsDoubling S → ∃ k : ℕ, AdmitsBiLipschitzEmbedding S k


noncomputable def fourTreeTerm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (s : ℤ) (d : ℤ → V) (n : ℕ) : V :=
  ((4 : ℝ) ^ s * (1 / 4 : ℝ) ^ n) • d (s - (n : ℤ))

noncomputable def fourTreeSum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (s : ℤ) (d : ℤ → V) : V :=
  ∑' n : ℕ, fourTreeTerm s d n

theorem fourTreeMajor (s : ℤ) (B : ℝ) :
    HasSum (fun n : ℕ => ((4 : ℝ) ^ s * B) * (1 / 4 : ℝ) ^ n)
      (((4 : ℝ) ^ s * B) * (4 / 3)) := by
  have hg : HasSum (fun n : ℕ => (1 / 4 : ℝ) ^ n) (1 - 1 / 4 : ℝ)⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  convert hg.mul_left ((4 : ℝ) ^ s * B) using 1 <;> norm_num

section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
variable {d e : ℤ → V} {B K : ℝ}

theorem fourTreeDom (hd : ∀ j, ‖d j‖ ≤ B) (s : ℤ) (n : ℕ) :
    ‖fourTreeTerm s d n‖ ≤ ((4 : ℝ) ^ s * B) * (1 / 4 : ℝ) ^ n := by
  rw [fourTreeTerm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ ((4 : ℝ) ^ s * (1 / 4 : ℝ) ^ n) * B :=
      mul_le_mul_of_nonneg_left (hd _) (by positivity)
    _ = _ := by ring

theorem fourTreeSummable (hd : ∀ j, ‖d j‖ ≤ B) (s : ℤ) :
    Summable (fourTreeTerm s d) :=
  Summable.of_norm_bounded _ (fourTreeMajor s B).summable (fourTreeDom hd s)

theorem fourTreeBound (hd : ∀ j, ‖d j‖ ≤ B) (s : ℤ) :
    ‖fourTreeSum s d‖ ≤ ((4 : ℝ) ^ s * B) * (4 / 3) := by
  have hn : Summable (fun n => ‖fourTreeTerm s d n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fourTreeDom hd s)
      (fourTreeMajor s B).summable
  calc
    _ ≤ ∑' n, ‖fourTreeTerm s d n‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n : ℕ, ((4 : ℝ) ^ s * B) * (1 / 4 : ℝ) ^ n :=
      hn.tsum_le_tsum (fourTreeDom hd s) (fourTreeMajor s B).summable
    _ = _ := (fourTreeMajor s B).tsum_eq

theorem fourTreeSub (hd : ∀ j, ‖d j‖ ≤ K) (he : ∀ j, ‖e j‖ ≤ K) (s : ℤ) :
    fourTreeSum s d - fourTreeSum s e = fourTreeSum s (fun j => d j - e j) := by
  unfold fourTreeSum
  rw [← (fourTreeSummable hd s).tsum_sub (fourTreeSummable he s)]
  apply tsum_congr
  intro n
  simp only [fourTreeTerm, smul_sub]

theorem fourTreeRec (hd : ∀ j, ‖d j‖ ≤ B) (s : ℤ) :
    fourTreeSum (s + 1) d = (4 : ℝ) ^ (s + 1) • d (s + 1) + fourTreeSum s d := by
  unfold fourTreeSum
  rw [(fourTreeSummable hd (s + 1)).tsum_eq_zero_add]
  congr 1
  · simp [fourTreeTerm]
  · apply tsum_congr
    intro n
    unfold fourTreeTerm
    rw [Nat.cast_succ, show s + 1 - ((n : ℤ) + 1) = s - n by omega,
      zpow_add₀ (by norm_num : (4 : ℝ) ≠ 0), zpow_one, pow_succ]
    congr 1 <;> ring

end

#check Int.exists_greatest_of_bdd
#check Int.le_induction
#check exists_int_pow_near
#check exists_mem_Ico_zpow
#check zpow_le_zpow_right₀
#check exists_lt_zpow
#check exists_zpow_lt
#check EuclideanSpace.basisFun
#check Orthonormal.inner_eq_zero
#check norm_sub_sq_real
#check real_inner_self_eq_norm_sq
#check EuclideanSpace.single
#check EuclideanSpace.dist_eq
#check dist_triangle_sub_left
#check norm_sub_norm_le



end Problem

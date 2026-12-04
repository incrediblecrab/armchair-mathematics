```lean
namespace OrthogonalWalk

private theorem squareSum {I : Type*} [Fintype I] (a : I → ℝ) :
    (∑ i, a i)^2 = ∑ ij : I × I, a ij.1 * a ij.2 := by
  rw [Fintype.sum_prod_type, sq, Finset.sum_mul]
  simp only [Finset.mul_sum]

private theorem traceBound {k : ℕ} (a : Fin k → ℝ) :
    (∑ t, a t)^2 ≤ (k : ℝ) * ∑ t, (a t)^2 := by
  calc
    _ = ∑ i, ∑ j, a i * a j := by rw [squareSum, Fintype.sum_prod_type]
    _ ≤ ∑ i : Fin k, ∑ j : Fin k, ((a i)^2 + (a j)^2) / 2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      nlinarith only [sq_nonneg (a i - a j)]
    _ = _ := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum]
      ring

private theorem gramBudget {n k : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin k)) :
    (∑ i, ‖v i‖^2)^2 ≤
      (k : ℝ) * ∑ i, ∑ j, (inner ℝ (v i) (v j))^2 := by
  classical
  let a (i : Fin n) (t : Fin k) : ℝ := v i t
  have ip (i j : Fin n) : inner ℝ (v i) (v j) = ∑ t, a i t * a j t := by
    first
    | rfl
    | change (∑ t, a j t * a i t) = _
      exact Finset.sum_congr rfl fun t _ => mul_comm .. 
    | simp [a, PiLp.inner_apply, Real.inner_apply, mul_comm]
  let B (t u : Fin k) := ∑ i, a i t * a i u
  have tr : (∑ i, ‖v i‖^2) = ∑ t, B t t := by
    simp_rw [← real_inner_self_eq_norm_sq, ip]
    exact Finset.sum_comm
  let W (ij : Fin n × Fin n) (tu : Fin k × Fin k) :=
    (a ij.1 tu.1 * a ij.1 tu.2) * (a ij.2 tu.1 * a ij.2 tu.2)
  have gram : (∑ t, ∑ u, (B t u)^2) = ∑ i, ∑ j, (inner ℝ (v i) (v j))^2 := by
    calc
      _ = ∑ tu : Fin k × Fin k, (B tu.1 tu.2)^2 := by rw [Fintype.sum_prod_type]
      _ = ∑ tu : Fin k × Fin k, ∑ ij : Fin n × Fin n, W ij tu := by
        apply Finset.sum_congr rfl
        intro tu _
        exact squareSum (fun i => a i tu.1 * a i tu.2)
      _ = ∑ ij : Fin n × Fin n, ∑ tu : Fin k × Fin k, W ij tu := Finset.sum_comm
      _ = ∑ ij : Fin n × Fin n, (inner ℝ (v ij.1) (v ij.2))^2 := by
        apply Finset.sum_congr rfl
        intro ij _
        rw [ip, squareSum]
        apply Finset.sum_congr rfl
        intro tu _
        dsimp [W]
        ring
      _ = _ := by rw [Fintype.sum_prod_type]
  have diag (t : Fin k) : (B t t)^2 ≤ ∑ u, (B t u)^2 :=
    Finset.single_le_sum (f := fun u => (B t u)^2)
      (fun u _ => sq_nonneg _) (Finset.mem_univ t)
  rw [tr, ← gram]
  exact (traceBound _).trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun t _ => diag t)) (Nat.cast_nonneg k))

private theorem rectangle {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b c d : E) :
    2 * inner ℝ (b-a) (d-c) =
      dist b c ^ 2 + dist a d ^ 2 - dist b d ^ 2 - dist a c ^ 2 := by
  simp only [dist_eq_norm, norm_sub_sq_real, inner_sub_left, inner_sub_right]
  ring

-- The source walk is x_i = e_0 + ... + e_{i-1}, so d(x_i,x_j)^2 = j-i
-- for i ≤ j. No linearity or equivariance of its proposed chart is assumed.
theorem orthogonal_walk_dimension {n k : ℕ} (δ : ℝ) (hδ : 0 ≤ δ)
    (f : ℕ → EuclideanSpace ℝ (Fin k))
    (chart : ∀ i j : ℕ, i ≤ j → j ≤ n →
      (j : ℝ) - (i : ℝ) ≤ dist (f i) (f j)^2 ∧
      dist (f i) (f j)^2 ≤ (1+δ) * ((j : ℝ) - (i : ℝ))) :
    (n : ℝ) ≤ (k : ℝ) * ((1+δ)^2 + (n : ℝ)^3 * δ^2) := by
  classical
  let v (i : Fin n) := f (i.val+1) - f i.val
  have edge (i : Fin n) : 1 ≤ ‖v i‖^2 ∧ ‖v i‖^2 ≤ 1+δ := by
    have H := chart i.val (i.val+1) (by omega) i.isLt
    rw [dist_comm (f i.val) (f (i.val+1)), dist_eq_norm] at H
    push_cast at H
    dsimp [v]
    constructor <;> nlinarith only [H.1, H.2]
  have cross (i j : Fin n) (hlt : i.val < j.val) :
      |inner ℝ (v i) (v j)| ≤ δ*(n : ℝ) := by
    have A := chart (i.val+1) j.val hlt j.isLt.le
    have B := chart i.val (j.val+1) (by omega) j.isLt
    have C := chart (i.val+1) (j.val+1) (by omega) j.isLt
    have D := chart i.val j.val hlt.le j.isLt.le
    have H := rectangle (f i.val) (f (i.val+1)) (f j.val) (f (j.val+1))
    change 2 * inner ℝ (v i) (v j) = _ at H
    push_cast at A B C D
    have hj : (j.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast j.isLt.le
    have hi : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    have cap := mul_le_mul_of_nonneg_left
      (show (j.val : ℝ) - (i.val : ℝ) ≤ (n : ℝ) by linarith) hδ
    apply abs_le.mpr
    constructor <;> nlinarith only [H, A.1, A.2, B.1, B.2, C.1, C.2, D.1, D.2, cap]
  have off (i j : Fin n) (hne : j ≠ i) :
      (inner ℝ (v i) (v j))^2 ≤ (δ*(n : ℝ))^2 := by
    have H : |inner ℝ (v i) (v j)| ≤ δ*(n : ℝ) := by
      rcases lt_or_gt_of_ne hne with h | h
      · rw [real_inner_comm]
        exact cross j i h
      · exact cross i j h
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) H 2
  have row (i : Fin n) :
      (∑ j, (inner ℝ (v i) (v j))^2) ≤ (1+δ)^2 + (n : ℝ)*(δ*n)^2 := by
    calc
      _ ≤ ∑ j : Fin n, ((if j = i then (1+δ)^2 else 0) + (δ*(n : ℝ))^2) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases e : j = i
        · subst j
          rw [if_pos rfl, real_inner_self_eq_norm_sq]
          exact (pow_le_pow_left₀ (sq_nonneg _) (edge i).2 2).trans
            (le_add_of_nonneg_right (sq_nonneg _))
        · rw [if_neg e, zero_add]
          exact off i j e
      _ = _ := by simp [Finset.sum_add_distrib, nsmul_eq_mul]
  have low : (n : ℝ) ≤ ∑ i, ‖v i‖^2 := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (edge i).1)
  have high : (∑ i, ∑ j, (inner ℝ (v i) (v j))^2) ≤
      (n : ℝ)*((1+δ)^2 + (n : ℝ)*(δ*n)^2) := by
    simpa [nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => row i)
  have T := (pow_le_pow_left₀ (Nat.cast_nonneg n : (0 : ℝ) ≤ n) low 2).trans
    ((gramBudget v).trans (mul_le_mul_of_nonneg_left high (Nat.cast_nonneg k)))
  by_cases hn : n = 0
  · subst n
    positivity
  have hp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  by_contra! H
  nlinarith only [T, mul_pos hp (sub_pos.mpr H)]

end OrthogonalWalk
```

```lean
-- Squaring an atom probability eliminates the terms involving only the
-- first block. For a quadratic the difference is affine in that block.
theorem scCollisionDecouple {X Y : Type*} [Fintype X] [Fintype Y]
    (q : X → Y → ℝ) :
    (∑ x, ∑ y, if q x y = 0 then (1 : ℝ) else 0)^2 ≤
      (Fintype.card X : ℝ) *
        ∑ x, ∑ y, ∑ z, if q x y = q x z then (1 : ℝ) else 0 := by
  classical
  let R := fun x => ∑ y, if q x y = 0 then (1 : ℝ) else 0
  have hcs : (∑ x, R x)^2 ≤ (Fintype.card X : ℝ) * ∑ x, (R x)^2 := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset X)) (fun x _ =>
      Finset.sum_le_sum (s := (Finset.univ : Finset X)) (fun z _ =>
        show R x * R z + R x * R z ≤ (R x)^2 + (R z)^2 by
          nlinarith only [sq_nonneg (R x - R z)]))
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul] at h
    linarith only [h]
  have hp (x : X) : (R x)^2 ≤
      ∑ y, ∑ z, if q x y = q x z then (1 : ℝ) else 0 := by
    dsimp only [R]
    rw [sq, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro y _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro z _
    by_cases hy : q x y = 0 <;> by_cases hz : q x z = 0 <;>
      by_cases he : q x y = q x z <;> simp_all
  exact hcs.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun x _ => hp x) (Nat.cast_nonneg _))

-- A triangular minor with nonzero diagonal gives one fresh fair bit
-- per row. Conditional on the earlier bits, at most one setting kills
-- that row's affine coefficient.
def scTriZeros (z : (j : ℕ) → Cube j → Bool → Bool) : (m : ℕ) → Cube m → ℕ
  | 0, _ => 0
  | j+1, x => scTriZeros z j (fun i => x i.succ) +
      (if z j (fun i => x i.succ) (x 0) then 1 else 0)

theorem scTriangularMoment (z : (j : ℕ) → Cube j → Bool → Bool)
    (hz : ∀ j x, z j x false = false ∨ z j x true = false) (m : ℕ) :
    (∑ x : Cube m, (2 : ℕ)^(scTriZeros z m x)) ≤ 3^m := by
  induction m with
  | zero => simp [scTriZeros]
  | succ j ih =>
    let F := fun x : Cube (j+1) => (2 : ℕ)^(scTriZeros z (j+1) x)
    have hc (b : Bool) (x : Cube j) : F ((blockSplitCube j) (b,x)) =
        2^(scTriZeros z j x) * 2^(if z j x b then 1 else 0) := by
      simp [F, blockSplitCube, scTriZeros, pow_add]
    have hp (x : Cube j) :
        F ((blockSplitCube j) (true,x)) + F ((blockSplitCube j) (false,x)) ≤
          3 * 2^(scTriZeros z j x) := by
      rw [hc, hc]
      rcases hz j x with h | h
      · rw [h]; cases z j x true <;> simp <;> omega
      · rw [h]; cases z j x false <;> simp <;> omega
    calc
      ∑ x, F x = ∑ p : Bool × Cube j, F ((blockSplitCube j) p) :=
        ((blockSplitCube j).sum_comp F).symm
      _ = ∑ x : Cube j, (F ((blockSplitCube j) (true,x)) +
            F ((blockSplitCube j) (false,x))) := by
          rw [Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib]
      _ ≤ ∑ x : Cube j, 3 * 2^(scTriZeros z j x) :=
        Finset.sum_le_sum fun x _ => hp x
      _ ≤ 3^(j+1) := by
        rw [← Finset.mul_sum, pow_succ]
        simpa only [Nat.mul_comm 3] using Nat.mul_le_mul_left 3 ih

theorem scTriangularTail (z : (j : ℕ) → Cube j → Bool → Bool)
    (hz : ∀ j x, z j x false = false ∨ z j x true = false) (m k : ℕ) :
    (Finset.univ.filter (fun x : Cube m => m-k ≤ scTriZeros z m x)).card *
        2^(m-k) ≤ 3^m := by
  classical
  let A := Finset.univ.filter (fun x : Cube m => m-k ≤ scTriZeros z m x)
  change A.card * 2^(m-k) ≤ _
  calc
    _ = ∑ _x ∈ A, 2^(m-k) := by simp
    _ ≤ ∑ x ∈ A, 2^(scTriZeros z m x) := Finset.sum_le_sum fun x hx =>
      Nat.pow_le_pow_right (by decide : 0 < 2) (Finset.mem_filter.mp hx).2
    _ ≤ ∑ x : Cube m, 2^(scTriZeros z m x) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := scTriangularMoment z hz m
```

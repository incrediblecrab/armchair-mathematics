```lean
namespace PairRepairColumnPrices

open Matrix

variable {W V : Type} [Fintype W] [Fintype V] [DecidableEq W] [DecidableEq V]

set_option maxHeartbeats 600000 in
theorem common_prices
    (e : W → V) (s : W) (N : Matrix W W ℚ) (T C : Matrix W V ℚ)
    (H K : Finset W) (hd : Disjoint H K)
    (kind : ∀ i, N i s =
      (if i ∈ H then (1 : ℚ) else 0) - (if i ∈ K then 1 else 0))
    (hT : ∀ a j, 0 ≤ T a j)
    (bound : ∀ i j, (if e i = j then (1 : ℚ) else 0) ≤ (N*T) i j + C i j)
    (free : ∀ i, i ∉ H → ∀ j, C i j ≤ 0)
    (y : W → ℚ) (hy : ∀ i, 0 ≤ y i) (hp : ∃ i, 0 < y i)
    (dual : ∀ a, (y ᵥ* N) a ≤ 0) :
    ∃ p q : W → ℚ, (∀ i, 0 ≤ p i ∧ 0 ≤ q i) ∧
      (∀ i, i ∉ H → p i = 0) ∧ (∀ i, i ∉ K → q i = 0) ∧
      (∑ i, p i) = 1 ∧ (∑ i, q i) = 1 ∧
      ∀ j, (∑ i, (p i + q i) * (if e i = j then (1 : ℚ) else 0)) ≤
        ∑ i, (p i + q i) * C i j := by
  let A := N*T
  let u (i : W) := if i ∈ H then y i else 0
  let v (i : W) := if i ∈ K then y i else 0
  let U := ∑ i, u i
  let Z := ∑ i, v i
  have hu (i : W) : 0 ≤ u i := by dsimp [u]; split <;> simp [hy]
  have hv (i : W) : 0 ≤ v i := by dsimp [v]; split <;> simp [hy]
  have order : U ≤ Z := by
    have hh := dual s
    change (∑ i, y i * N i s) ≤ 0 at hh
    simp only [kind, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib] at hh
    exact sub_nonpos.mp hh
  have residual (j : V) : (∑ i, y i * A i j) ≤ 0 := by
    change (y ᵥ* (N*T)) j ≤ 0
    rw [← Matrix.vecMul_vecMul]
    exact Finset.sum_nonpos fun k _ => mul_nonpos_of_nonpos_of_nonneg (dual k) (hT k j)
  have outs (i : W) (hi : i ∉ H) (j : V) :
      (if e i = j then (1 : ℚ) else 0) ≤ A i j := by
    have h := bound i j
    change _ ≤ A i j + C i j at h
    linarith [free i hi j]
  have out0 (i : W) (hi : i ∉ H) (j : V) : 0 ≤ A i j := by
    have hh := outs i hi j
    split at hh <;> linarith
  have inside : ∃ a ∈ H, 0 < y a := by
    by_contra! hno
    obtain ⟨i, hi⟩ := hp
    have hn : i ∉ H := fun ha => hi.not_ge (hno i ha)
    have hpos : 0 < ∑ k, y k * A k (e i) := by
      apply Finset.sum_pos'
      · intro k _
        by_cases hk : k ∈ H
        · rw [le_antisymm (hno k hk) (hy k), zero_mul]
        · exact mul_nonneg (hy k) (out0 k hk _)
      · have hk : 1 ≤ A i (e i) := by simpa using outs i hn (e i)
        exact ⟨i, Finset.mem_univ _, mul_pos hi (zero_lt_one.trans_le hk)⟩
    exact hpos.not_ge (residual _)
  obtain ⟨a, ha, hay⟩ := inside
  have hU : 0 < U := Finset.sum_pos' (fun k _ => hu k)
    ⟨a, Finset.mem_univ _, by simpa [u, ha] using hay⟩
  have hZ : 0 < Z := hU.trans_le order
  let p (i : W) := u i / U
  let q (i : W) := v i / Z
  have normP : (∑ i, p i) = 1 := by
    change (∑ i, u i / U) = 1
    rw [← Finset.sum_div]
    exact div_self hU.ne'
  have normQ : (∑ i, q i) = 1 := by
    change (∑ i, v i / Z) = 1
    rw [← Finset.sum_div]
    exact div_self hZ.ne'
  have pq (i : W) : 0 ≤ p i + q i :=
    add_nonneg (div_nonneg (hu i) hU.le) (div_nonneg (hv i) hZ.le)
  refine ⟨p,q,fun i => ⟨div_nonneg (hu i) hU.le, div_nonneg (hv i) hZ.le⟩,
    fun i hi => by simp [p,u,hi], fun i hi => by simp [q,v,hi], normP, normQ, ?_⟩
  intro j
  have neg : (∑ i, (p i + q i) * A i j) ≤ 0 := by
    calc
      _ ≤ ∑ i, (y i / U) * A i j := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hh : i ∈ H
        · have hk : i ∉ K := fun h => Finset.disjoint_left.mp hd hh h
          simp [p,q,u,v,hh,hk]
        · apply mul_le_mul_of_nonneg_right _ (out0 i hh j)
          by_cases hk : i ∈ K
          · simp only [p,q,u,v,if_neg hh,if_pos hk,zero_div,zero_add]
            exact div_le_div_of_nonneg_left (hy i) hU order
          · simpa [p,q,u,v,hh,hk] using div_nonneg (hy i) hU.le
      _ = (∑ i, y i * A i j) / U := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (residual j) hU.le
  calc
    _ ≤ ∑ i, (p i + q i) * (A i j + C i j) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bound i j) (pq i)
    _ = (∑ i, (p i + q i) * A i j) + ∑ i, (p i + q i) * C i j := by
      simp only [mul_add, Finset.sum_add_distrib]
    _ ≤ _ := by simpa only [zero_add] using
        add_le_add_right neg (∑ i, (p i + q i) * C i j)

/-- `P` keeps the exterior coordinates and puts zero at the replacement.
`D` can be any entrywise upper bound on the old rows minus the resulting
new rows. The two distributions do not depend on the inverse column `j`. -/
theorem inverse_prices
    (e : W → V) (s : W) (M B : Matrix V V ℚ) (N : Matrix W W ℚ)
    (P D : Matrix W V ℚ) (H K : Finset W) (hd : Disjoint H K)
    (kind : ∀ i, N i s =
      (if i ∈ H then (1 : ℚ) else 0) - (if i ∈ K then 1 else 0))
    (inv : M*B = 1) (hB : ∀ i j, 0 ≤ B i j) (hP : ∀ i j, 0 ≤ P i j)
    (entry : ∀ i j, M (e i) j ≤ (N*P) i j + D i j)
    (free : ∀ i, i ∉ H → ∀ j, D i j ≤ 0)
    (y : W → ℚ) (hy : ∀ i, 0 ≤ y i) (hp : ∃ i, 0 < y i)
    (dual : ∀ a, (y ᵥ* N) a ≤ 0) :
    ∃ p q : W → ℚ, (∀ i, 0 ≤ p i ∧ 0 ≤ q i) ∧
      (∀ i, i ∉ H → p i = 0) ∧ (∀ i, i ∉ K → q i = 0) ∧
      (∑ i, p i) = 1 ∧ (∑ i, q i) = 1 ∧
      ∀ j, (∑ i, (p i + q i) * (if e i = j then (1 : ℚ) else 0)) ≤
        ∑ i, (p i + q i) * (D*B) i j := by
  apply common_prices e s N (P*B) (D*B) H K hd kind _ _ _ y hy hp dual
  · intro i j
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hP i k) (hB k j)
  · intro i j
    calc
      (if e i = j then (1 : ℚ) else 0) = (M*B) (e i) j := by
        rw [inv, Matrix.one_apply]
      _ ≤ ((N*P+D)*B) i j := Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_right (entry i k) (hB k j)
      _ = _ := by rw [add_mul, Matrix.mul_assoc]; rfl
  · intro i hi j
    exact Finset.sum_nonpos fun k _ => mul_nonpos_of_nonpos_of_nonneg (free i hi k) (hB k j)

end PairRepairColumnPrices
```

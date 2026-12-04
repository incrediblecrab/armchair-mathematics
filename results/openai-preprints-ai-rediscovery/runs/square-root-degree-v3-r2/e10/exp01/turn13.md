```lean
private def pairCutWeight {n : ℕ} (c : Fin n → ℕ) (j : ℕ) : ℤ :=
  ∑ u, if c u ≤ j then 1 else 0

private theorem pairIntervalCount (N a b : ℕ) :
    (∑ j ∈ Finset.range N, if a ≤ j ∧ j < b then (1 : ℤ) else 0) =
      ((min N b - a : ℕ) : ℤ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    split_ifs <;> omega

private theorem pairReverseInner {n : ℕ} (N : ℕ) (c : Fin n → ℕ) :
    (∑ j ∈ Finset.range N, pairCutWeight c j * pairCutWeight c (N-1-j)) =
      ∑ u, ∑ v, ((N - c v - c u : ℕ) : ℤ) := by
  have h (u v : Fin n) :
      (∑ j ∈ Finset.range N, (if c u ≤ j then (1 : ℤ) else 0) *
        (if c v ≤ N-1-j then (1 : ℤ) else 0)) =
      ((N - c v - c u : ℕ) : ℤ) := by
    calc
      _ = ∑ j ∈ Finset.range N, if c u ≤ j ∧ j < N-c v then (1 : ℤ) else 0 := by
        apply Finset.sum_congr rfl
        intro j hj
        have hj' := Finset.mem_range.mp hj
        have hb : c v ≤ N-1-j ↔ j < N-c v := by omega
        by_cases ha : c u ≤ j <;> by_cases hv : j < N-c v <;> simp [ha, hb, hv]
      _ = _ := by
        rw [pairIntervalCount, min_eq_right (Nat.sub_le _ _)]
  let A (j : ℕ) (u : Fin n) : ℤ := if c u ≤ j then 1 else 0
  let B (j : ℕ) (v : Fin n) : ℤ := if c v ≤ N-1-j then 1 else 0
  calc
    _ = ∑ j ∈ Finset.range N, ∑ u : Fin n, ∑ v : Fin n, A j u * B j v := by
      apply Finset.sum_congr rfl
      intro j _
      change (∑ u, A j u) * (∑ v, B j v) = _
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ = ∑ u : Fin n, ∑ j ∈ Finset.range N, ∑ v : Fin n, A j u * B j v :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ => h u v

private theorem pairHingeCancel (a b : ℤ) :
    max a 0 + max b 0 - max (a+b) 0 =
      min (max a 0) (max (-b) 0) + min (max b 0) (max (-a) 0) := by
  omega

theorem pair_split_discrepancy {n : ℕ} (N0 N1 : ℕ) (c0 c1 : Fin n → ℕ) :
    let inner := fun (N : ℕ) (c : Fin n → ℕ) =>
      ∑ j ∈ Finset.range N, pairCutWeight c j * pairCutWeight c (N-1-j)
    let s := fun (N : ℕ) (c : Fin n → ℕ) (u v : Fin n) =>
      (N : ℤ) - c u - c v
    inner N0 c0 + inner N1 c1 - inner (N0+N1) (fun u => c0 u + c1 u) =
      ∑ u, ∑ v,
        (min (max (s N0 c0 u v) 0) (max (-(s N1 c1 u v)) 0) +
         min (max (s N1 c1 u v) 0) (max (-(s N0 c0 u v)) 0)) := by
  dsimp only
  simp only [pairReverseInner, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  have conv (N a b : ℕ) : ((N-b-a : ℕ) : ℤ) = max ((N : ℤ)-a-b) 0 := by omega
  simp only [conv, Nat.cast_add]
  rw [show (N0 : ℤ) + N1 - (c0 u + c1 u) - (c0 v + c1 v) =
    ((N0 : ℤ)-c0 u-c0 v) + ((N1 : ℤ)-c1 u-c1 v) by ring]
  exact pairHingeCancel _ _
```

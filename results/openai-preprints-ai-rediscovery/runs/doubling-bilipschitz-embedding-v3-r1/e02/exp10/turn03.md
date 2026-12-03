```lean
theorem normalize_padded_partition
    {X I : Type*} [PseudoMetricSpace X] [Fintype I]
    (M : ℕ) (hM : 0 < M) (t : ℝ) (ht : 0 < t)
    (label : X → Fin (2*M) → I) (A : X → Fin (2*M) → I → ℝ)
    (hout : ∀ x j i, i ≠ label x j → A x j i = 0)
    (hlip : ∀ x y j i, |A x j i - A y j i| ≤ dist x y)
    (hpad : ∀ x, ∃ G : Finset (Fin (2*M)), M ≤ G.card ∧
      ∀ j ∈ G, t ≤ A x j (label x j)) :
    ∃ W : X → Fin (2*M) → I → ℝ,
      (∀ x, (∑ j, ∑ i, (W x j i)^2) = 1) ∧
      (∀ x j i, i ≠ label x j → W x j i = 0) ∧
      ∀ x y, (∑ j, ∑ i, (W x j i - W y j i)^2) ≤ (2 * dist x y / t)^2 := by
  classical
  let E (x : X) := ∑ j, ∑ i, (A x j i)^2
  let N (x : X) := Real.sqrt (E x)
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  have low (x : X) : (M : ℝ) * t^2 ≤ E x := by
    obtain ⟨G, hG, hp⟩ := hpad x
    calc
      (M : ℝ) * t^2 ≤ (G.card : ℝ) * t^2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hG) (sq_nonneg _)
      _ = ∑ _j ∈ G, t^2 := by simp [nsmul_eq_mul]
      _ ≤ ∑ j ∈ G, ∑ i, (A x j i)^2 := by
        apply Finset.sum_le_sum
        intro j hj
        exact (pow_le_pow_left₀ ht.le (hp j hj) 2).trans
          (Finset.single_le_sum (f := fun i => (A x j i)^2)
            (fun i _ => sq_nonneg _) (Finset.mem_univ (label x j)))
      _ ≤ E x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G)
        (fun j _ _ => Finset.sum_nonneg fun i _ => sq_nonneg _)
  have epos (x : X) : 0 < E x := (mul_pos hm (sq_pos_of_pos ht)).trans_le (low x)
  have hn (x : X) : 0 < N x := Real.sqrt_pos.2 (epos x)
  have nsq (x : X) : (N x)^2 = E x := Real.sq_sqrt (epos x).le
  let W (x : X) (j : Fin (2*M)) (i : I) := A x j i / N x
  have unit (x : X) : (∑ j, ∑ i, (W x j i)^2) = 1 := by
    simp only [W, div_pow, ← Finset.sum_div]
    change E x / (N x)^2 = 1
    rw [nsq, div_self (epos x).ne']
  refine ⟨W, unit, fun x j i hi => by simp [W, hout x j i hi], ?_⟩
  intro x y
  have row (j : Fin (2*M)) :
      (∑ i, (A x j i - A y j i)^2) ≤ (dist x y)^2 + (dist x y)^2 := by
    calc
      _ ≤ ∑ i, ((if i = label x j then (dist x y)^2 else 0) +
                 (if i = label y j then (dist x y)^2 else 0)) := by
        apply Finset.sum_le_sum
        intro i _
        have h : (A x j i - A y j i)^2 ≤ (dist x y)^2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hlip x y j i) 2
        by_cases hx : i = label x j <;> by_cases hy : i = label y j
        · simpa only [if_pos hx, if_pos hy] using
            h.trans (le_add_of_nonneg_right (sq_nonneg (dist x y)))
        · simpa only [if_pos hx, if_neg hy, add_zero] using h
        · simpa only [if_neg hx, if_pos hy, zero_add] using h
        · simp [hx, hy, hout x j i hx, hout y j i hy]
      _ = _ := by simp [Finset.sum_add_distrib]
  have upper : (∑ j, ∑ i, (A x j i - A y j i)^2) ≤ 4*(M : ℝ)*(dist x y)^2 := by
    calc
      _ ≤ ∑ _j : Fin (2*M), ((dist x y)^2 + (dist x y)^2) :=
        Finset.sum_le_sum fun j _ => row j
      _ = _ := by simp [nsmul_eq_mul] <;> ring
  have undo (z : X) (j : Fin (2*M)) (i : I) : N z * W z j i = A z j i := by
    dsimp only [W]
    field_simp [(hn z).ne'] <;> ring
  have term (j : Fin (2*M)) (i : I) :
      (A x j i - A y j i)^2 =
        (N x * N y) * (W x j i - W y j i)^2 +
        (N x - N y) * (N x * (W x j i)^2 - N y * (W y j i)^2) := by
    rw [← undo x j i, ← undo y j i]
    ring
  let Q := ∑ j, ∑ i, (W x j i - W y j i)^2
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => sq_nonneg _
  have split : (∑ j, ∑ i, (A x j i - A y j i)^2) =
      (N x * N y) * Q + (N x - N y)^2 := by
    dsimp only [Q]
    simp_rw [term]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      unit, mul_one] <;> ring
  have prodlow : (M : ℝ)*t^2 ≤ N x * N y := by
    rcases le_total (N x) (N y) with h | h
    · nlinarith only [low x, nsq x, mul_le_mul_of_nonneg_left h (hn x).le]
    · nlinarith only [low y, nsq y, mul_le_mul_of_nonneg_right h (hn y).le]
  have key : (M : ℝ) * (Q * t^2) ≤ (M : ℝ) * (4*(dist x y)^2) := by
    nlinarith only [mul_le_mul_of_nonneg_right prodlow hQ, split, upper, sq_nonneg (N x - N y)]
  change Q ≤ _
  rw [div_pow, le_div_iff₀ (sq_pos_of_pos ht)]
  nlinarith only [(mul_le_mul_left hm).mp key]
```

```lean
set_option maxHeartbeats 1000000 in
theorem symmetricScores_commonWitness
    {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1)
    (Y : ι → α → ℝ) (e : ι → α ≃ α)
    (he : ∀ i x, w (e i x) = w x)
    (hneg : ∀ i x, Y i (e i x) = -Y i x)
    (hfix : ∀ i j, j ≠ i → ∀ x, Y j (e i x) = Y j x) :
    let q (i : ι) := ∑ x, w x *
      (if |∑ j ∈ Finset.univ.erase i, Y j x| < |Y i x| then (1 : ℝ) else 0)
    ∑ i, (q i)^2 ≤ 1 := by
  classical
  let E (f : α → ℝ) := ∑ x, w x * f x
  let R (i : ι) (x : α) := ∑ j ∈ Finset.univ.erase i, Y j x
  let q (i : ι) := E (fun x => if |R i x| < |Y i x| then (1 : ℝ) else 0)
  change ∑ i, (q i)^2 ≤ 1
  have monoE {f g : α → ℝ} (h : ∀ x, f x ≤ g x) : E f ≤ E g :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hw x)
  have addE (f g : α → ℝ) :
      E (fun x => f x + g x) = E f + E g := by
    simp only [E, mul_add, Finset.sum_add_distrib]
  have scaleE (c : ℝ) (f : α → ℝ) :
      E (fun x => c * f x) = c * E f := by
    dsimp only [E]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have sumE (f : ι → α → ℝ) :
      E (fun x => ∑ i, f i x) = ∑ i, E (f i) := by
    dsimp only [E]
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  have inv (i : ι) (f : α → ℝ) : E (fun x => f (e i x)) = E f := by
    calc
      _ = ∑ x, w (e i x) * f (e i x) := by simp only [E, he]
      _ = _ := (e i).sum_comp (fun x => w x * f x)
  have qnonneg (i : ι) : 0 ≤ q i := by
    dsimp only [q, E]
    apply Finset.sum_nonneg
    intro x _
    exact mul_nonneg (hw x) (by split_ifs <;> norm_num)

  let σ (z : ℝ) : ℝ := if 0 < z then 1 else if z < 0 then -1 else 0
  let B (i : ι) (x : α) := σ (Y i x)
  let F (x : α) := thresholdSign (∑ j, Y j x)
  have negσ (z : ℝ) : σ (-z) = -σ z := by
    dsimp only [σ]
    split_ifs <;> linarith
  have parts (i : ι) (x : α) : (∑ j, Y j x) = R i x + Y i x := by
    dsimp only [R]
    exact (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
  have stay (i : ι) (x : α) : R i (e i x) = R i x := by
    apply Finset.sum_congr rfl
    intro j hj
    exact hfix i j (Finset.mem_erase.mp hj).1 x
  have pairBound (u z : ℝ) :
      2 * (if |u| < |z| then (1 : ℝ) else 0) ≤
        σ z * thresholdSign (u+z) + (-σ z) * thresholdSign (u-z) := by
    rcases lt_trichotomy z 0 with hz | rfl | hz
    · rw [abs_of_neg hz, show σ z = -1 by simp [σ, hz, not_lt.mpr hz.le]]
      by_cases hu : |u| < -z
      · obtain ⟨hl, hr⟩ := abs_lt.mp hu
        have ha : ¬ 0 ≤ u+z := by linarith
        have hb : 0 ≤ u-z := by linarith
        norm_num [hu, thresholdSign, ha, hb]
      · rw [if_neg hu]
        unfold thresholdSign
        split_ifs <;> linarith
    · simp [σ, not_lt.mpr (abs_nonneg u)]
    · rw [abs_of_pos hz, show σ z = 1 by simp [σ, hz]]
      by_cases hu : |u| < z
      · obtain ⟨hl, hr⟩ := abs_lt.mp hu
        have ha : 0 ≤ u+z := by linarith
        have hb : ¬ 0 ≤ u-z := by linarith
        norm_num [hu, thresholdSign, ha, hb]
      · rw [if_neg hu]
        unfold thresholdSign
        split_ifs <;> linarith
  have corr (i : ι) : q i ≤ E (fun x => B i x * F x) := by
    let K (x : α) := B i x * F x
    have hp (x : α) :
        2 * (if |R i x| < |Y i x| then (1 : ℝ) else 0) ≤ K x + K (e i x) := by
      simpa only [K, B, F, parts i x, parts i (e i x), stay i x, hneg, negσ,
        sub_eq_add_neg] using pairBound (R i x) (Y i x)
    have hm : E (fun x => 2 * (if |R i x| < |Y i x| then (1 : ℝ) else 0)) ≤
        E (fun x => K x + K (e i x)) := monoE hp
    rw [scaleE, addE K (fun x => K (e i x)), inv i K] at hm
    change 2 * q i ≤ E K + E K at hm
    change q i ≤ E K
    linarith only [hm]

  have orth (i j : ι) (hji : j ≠ i) : E (fun x => B i x * B j x) = 0 := by
    have h := inv i (fun x => B i x * B j x)
    have hb (x : α) : B i (e i x) = -B i x := by simp only [B, hneg, negσ]
    have hj (x : α) : B j (e i x) = B j x := by simp only [B, hfix i j hji]
    simp only [hb, hj, neg_mul, E, mul_neg, Finset.sum_neg_distrib] at h
    dsimp only [E]
    linarith only [h]
  have diag (i : ι) : E (fun x => B i x * B i x) ≤ 1 := by
    calc
      _ ≤ E (fun _ => (1 : ℝ)) := by
        apply monoE
        intro x
        dsimp only [B, σ]
        split_ifs <;> norm_num
      _ = 1 := by simpa only [E, mul_one] using h1

  let L (x : α) := ∑ i, q i * B i x
  have dot (g : α → ℝ) : E (fun x => g x * L x) =
      ∑ i, q i * E (fun x => B i x * g x) := by
    have expand (x : α) : g x * L x = ∑ i, q i * (B i x * g x) := by
      dsimp only [L]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    simp only [expand]
    rw [sumE (fun i x => q i * (B i x * g x))]
    simp only [scaleE]
  have coeff (i : ι) : E (fun x => B i x * L x) ≤ q i := by
    rw [dot (B i), Finset.sum_eq_single i]
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left (diag i) (qnonneg i)
    · intro j _ hj
      rw [orth j i (Ne.symm hj), mul_zero]
    · simp
  have normL : E (fun x => L x * L x) ≤ ∑ i, (q i)^2 := by
    rw [dot L]
    apply Finset.sum_le_sum
    intro i _
    simpa only [pow_two] using mul_le_mul_of_nonneg_left (coeff i) (qnonneg i)
  have large : (∑ i, (q i)^2) ≤ E (fun x => F x * L x) := by
    rw [dot F]
    apply Finset.sum_le_sum
    intro i _
    simpa only [pow_two] using mul_le_mul_of_nonneg_left (corr i) (qnonneg i)
  have f2 (x : α) : F x * F x = 1 := by
    dsimp only [F, thresholdSign]
    split_ifs <;> norm_num
  have cost : 2 * E (fun x => F x * L x) ≤ 1 + E (fun x => L x * L x) := by
    calc
      _ = E (fun x => 2 * (F x * L x)) := (scaleE 2 _).symm
      _ ≤ E (fun x => 1 + L x * L x) := by
        apply monoE
        intro x
        nlinarith only [sq_nonneg (F x - L x), f2 x]
      _ = _ := by simp only [E, mul_add, mul_one, Finset.sum_add_distrib, h1]
  linarith only [large, cost, normL]
```

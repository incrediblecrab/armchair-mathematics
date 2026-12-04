```lean
open scoped BigOperators

theorem bd_squarefree_shell (L : ℕ)
    (hbad : (((Finset.Icc 1 (12*L)).filter (fun n => ¬ Squarefree n)).card : ℝ)
      ≤ (12*L : ℕ) * (2/3 : ℝ)) :
    2*L ≤ ((Finset.Ioc (2*L) (12*L)).filter Squarefree).card := by
  classical
  let T := Finset.Icc 1 (12*L)
  let A := Finset.Icc 1 (2*L)
  let B := T.filter (fun n => ¬ Squarefree n)
  let G := (Finset.Ioc (2*L) (12*L)).filter Squarefree
  have hsub : T ⊆ (A ∪ B) ∪ G := by
    intro n hn
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
    by_cases h : n ≤ 2*L
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hl,h⟩))
    · by_cases hs : Squarefree n
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr ⟨lt_of_not_ge h,hu⟩,hs⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hn,hs⟩))
  have hT : T.card = 12*L := by simp [T, Nat.card_Icc]
  have hA : A.card = 2*L := by simp [A, Nat.card_Icc]
  have hB : B.card ≤ 8*L := by
    change (B.card : ℝ) ≤ _ at hbad
    push_cast at hbad
    exact_mod_cast (show (B.card : ℝ) ≤ 8*(L:ℝ) by linarith only [hbad])
  have h₁ := Finset.card_le_card hsub
  have h₂ := Finset.card_union_le (A ∪ B) G
  have h₃ := Finset.card_union_le A B
  change 2*L ≤ G.card
  omega

theorem bd_bernoulli_lower {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (k : ℕ) :
    1 - (k:ℝ)*u ≤ (1-u)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hu1))
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg u)]

theorem bd_shell_weight_lower {L k n : ℕ} (hL : 0 < L)
    (hk : k ≤ 2*L^2) (hn : 2*L ≤ n) (hn' : n ≤ 12*L) :
    1/(288*(L:ℝ)^2) ≤ (1 - 1/(n:ℝ)^2)^k / (n:ℝ)^2 := by
  have hLp : 0 < (L:ℝ) := by exact_mod_cast hL
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hnp : 0 < (n:ℝ) := by linarith
  have hns : 0 < (n:ℝ)^2 := pow_pos hnp 2
  have hl : 2*(L:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hh : (n:ℝ) ≤ 12*(L:ℝ) := by exact_mod_cast hn'
  have hk' : (k:ℝ) ≤ 2*(L:ℝ)^2 := by exact_mod_cast hk
  have hfrac : (k:ℝ) * (1/(n:ℝ)^2) ≤ 1/2 := by
    rw [mul_one_div, div_le_iff₀ hns]
    nlinarith only [hk', pow_le_pow_left₀ (show 0 ≤ 2*(L:ℝ) by positivity) hl 2]
  have hpow := bd_bernoulli_lower (u := 1/(n:ℝ)^2) (by positivity)
    ((div_le_one hns).2 (one_le_pow₀ hn1)) k
  calc
    _ = (1/2)/(12*(L:ℝ))^2 := by field_simp [hLp.ne'] <;> ring
    _ ≤ (1/2)/(n:ℝ)^2 := div_le_div_of_nonneg_left (by norm_num) hns
      (pow_le_pow_left₀ hnp.le hh 2)
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [hfrac,hpow]) hns.le

theorem bd_unsigned_shell_energy (L : ℕ) (hL : 0 < L)
    (hbad : (((Finset.Icc 1 (12*L)).filter (fun n => ¬ Squarefree n)).card : ℝ)
      ≤ (12*L : ℕ) * (2/3 : ℝ)) :
    (1:ℝ)/20736 ≤ ∑ j ∈ Finset.range (L^2),
      (∑ n ∈ (Finset.Ioc (2*L) (12*L)).filter Squarefree,
        (1 - 1/(n:ℝ)^2)^(L^2+j) / (n:ℝ)^2)^2 := by
  classical
  let G := (Finset.Ioc (2*L) (12*L)).filter Squarefree
  have hLp : 0 < (L:ℝ) := by exact_mod_cast hL
  have hc : 2*(L:ℝ) ≤ (G.card:ℝ) := by exact_mod_cast bd_squarefree_shell L hbad
  have hrow (j : ℕ) (hj : j ∈ Finset.range (L^2)) :
      1/(144*(L:ℝ)) ≤ ∑ n ∈ G, (1 - 1/(n:ℝ)^2)^(L^2+j) / (n:ℝ)^2 := by
    calc
      _ = (2*(L:ℝ))*(1/(288*(L:ℝ)^2)) := by field_simp [hLp.ne'] <;> ring
      _ ≤ (G.card:ℝ)*(1/(288*(L:ℝ)^2)) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      _ = ∑ _n ∈ G, 1/(288*(L:ℝ)^2) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro n hn
        obtain ⟨hlo,hhi⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
        exact bd_shell_weight_lower hL (by have := Finset.mem_range.mp hj; omega) hlo.le hhi
  calc
    _ = (L:ℝ)^2*(1/(144*(L:ℝ)))^2 := by field_simp [hLp.ne'] <;> ring
    _ = ∑ _j ∈ Finset.range (L^2), (1/(144*(L:ℝ)))^2 := by simp
    _ ≤ _ := Finset.sum_le_sum (fun j hj => pow_le_pow_left₀ (by positivity) (hrow j hj) 2)
```

```lean
def flatFilter (s : ℝ) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, (1 - (1 - s) ^ (i + 1))

theorem flatFilter_scale_cap (k n : ℕ) (hn : k + 1 ≤ n) :
    let a := ((k : ℝ) + 1)⁻¹
    0 ≤ flatFilter (a ^ 2) n ∧ flatFilter (a ^ 2) n ≤ a ^ (k + 1) := by
  let a := ((k : ℝ) + 1)⁻¹
  change 0 ≤ flatFilter (a ^ 2) n ∧ flatFilter (a ^ 2) n ≤ a ^ (k + 1)
  have hk : 0 < (k : ℝ) + 1 := by positivity
  have ha : 0 < a := inv_pos.mpr hk
  have ha1 : a ≤ 1 := by
    dsimp [a]
    rw [inv_eq_one_div, div_le_iff₀ hk, one_mul]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hr : 0 ≤ 1 - a ^ 2 := by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha1)]
  have hr1 : 1 - a ^ 2 ≤ 1 := by nlinarith [sq_nonneg a]
  have hpos (i : ℕ) : 0 ≤ 1 - (1 - a ^ 2) ^ i :=
    sub_nonneg.mpr (pow_le_one₀ hr hr1)
  have bern (i : ℕ) : 1 - (1 - a ^ 2) ^ i ≤ (i : ℝ) * a ^ 2 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, Nat.cast_succ]
      nlinarith [mul_nonneg (hpos i) (sq_nonneg a)]
  have hfirst : flatFilter (a ^ 2) (k + 1) ≤ a ^ (k + 1) := by
    unfold flatFilter
    calc
      _ ≤ ∏ _i ∈ Finset.range (k + 1), a := by
        apply Finset.prod_le_prod
        · intro i _; exact hpos _
        · intro i hi
          have hij : i + 1 ≤ k + 1 := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
          have hij' : ((i + 1 : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hij
          calc
            _ ≤ ((i + 1 : ℕ) : ℝ) * a ^ 2 := bern _
            _ ≤ ((k : ℝ) + 1) * a ^ 2 := mul_le_mul_of_nonneg_right hij' (sq_nonneg a)
            _ = a := by dsimp [a]; field_simp [hk.ne']
      _ = _ := by simp
  have dec (i : ℕ) : flatFilter (a ^ 2) (i + 1) ≤ flatFilter (a ^ 2) i := by
    unfold flatFilter
    rw [Finset.prod_range_succ]
    exact mul_le_of_le_one_right (Finset.prod_nonneg fun j _ => hpos _)
      (sub_le_self _ (pow_nonneg hr _))
  exact ⟨Finset.prod_nonneg (fun i _ => hpos _), ((antitone_nat_of_succ_le dec) hn).trans hfirst⟩

theorem flatFilter_tail (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) (n m : ℕ) :
    let r := 1 - s
    0 ≤ flatFilter s n - flatFilter s (n + m) ∧
    (flatFilter s n - flatFilter s (n + m)) * s ≤
      flatFilter s n * (r ^ (n + 1) - r ^ (n + m + 1)) := by
  let r := 1 - s
  have hr : 0 ≤ r := sub_nonneg.mpr hs'
  have hr' : r ≤ 1 := sub_le_self _ hs
  have hF (i : ℕ) : 0 ≤ flatFilter s i :=
    Finset.prod_nonneg fun j _ => sub_nonneg.mpr (pow_le_one₀ hr hr')
  have step (i : ℕ) : flatFilter s (i + 1) = flatFilter s i * (1 - r ^ (i + 1)) :=
    Finset.prod_range_succ ..
  have dec := antitone_nat_of_succ_le (fun i => (step i).le.trans
    (mul_le_of_le_one_right (hF i) (sub_le_self _ (pow_nonneg hr _))))
  change 0 ≤ flatFilter s n - flatFilter s (n + m) ∧ _
  refine ⟨sub_nonneg.mpr (dec (Nat.le_add_right n m)), ?_⟩
  change (flatFilter s n - flatFilter s (n + m)) * s ≤
    flatFilter s n * (r ^ (n + 1) - r ^ (n + m + 1))
  induction m with
  | zero => simp
  | succ m ih =>
    have h := mul_le_mul_of_nonneg_right (dec (Nat.le_add_right n m))
      (mul_nonneg (pow_nonneg hr (n + m + 1)) hs)
    rw [show n + m.succ = (n + m) + 1 by omega, step (n + m), pow_succ r (n + m + 1)]
    have hid : r ^ (n + m + 1) * r = r ^ (n + m + 1) * (1 - s) := rfl
    rw [hid]
    linarith only [ih, h]
```

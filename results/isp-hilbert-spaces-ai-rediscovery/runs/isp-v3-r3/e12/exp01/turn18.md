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
  have step (i : ℕ) : flatFilter (a ^ 2) (i + 1) =
      flatFilter (a ^ 2) i * (1 - (1 - a ^ 2) ^ (i + 1)) := Finset.prod_range_succ ..
  have hF (i : ℕ) : 0 ≤ flatFilter (a ^ 2) i :=
    Finset.prod_nonneg fun j _ => hpos _
  have small (i : ℕ) : i ≤ k + 1 → flatFilter (a ^ 2) i ≤ a ^ i := by
    induction i with
    | zero => intro _; simp [flatFilter]
    | succ i ih =>
      intro hi
      have hij : ((i + 1 : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hi
      have hf : 1 - (1 - a ^ 2) ^ (i + 1) ≤ a := calc
        _ ≤ ((i + 1 : ℕ) : ℝ) * a ^ 2 := bern _
        _ ≤ ((k : ℝ) + 1) * a ^ 2 := mul_le_mul_of_nonneg_right hij (sq_nonneg a)
        _ = a := by dsimp [a]; field_simp [hk.ne']
      rw [step, pow_succ]
      exact mul_le_mul (ih (by omega)) hf (hpos _) (pow_nonneg ha.le _)
  have dec := antitone_nat_of_succ_le (fun i => (step i).le.trans
    (mul_le_of_le_one_right (hF i) (sub_le_self _ (pow_nonneg hr _))))
  exact ⟨hF _, (dec hn).trans (small _ le_rfl)⟩

theorem flatFilter_uniform_tail (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (n m : ℕ) (hn : 2 ≤ n) :
    0 ≤ flatFilter s n - flatFilter s (n + m) ∧
    flatFilter s n - flatFilter s (n + m) ≤ 2 / ((n : ℝ) + 2) := by
  let r := 1 - s
  have hr : 0 ≤ r := sub_nonneg.mpr hs'
  have hr' : r ≤ 1 := sub_le_self _ hs
  have hF (i : ℕ) : 0 ≤ flatFilter s i :=
    Finset.prod_nonneg fun j _ => sub_nonneg.mpr (pow_le_one₀ hr hr')
  have step (i : ℕ) : flatFilter s (i + 1) = flatFilter s i * (1 - r ^ (i + 1)) :=
    Finset.prod_range_succ ..
  have dec := antitone_nat_of_succ_le (fun i => (step i).le.trans
    (mul_le_of_le_one_right (hF i) (sub_le_self _ (pow_nonneg hr _))))
  refine ⟨sub_nonneg.mpr (dec (Nat.le_add_right n m)), ?_⟩
  have htel (j : ℕ) : (flatFilter s n - flatFilter s (n + j)) * s ≤
      flatFilter s n * (r ^ (n + 1) - r ^ (n + j + 1)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := mul_le_mul_of_nonneg_right (dec (Nat.le_add_right n j))
        (mul_nonneg (pow_nonneg hr (n + j + 1)) hs)
      rw [show n + j.succ = (n + j) + 1 by omega, step (n + j), pow_succ r (n + j + 1)]
      have hid : r ^ (n + j + 1) * r = r ^ (n + j + 1) * (1 - s) := rfl
      rw [hid]
      linarith only [ih, h]
  have htwo : flatFilter s n ≤ 2 * s ^ 2 := by
    apply (dec hn).trans
    norm_num [flatFilter, Finset.prod_range_succ]
    <;> nlinarith [mul_nonneg hs (sq_nonneg s)]
  have h1 : (flatFilter s n - flatFilter s (n + m)) * s ≤
      2 * s ^ 2 * r ^ (n + 1) := calc
    _ ≤ _ := htel m
    _ ≤ flatFilter s n * r ^ (n + 1) :=
      mul_le_mul_of_nonneg_left (sub_le_self _ (pow_nonneg hr _)) (hF _)
    _ ≤ _ := mul_le_mul_of_nonneg_right htwo (pow_nonneg hr _)
  have hgeo (j : ℕ) : ((j : ℝ) + 1) * s * r ^ j + r ^ (j + 1) ≤ 1 := by
    induction j with
    | zero => simp [r]
    | succ j ih =>
      rw [Nat.cast_succ, pow_succ r (j + 1), pow_succ r j]
      change ((j : ℝ) + 1 + 1) * s * (r ^ j * (1 - s)) +
        r ^ j * (1 - s) * (1 - s) ≤ 1
      rw [pow_succ] at ih
      change ((j : ℝ) + 1) * s * r ^ j + r ^ j * (1 - s) ≤ 1 at ih
      nlinarith [mul_nonneg (show 0 ≤ (j : ℝ) + 1 by positivity)
        (mul_nonneg (sq_nonneg s) (pow_nonneg hr j))]
  rcases hs.eq_or_lt with hz | hp
  · have hh : flatFilter s n ≤ 0 := by simpa [← hz] using htwo
    exact (sub_le_sub_of_le_of_le hh (hF _)).trans (by positivity)
  · have h2 : flatFilter s n - flatFilter s (n + m) ≤ 2 * s * r ^ (n + 1) := by
      apply le_of_mul_le_mul_right (a := s) _ hp
      nlinarith only [h1]
    apply h2.trans
    apply (le_div_iff₀ (by positivity : 0 < (n : ℝ) + 2)).mpr
    have hg := hgeo (n + 1)
    push_cast at hg
    nlinarith [pow_nonneg hr (n + 1 + 1)]
```

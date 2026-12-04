```lean
noncomputable def lrPeak (s : ℝ) : (n : ℕ) → Cube n → ℝ
  | 0, _ => 0
  | n+1, x => max 0 (s * cubeCoord x 0 + lrPeak s n (fun i => x i.succ))

noncomputable def lrPrefixSum {n : ℕ} (x : Cube n) (k : ℕ) : ℝ :=
  ∑ i : Fin n, if i.val < k then cubeCoord x i else 0

theorem lrPeak_nonneg (s : ℝ) (n : ℕ) (x : Cube n) : 0 ≤ lrPeak s n x := by
  cases n with
  | zero => rfl
  | succ n => exact le_max_left _ _

theorem lrPrefixSum_le_peak (s : ℝ) (n : ℕ) (x : Cube n) (k : ℕ) :
    s * lrPrefixSum x k ≤ lrPeak s n x := by
  induction n generalizing k with
  | zero => simp [lrPrefixSum, lrPeak]
  | succ n ih =>
    cases k with
    | zero => simpa [lrPrefixSum] using lrPeak_nonneg s (n+1) x
    | succ k =>
      have he : lrPrefixSum x (k+1) =
          cubeCoord x 0 + lrPrefixSum (fun i : Fin n => x i.succ) k := by
        simp [lrPrefixSum, Fin.sum_univ_succ, cubeCoord]
      rw [he, mul_add]
      exact (add_le_add le_rfl (ih (fun i => x i.succ) k)).trans (le_max_right _ _)

theorem lrPrefixScore_abs {n : ℕ} (x : Cube n) (k : ℕ) :
    |2 * lrPrefixSum x k - lrPrefixSum x n| ≤
      2 * (lrPeak 1 n x + lrPeak (-1) n x) := by
  have hp := lrPrefixSum_le_peak 1 n x k
  have hm := lrPrefixSum_le_peak (-1) n x k
  have tp := lrPrefixSum_le_peak 1 n x n
  have tm := lrPrefixSum_le_peak (-1) n x n
  have h₁ := lrPeak_nonneg 1 n x
  have h₂ := lrPeak_nonneg (-1) n x
  apply abs_le.mpr
  constructor <;> linarith

theorem lrSum_cons (n : ℕ) (F : Cube (n+1) → ℝ) :
    (∑ x : Cube (n+1), F x) =
      ∑ y : Cube n, (F (Fin.cons true y) + F (Fin.cons false y)) := by
  rw [← (blockSplitCube n).sum_comp F, Fintype.sum_prod_type, Fintype.sum_bool,
    Finset.sum_add_distrib]
  change ((∑ y : Cube n, F (Fin.cons _ y)) + ∑ y : Cube n, F (Fin.cons _ y)) = _
  ac_rfl

theorem lrPeak_sq_mass (s : ℝ) (hs : s^2 = 1) (n : ℕ) :
    (∑ x : Cube n, (lrPeak s n x)^2) ≤ (2 : ℝ)^n * n := by
  have clip (t : ℝ) : (max 0 t)^2 ≤ t^2 := by
    rcases le_total 0 t with h | h
    · rw [max_eq_right h]
    · simpa only [max_eq_left h, zero_pow (by decide : 2 ≠ 0)] using sq_nonneg t
  induction n with
  | zero => simp [lrPeak]
  | succ n ih =>
    rw [lrSum_cons]
    calc
      _ ≤ ∑ y : Cube n, (2 * ((lrPeak s n y)^2 + 1)) := by
        apply Finset.sum_le_sum
        intro y _
        simp only [lrPeak, cubeCoord, Fin.cons_zero, Fin.cons_succ, if_true,
          Bool.false_eq_true, if_false, mul_one, mul_neg_one]
        nlinarith only [clip (s + lrPeak s n y), clip (-s + lrPeak s n y), hs]
      _ = 2 * ((∑ y : Cube n, (lrPeak s n y)^2) + (2 : ℝ)^n) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        simp [Cube, Fintype.card_pi]
      _ ≤ _ := by
        rw [pow_succ, Nat.cast_succ]
        linarith only [ih]

theorem lrPeak_mass (s : ℝ) (hs : s^2 = 1) (n : ℕ) :
    (∑ x : Cube n, lrPeak s n x) ≤ (2 : ℝ)^n * Real.sqrt n := by
  by_cases hn : n = 0
  · subst n
    simp [lrPeak]
  have hr : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hn)
  have he := Real.sq_sqrt (show (0 : ℝ) ≤ n by positivity)
  have total : (2 * Real.sqrt n) * (∑ x : Cube n, lrPeak s n x) ≤
      (∑ x : Cube n, (lrPeak s n x)^2) + (2 : ℝ)^n * n := by
    calc
      _ ≤ ∑ x : Cube n, ((lrPeak s n x)^2 + (n : ℝ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro x _
        nlinarith only [sq_nonneg (lrPeak s n x - Real.sqrt n), he]
      _ = _ := by simp [Finset.sum_add_distrib, Cube, Fintype.card_pi]
  apply (mul_le_mul_iff_of_pos_left (show 0 < 2 * Real.sqrt (n : ℝ) by positivity)).mp
  calc
    _ ≤ (2 : ℝ)^n * n + 2^n * n := total.trans (add_le_add (lrPeak_sq_mass s hs n) le_rfl)
    _ = 2 * (2 : ℝ)^n * (Real.sqrt n)^2 := by rw [he]; ring
    _ = _ := by ring

theorem lr_prefix_envelope {n : ℕ} {α : Type*} (A : Cube n → α → ℝ)
    (e : Cube n ≃ Cube n)
    (h : ∀ x t, ∃ k : ℕ, A x t = 2 * lrPrefixSum (e x) k - lrPrefixSum (e x) n) :
    ∃ U : Cube n → ℝ, (∀ x t, |A x t| ≤ U x) ∧
      (∑ x : Cube n, U x) ≤ 4 * ((2 : ℝ)^n * Real.sqrt n) := by
  let B (z : Cube n) := 2 * (lrPeak 1 n z + lrPeak (-1) n z)
  refine ⟨fun x => B (e x), ?_, ?_⟩
  · intro x t
    obtain ⟨k, hk⟩ := h x t
    rw [hk]
    exact lrPrefixScore_abs (e x) k
  · change (∑ x : Cube n, B (e x)) ≤ _
    rw [Equiv.sum_comp e B]
    dsimp only [B]
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    linarith only [lrPeak_mass 1 (by norm_num) n, lrPeak_mass (-1) (by norm_num) n]

#check Tuple.sort
#check Tuple.monotone_sort
```

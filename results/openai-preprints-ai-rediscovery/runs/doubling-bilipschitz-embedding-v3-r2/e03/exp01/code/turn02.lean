import Mathlib

namespace Problem

abbrev RealL2 := lp (fun _ : ℕ => ℝ) 2

def DoublingAtMost (S : Set RealL2) (bound : ℕ) : Prop :=
  ∀ x : S, ∀ r : ℝ, 0 < r →
    ∃ centers : Finset S, centers.card ≤ bound ∧
      ∀ y : S, dist y x < r → ∃ c ∈ centers, dist y c < r / 2

def IsDoubling (S : Set RealL2) : Prop :=
  ∃ bound : ℕ, DoublingAtMost S bound

def AdmitsBiLipschitzEmbedding (S : Set RealL2) (k : ℕ) : Prop :=
  ∃ f : S → EuclideanSpace ℝ (Fin k),
    ∃ a : ℝ, 0 < a ∧ ∃ D : ℝ, 1 ≤ D ∧
      ∀ x y : S, a * dist x y ≤ dist (f x) (f y) ∧
        dist (f x) (f y) ≤ D * a * dist x y

def P : Prop :=
  ∀ S : Set RealL2, IsDoubling S → ∃ k : ℕ, AdmitsBiLipschitzEmbedding S k


-- from e01/library/l01
theorem loop_tail_budget (a b : ℕ → ℝ) (n : ℕ) :
    (∀ i < n, 2 * a i + b (i + 1) ≤ b i) →
    2 * (∑ i ∈ Finset.range n, a i) + b n ≤ b 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro h
    have prev := ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n)))
    have last := h n (Nat.lt_succ_self n)
    rw [Finset.sum_range_succ]
    linarith

-- from e01/library/l02
theorem loop_first_split_budget (h u v t s z w : ℝ)
    (split : u + h ≤ v ∨ (u = v ∧
      ((t - u) + (s - u) ≤ |w - z| ∨
       (u + h - t) + (u + h - s) ≤ |w - z|))) :
    min (t - u) (u + h - t) + min (s - v) (v + h - s) ≤
      max |s - t| |w - z| := by
  rcases split with gap | ⟨huv, hs⟩
  · calc
      _ ≤ (u + h - t) + (s - v) :=
        add_le_add (min_le_right _ _) (min_le_left _ _)
      _ ≤ s - t := by linarith
      _ ≤ |s - t| := le_abs_self _
      _ ≤ _ := le_max_left _ _
  · subst v
    refine le_trans ?_ (le_max_right _ _)
    rcases hs with hs | hs
    · exact (add_le_add (min_le_left _ _) (min_le_left _ _)).trans hs
    · exact (add_le_add (min_le_right _ _) (min_le_right _ _)).trans hs

-- from e01/library/l03
theorem loop_planar_comparison {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (v e : E) (w z : F) (hv : ‖w‖ = ‖v‖)
    (horth : ‖v + e‖ ^ 2 = ‖v‖ ^ 2 + ‖e‖ ^ 2)
    (he : 2 * ‖e‖ ≤ ‖v‖) (hz : 2 * ‖z‖ ≤ ‖w‖) :
    ‖v + e‖ ^ 2 ≤ 5 * ‖w + z‖ ^ 2 ∧
      4 * ‖w + z‖ ^ 2 ≤ 9 * ‖v + e‖ ^ 2 := by
  have lower : ‖w‖ ≤ ‖w + z‖ + ‖z‖ := by
    simpa using norm_sub_le (w + z) z
  have upper := norm_add_le w z
  have hlow : ‖v‖ ≤ 2 * ‖w + z‖ := by linarith only [hv, hz, lower]
  have hupp : 2 * ‖w + z‖ ≤ 3 * ‖v‖ := by linarith only [hv, hz, upper]
  have he2 := mul_self_le_mul_self (by positivity : 0 ≤ 2 * ‖e‖) he
  have hl2 := mul_self_le_mul_self (norm_nonneg v) hlow
  have hu2 := mul_self_le_mul_self (by positivity : 0 ≤ 2 * ‖w + z‖) hupp
  constructor
  · nlinarith only [horth, he2, hl2]
  · nlinarith only [horth, hu2, sq_nonneg ‖e‖]

theorem chord_backtrack_budget_iff
    (p : ℕ → ℝ) (hp : Monotone p) (n : ℕ) (used : Finset ℕ)
    (c : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    (∃ f : ℕ → ℝ,
      (∀ i j : ℕ, i ≤ j → |f j - f i| ≤ p j - p i) ∧
      (∀ i ∈ used, c * (p (i + 1) - p i) ≤ f (i + 1) - f i) ∧
      c * (p n - p 0) ≤ f 0 - f n) ↔
    (1 + c) * (∑ i ∈ Finset.range n,
      if i ∈ used then p (i + 1) - p i else 0) ≤
      (1 - c) * (p n - p 0) := by
  let q (j : ℕ) : ℝ := ∑ i ∈ Finset.range j,
    if i ∈ used then p (i + 1) - p i else 0
  let F (j : ℕ) : ℝ := (1 + c) * q j - (p j - p 0)
  have hzero : F 0 = 0 := by simp [F, q]
  have slope (i : ℕ) : F (i + 1) - F i =
      if i ∈ used then c * (p (i + 1) - p i) else -(p (i + 1) - p i) := by
    have hq : q (i + 1) = q i + (if i ∈ used then p (i + 1) - p i else 0) := by
      simp only [q, Finset.sum_range_succ]
    dsimp only [F]
    rw [hq]
    by_cases hi : i ∈ used <;> simp [hi] <;> ring
  constructor
  · rintro ⟨f, hf, hused, hback⟩
    have minimal (i : ℕ) : F (i + 1) - F i ≤ f (i + 1) - f i := by
      rw [slope]
      by_cases hi : i ∈ used
      · simpa only [if_pos hi] using hused i hi
      · simpa only [if_neg hi] using
          (abs_le.mp (hf i (i + 1) (Nat.le_succ i))).1
    have hm : Monotone (fun i : ℕ => f i - F i) := by
      apply monotone_nat_of_le_succ
      intro i
      change f i - F i ≤ f (i + 1) - F (i + 1)
      linarith only [minimal i]
    have hn : f 0 - F 0 ≤ f n - F n := hm (Nat.zero_le n)
    rw [hzero] at hn
    change f 0 - 0 ≤ f n - ((1 + c) * q n - (p n - p 0)) at hn
    change (1 + c) * q n ≤ (1 - c) * (p n - p 0)
    nlinarith only [hn, hback]
  · intro hbudget
    change (1 + c) * q n ≤ (1 - c) * (p n - p 0) at hbudget
    refine ⟨F, ?_, ?_, ?_⟩
    · have localBound (i : ℕ) : |F (i + 1) - F i| ≤ p (i + 1) - p i := by
        have hd : 0 ≤ p (i + 1) - p i := sub_nonneg.mpr (hp (Nat.le_succ i))
        rw [slope]
        by_cases hi : i ∈ used
        · rw [if_pos hi, abs_of_nonneg (mul_nonneg hc hd)]
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hc1 hd
        · simp only [if_neg hi, abs_neg, abs_of_nonneg hd, le_refl]
      have hplus : Monotone (fun i : ℕ => p i + F i) := by
        apply monotone_nat_of_le_succ
        intro i
        change p i + F i ≤ p (i + 1) + F (i + 1)
        linarith only [(abs_le.mp (localBound i)).1]
      have hminus : Monotone (fun i : ℕ => p i - F i) := by
        apply monotone_nat_of_le_succ
        intro i
        change p i - F i ≤ p (i + 1) - F (i + 1)
        linarith only [(abs_le.mp (localBound i)).2]
      intro i j hij
      have ha : p i + F i ≤ p j + F j := hplus hij
      have hb : p i - F i ≤ p j - F j := hminus hij
      exact abs_le.mpr ⟨by linarith only [ha], by linarith only [hb]⟩
    · intro i hi
      simp only [slope, if_pos hi, le_refl]
    · rw [hzero]
      change c * (p n - p 0) ≤ 0 - ((1 + c) * q n - (p n - p 0))
      nlinarith only [hbudget]

theorem chord_unit_backtrack_iff
    (n : ℕ) (used : Finset ℕ) (hu : used ⊆ Finset.range n)
    (c : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    (∃ f : ℕ → ℝ,
      (∀ i j : ℕ, i ≤ j → |f j - f i| ≤ (j : ℝ) - (i : ℝ)) ∧
      (∀ i ∈ used, c ≤ f (i + 1) - f i) ∧
      c * (n : ℝ) ≤ f 0 - f n) ↔
    (1 + c) * (used.card : ℝ) ≤ (1 - c) * (n : ℝ) := by
  have step (i : ℕ) : ((i + 1 : ℕ) : ℝ) - (i : ℝ) = 1 := by
    push_cast <;> ring
  have hsum : (∑ i ∈ Finset.range n, if i ∈ used then (1 : ℝ) else 0) =
      (used.card : ℝ) := by
    calc
      _ = ∑ i ∈ used, (if i ∈ used then (1 : ℝ) else 0) :=
        (Finset.sum_subset hu (by intro i _ hi; simp [hi])).symm
      _ = ∑ _i ∈ used, (1 : ℝ) :=
        Finset.sum_congr rfl (by intro i hi; simp [hi])
      _ = _ := by simp
  simpa only [step, mul_one, Nat.cast_zero, sub_zero, hsum] using
    (chord_backtrack_budget_iff (fun i : ℕ => (i : ℝ))
      (by intro i j hij; exact_mod_cast hij) n used c hc hc1)

-- With the backward chord present, any k forward unit chords are feasible,
-- but any k+1 are infeasible. Without the backward chord, f(i) = i works.
theorem chord_grid_threshold (k : ℕ) (used : Finset ℕ)
    (hu : used ⊆ Finset.range (2 * k)) :
    (∃ f : ℕ → ℝ,
      (∀ i j : ℕ, i ≤ j → |f j - f i| ≤ (j : ℝ) - (i : ℝ)) ∧
      (∀ i ∈ used, 1 / 3 ≤ f (i + 1) - f i) ∧
      1 / 3 * ((2 * k : ℕ) : ℝ) ≤ f 0 - f (2 * k)) ↔
    used.card ≤ k := by
  rw [chord_unit_backtrack_iff (2 * k) used hu (1 / 3) (by norm_num) (by norm_num)]
  push_cast
  constructor
  · intro h
    have h' : (used.card : ℝ) ≤ (k : ℝ) := by linarith only [h]
    exact_mod_cast h'
  · intro h
    have h' : (used.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast h
    linarith only [h']



end Problem

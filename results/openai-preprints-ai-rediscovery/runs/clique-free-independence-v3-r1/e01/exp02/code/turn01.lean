import Mathlib

namespace Problem

noncomputable def averageDegree {V : Type} [Fintype V] (G : SimpleGraph V) : ℝ := by
  classical
  exact 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)

def P : Prop :=
  ∀ r : ℕ, ∃ c : ℝ, 0 < c ∧
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      G.CliqueFree r → 2 ≤ averageDegree G →
        c * (Fintype.card V : ℝ) * Real.log (averageDegree G) / averageDegree G ≤
          (G.indepNum : ℝ)


private theorem occupancy_count_bound {ι : Type*} (s : Finset ι) (k : ι → ℕ)
    (m : ℕ) (hs : s.Nonempty)
    (hbig : (2 : ℝ) ^ m ≤ (s.card : ℝ) ^ 2)
    (hmass : (∑ i ∈ s, (1 / 4 : ℝ) ^ k i) ≤ (5 / 4 : ℝ) ^ m) :
    (m : ℝ) * s.card ≤ 12 * ∑ i ∈ s, (k i : ℝ) := by
  classical
  let Z : ℝ := s.card
  let W : ℝ := (5 / 4 : ℝ) ^ m
  let w : ι → ℝ := fun i => (4 : ℝ)⁻¹ ^ k i
  have hZ : 0 < Z := by
    dsimp [Z]
    exact_mod_cast Finset.card_pos.mpr hs
  have hW : 0 < W := by dsimp [W]; positivity
  have hw (i : ι) : 0 < w i := by dsimp [w]; positivity
  have hpoint (i : ι) :
      Real.log Z - (k i : ℝ) * Real.log 4 - Real.log W ≤
        (Z / W) * w i - 1 := by
    have hh := Real.log_le_sub_one_of_pos (mul_pos (div_pos hZ hW) (hw i))
    have hwl : Real.log (w i) = -((k i : ℝ) * Real.log 4) := by
      simp only [w, Real.log_pow, Real.log_inv, mul_neg]
    rw [Real.log_mul (div_pos hZ hW).ne' (hw i).ne',
      Real.log_div hZ.ne' hW.ne', hwl] at hh
    linarith
  have hsum :
      Z * Real.log Z - (∑ i ∈ s, (k i : ℝ)) * Real.log 4 - Z * Real.log W ≤
        (Z / W) * (∑ i ∈ s, w i) - Z := by
    simpa only [Z, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one, Finset.mul_sum, Finset.sum_mul] using
        (Finset.sum_le_sum (s := s) (fun i _ => hpoint i))
  have hmass' : (∑ i ∈ s, w i) ≤ W := by
    simpa only [W, w, one_div] using hmass
  have hratio : (Z / W) * (∑ i ∈ s, w i) ≤ Z := calc
    _ ≤ (Z / W) * W := mul_le_mul_of_nonneg_left hmass' (div_pos hZ hW).le
    _ = Z := div_mul_cancel₀ _ hW.ne'
  have hlogZ : (m : ℝ) * Real.log 2 ≤ 2 * Real.log Z := by
    simpa [Z, Real.log_pow] using
      (Real.log_le_log (show 0 < (2 : ℝ) ^ m by positivity) hbig)
  have h3 : 3 * Real.log (5 / 4 : ℝ) ≤ Real.log 2 := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      (Real.log_le_log (by norm_num : 0 < (5 / 4 : ℝ) ^ 3)
        (by norm_num : (5 / 4 : ℝ) ^ 3 ≤ 2))
  have h4 : Real.log 4 = 2 * Real.log 2 := calc
    _ = Real.log ((2 : ℝ) ^ 2) := by norm_num
    _ = _ := by rw [Real.log_pow]; norm_num
  have hlogW : Real.log W = (m : ℝ) * Real.log (5 / 4 : ℝ) := Real.log_pow _ _
  rw [h4, hlogW] at hsum
  have hkey : ((m : ℝ) * Z) * Real.log 2 ≤
      (12 * ∑ i ∈ s, (k i : ℝ)) * Real.log 2 := by
    have h2 := mul_le_mul_of_nonneg_left hlogZ hZ.le
    have hc := mul_le_mul_of_nonneg_left h3 (show 0 ≤ Z * (m : ℝ) by positivity)
    nlinarith only [h2, hc, hsum, hratio]
  by_contra! hn
  exact (not_lt_of_ge hkey)
    (mul_lt_mul_of_pos_right hn (Real.log_pos (by norm_num : (1 : ℝ) < 2)))

theorem occupancy_large_cube {V : Type*} [DecidableEq V] (S A : Finset V)
    (F : Finset (Finset V)) (hA : S.card ≤ 2 * A.card)
    (hl : A.powerset ⊆ F) (hu : F ⊆ S.powerset) :
    (S.card : ℝ) * F.card ≤ 12 * ∑ t ∈ F, (t.card : ℝ) := by
  classical
  apply occupancy_count_bound F (fun t => t.card) S.card
  · exact ⟨∅, hl (Finset.mem_powerset.mpr (Finset.empty_subset _))⟩
  · have hcard : 2 ^ A.card ≤ F.card := by
      simpa only [Finset.card_powerset] using Finset.card_le_card hl
    have hb : (2 : ℕ) ^ S.card ≤ F.card ^ 2 := calc
      _ ≤ 2 ^ (2 * A.card) := by gcongr <;> first | exact hA | decide
      _ = (2 ^ A.card) ^ 2 := by rw [← pow_mul, Nat.mul_comm A.card 2]
      _ ≤ _ := by gcongr
    exact_mod_cast hb
  · have hgen : (∑ t ∈ S.powerset, (1 / 4 : ℝ) ^ t.card) =
        ((1 / 4 : ℝ) + 1) ^ S.card := by
      first
      | simpa [add_comm] using (Finset.prod_add_one (fun _ : V => (1 / 4 : ℝ)) S).symm
      | simpa [add_comm] using (Finset.prod_one_add (fun _ : V => (1 / 4 : ℝ)) S).symm
      | simpa [add_comm] using (Finset.prod_add (fun _ : V => (1 / 4 : ℝ))
          (fun _ : V => (1 : ℝ)) S).symm
      | simpa [add_comm] using (Finset.prod_add S (fun _ : V => (1 / 4 : ℝ))
          (fun _ : V => (1 : ℝ))).symm
    calc
      _ ≤ ∑ t ∈ S.powerset, (1 / 4 : ℝ) ^ t.card :=
        Finset.sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => by positivity)
      _ = (5 / 4 : ℝ) ^ S.card := by rw [hgen]; norm_num



end Problem

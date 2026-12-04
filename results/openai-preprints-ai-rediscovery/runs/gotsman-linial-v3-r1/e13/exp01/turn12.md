```lean
-- Keep an upper cutoff as well as a lower cutoff on permutation jumps.
-- This lets dyLeafWindow control the surviving fair switches without
-- needing a Littlewood-Offord estimate for arbitrarily large weights.
theorem dyTreeBandMass {α : Type*} [Fintype α] (p Y : α → ℝ) (V : ℝ)
    (hV : 0 < V) (hp : ∑ i, p i = 1) (hp0 : ∀ i, 0 ≤ p i)
    (hmean : ∑ i, p i * Y i = V) (hfour : ∑ i, p i * (Y i)^2 ≤ 81*V^2) :
    1 ≤ 648 * ∑ i, if V/4 ≤ Y i ∧ Y i ≤ 324*V then p i else 0 := by
  classical
  let G (i : α) := V/4 ≤ Y i ∧ Y i ≤ 324*V
  let mass := ∑ i, if G i then p i else 0
  have one (i : α) : (324*V)*Y i ≤
      81*V^2 + (Y i)^2 + (if G i then (324*V)^2 else 0) := by
    by_cases h : G i
    · rw [if_pos h]
      have ht := mul_le_mul_of_nonneg_left h.2 (show 0 ≤ 324*V by positivity)
      nlinarith only [ht, sq_nonneg V, sq_nonneg (Y i)]
    · rw [if_neg h]
      by_cases hl : Y i < V/4
      · have ht := mul_le_mul_of_nonneg_left hl.le (show 0 ≤ 324*V by positivity)
        nlinarith only [ht, sq_nonneg (Y i)]
      · have hh : 324*V < Y i := lt_of_not_ge (fun hu => h ⟨le_of_not_gt hl, hu⟩)
        have ht := mul_nonneg (show 0 ≤ Y i by linarith) (sub_nonneg.mpr hh.le)
        nlinarith only [ht, sq_nonneg V]
  have hs : (324*V)*(∑ i, p i * Y i) ≤
      (81*V^2)*(∑ i, p i) + (∑ i, p i*(Y i)^2) + (324*V)^2*mass := by
    simp only [mass, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have ht := mul_le_mul_of_nonneg_left (one i) (hp0 i)
    by_cases h : G i <;> simp only [h, if_true, if_false] at ht ⊢ <;> linarith only [ht]
  rw [hp, hmean] at hs
  change 1 ≤ 648*mass
  apply (mul_le_mul_iff_of_pos_right (show 0 < 162*V^2 by positivity)).mp
  nlinarith only [hs, hfour]

-- With jumps J apart, fine windows of radius J/4 cannot overlap.
-- Thus a whole run of K consecutive windows costs one coarse window.
theorem dyTreeWindowPacking {α : Type*} [Fintype α] (p v : α → ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (t J : ℝ) (hJ : 0 < J) (K : ℕ) :
    (∑ j ∈ Finset.range K, ∑ x, if |v x - (t + (j : ℝ)*J)| ≤ J/4 then p x else 0) ≤
      ∑ x, if |v x - t| ≤ (K : ℝ)*J then p x else 0 := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  let hit (j : ℕ) := |v x - (t + (j : ℝ)*J)| ≤ J/4
  have sep {a b : ℕ} (hab : a < b) (ha : hit a) (hb : hit b) : False := by
    have hg : (a : ℝ)+1 ≤ (b : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hab
    obtain ⟨hal, hau⟩ := abs_le.mp ha
    obtain ⟨hbl, hbu⟩ := abs_le.mp hb
    linarith only [mul_le_mul_of_nonneg_right hg hJ.le, hau, hbl, hJ]
  by_cases hx : ∃ j ∈ Finset.range K, hit j
  · obtain ⟨a, ha, hit_a⟩ := hx
    have hg : (a : ℝ)+1 ≤ (K : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp ha)
    have hinside : |v x-t| ≤ (K : ℝ)*J := by
      obtain ⟨hl, hu⟩ := abs_le.mp hit_a
      have hgap := mul_le_mul_of_nonneg_right hg hJ.le
      have haz : 0 ≤ (a : ℝ)*J := by positivity
      apply abs_le.mpr
      constructor <;> linarith only [hgap, haz, hl, hu, hJ]
    rw [Finset.sum_eq_single_of_mem a ha, if_pos hit_a, if_pos hinside]
    intro b _ hba
    apply if_neg
    intro hit_b
    rcases lt_or_gt_of_ne hba with h | h
    · exact sep h hit_b hit_a
    · exact sep h hit_a hit_b
  · rw [Finset.sum_eq_zero (fun j hj => if_neg (fun h => hx ⟨j, hj, h⟩))]
    split_ifs <;> first | exact hp0 x | exact le_rfl
```

```lean
namespace SlabTrace

-- For vertically thin chain components the charts can take just two values,
-- 0 and r. In that case the *last* nonzero scale controls the sum: there
-- is no need to identify the last scale with the detecting scale.
theorem four_binary_sum (r f : ℕ → ℝ) (hr : ∀ i, 0 < r i)
    (step : ∀ i, r (i+1) = 4*r i) (d : ℝ) (hd : 0 ≤ d)
    (binary : ∀ i, f i = 0 ∨ |f i| = r i)
    (quiet : ∀ i, d < r i → f i = 0) (n : ℕ) :
    |∑ i ∈ Finset.range n, f i| ≤ 4*d/3 ∧
      ∀ m < n, f m ≠ 0 → 2*r m/3 ≤ |∑ i ∈ Finset.range n, f i| := by
  let S (j : ℕ) := ∑ i ∈ Finset.range j, f i
  have ss (j : ℕ) : S (j+1) = S j + f j := Finset.sum_range_succ ..
  have leR (j : ℕ) : |f j| ≤ r j := by
    rcases binary j with h | h
    · simpa only [h, abs_zero] using (hr j).le
    · exact h.le
  have pref (j : ℕ) : |S j| ≤ r j / 3 := by
    induction j with
    | zero => simpa [S] using (div_nonneg (hr 0).le (by norm_num : (0:ℝ) ≤ 3))
    | succ j ih =>
      rw [ss, step]
      exact (abs_add_le ..).trans (by linarith only [ih, leR j])
  have mono : Monotone r := monotone_nat_of_le_succ (fun i => by
    rw [step]
    linarith only [hr i])
  change |S n| ≤ 4*d/3 ∧ ∀ m < n, f m ≠ 0 → 2*r m/3 ≤ |S n|
  induction n with
  | zero =>
    simp [S]
    linarith
  | succ n ih =>
    by_cases h : f n = 0
    · rw [ss, h, add_zero]
      refine ⟨ih.1, ?_⟩
      intro m hm hm'
      apply ih.2 m _ hm'
      by_contra! hle
      exact hm' ((show m = n by omega) ▸ h)
    · have hsize := (binary n).resolve_left h
      have hnd : r n ≤ d := le_of_not_gt (fun z => h (quiet n z))
      have U := abs_add_le (S n) (f n)
      have L := abs_add_le (S n + f n) (-(S n))
      rw [abs_neg, show S n + f n + -(S n) = f n by ring] at L
      rw [ss]
      refine ⟨by linarith only [U, pref n, hsize, hnd], ?_⟩
      intro m hm _
      have hmn := mono (show m ≤ n by omega)
      linarith only [L, pref n, hsize, hmn]

theorem four_find_band (r : ℕ → ℝ) (step : ∀ i, r (i+1) = 4*r i)
    (d : ℝ) (lo : 2*r 0 ≤ d) (n : ℕ) (hi : d < 2*r n) :
    ∃ m < n, 2*r m ≤ d ∧ d < 8*r m := by
  induction n with
  | zero => linarith
  | succ n ih =>
    by_cases h : d < 2*r n
    · obtain ⟨m, hm, hband⟩ := ih h
      exact ⟨m, by omega, hband⟩
    · rw [step] at hi
      exact ⟨n, by omega, le_of_not_gt h, by linarith⟩

-- The only one-scale coloring requirements: the coloring is constant on
-- short source edges, and separates the vertex-dominated pairs in its band.
theorem four_binary_chart {X : Type*} [PseudoMetricSpace X] {K : ℕ}
    (t : X → ℝ) (ht : ∀ x y, |t x - t y| ≤ dist x y)
    (r : ℕ → ℝ) (hr : ∀ i, 0 < r i) (step : ∀ i, r (i+1) = 4*r i)
    (n : ℕ) (window : ∀ x y, 0 < dist x y →
      2*r 0 ≤ dist x y ∧ dist x y < 2*r n)
    (c : ℕ → X → Fin K)
    (quiet : ∀ i x y, dist x y < r i → c i x = c i y)
    (detect : ∀ i < n, ∀ x y, 2*r i ≤ dist x y → dist x y < 8*r i →
      |t x - t y| < dist x y/2 → c i x ≠ c i y) :
    ∃ F : Option (Fin K) → X → ℝ,
      (∀ j x y, |F j x - F j y| ≤ 4*dist x y/3) ∧
      ∀ x y, ∃ j, dist x y/12 ≤ |F j x - F j y| := by
  classical
  let bump (a : Fin K) (i : ℕ) (x : X) := if c i x = a then r i else 0
  let G (a : Fin K) (x : X) := ∑ i ∈ Finset.range n, bump a i x
  have cert (a : Fin K) (x y : X) :
      |G a x - G a y| ≤ 4*dist x y/3 ∧
      ∀ m < n, bump a m x - bump a m y ≠ 0 → 2*r m/3 ≤ |G a x - G a y| := by
    simp only [G, ← Finset.sum_sub_distrib]
    apply four_binary_sum r _ hr step _ dist_nonneg
    · intro i
      by_cases hx : c i x = a <;> by_cases hy : c i y = a <;>
        simp [bump, hx, hy, abs_of_pos (hr i)]
    · intro i hi
      simp [bump, quiet i x y hi]
  let F (j : Option (Fin K)) : X → ℝ := j.elim t G
  refine ⟨F, ?_, ?_⟩
  · intro j x y
    cases j with
    | none =>
      change |t x - t y| ≤ _
      linarith only [ht x y, dist_nonneg (x := x) (y := y)]
    | some a => exact (cert a x y).1
  · intro x y
    by_cases h : |t x - t y| < dist x y/2
    · have hd : 0 < dist x y := by linarith only [abs_nonneg (t x - t y), h]
      obtain ⟨hl, hu⟩ := window x y hd
      obtain ⟨m, hm, L, U⟩ := four_find_band r step _ hl n hu
      have diff := detect m hm x y L U h
      let a := c m x
      have sig : bump a m x - bump a m y ≠ 0 := by
        simp [bump, a, Ne.symm diff, ne_of_gt (hr m)]
      exact ⟨some a, (show dist x y/12 ≤ 2*r m/3 by linarith).trans
        ((cert a x y).2 m hm sig)⟩
    · refine ⟨none, ?_⟩
      change dist x y/12 ≤ |t x - t y|
      linarith only [le_of_not_gt h, dist_nonneg (x := x) (y := y)]

end SlabTrace
```

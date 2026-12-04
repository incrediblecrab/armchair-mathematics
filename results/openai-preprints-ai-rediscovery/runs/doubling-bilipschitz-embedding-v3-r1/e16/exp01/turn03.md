```lean
namespace SlabTrace

theorem stride_detection (r f : ℕ → ℝ) (m n : ℕ) (hm : m < n)
    (hr : ∀ i, 0 < r i) (step : ∀ i, r (i+1) = 256 * r i)
    (osc : ∀ i, |f i| ≤ r i)
    (coarse : ∀ i, m < i → |f i| ≤ 4 * (r m)^2 / r i)
    (signal : r m / 8 ≤ |f m|) :
    r m / 16 ≤ |∑ i ∈ Finset.range n, f i| := by
  let S (j : ℕ) := ∑ i ∈ Finset.range j, f i
  have ss (j : ℕ) : S (j+1) = S j + f j := Finset.sum_range_succ ..
  have pref (j : ℕ) : |S j| ≤ r j / 128 := by
    induction j with
    | zero =>
      simpa [S] using (div_nonneg (hr 0).le (by norm_num : (0 : ℝ) ≤ 128))
    | succ j ih =>
      rw [ss, step]
      exact (abs_add_le ..).trans (by linarith only [ih, osc j, (hr j).le])
  let B := 4 * (r m)^2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have tail (j : ℕ) :
      |S (m+1+j) - S (m+1)| + 2 * (B / r (m+1+j)) ≤ 2 * (B / r (m+1)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      let i := m+1+j
      change |S (i+1) - S (m+1)| + 2 * (B / r (i+1)) ≤ _
      change |S i - S (m+1)| + 2 * (B / r i) ≤ _ at ih
      have A : |S (i+1) - S (m+1)| ≤ |S i - S (m+1)| + |f i| := by
        rw [ss, show S i + f i - S (m+1) = (S i - S (m+1)) + f i by ring]
        exact abs_add_le ..
      have K : 256 * (B / r (i+1)) = B / r i := by
        rw [step]
        field_simp [ne_of_gt (hr i)] <;> ring
      have F : |f i| ≤ B / r i := coarse i (by dsimp [i]; omega)
      have N := div_nonneg hB (hr (i+1)).le
      linarith only [A, K, F, N, ih]
  have T := tail (n - (m+1))
  rw [show m+1+(n-(m+1)) = n by omega] at T
  have K : B / r (m+1) = r m / 64 := by
    rw [step]
    dsimp [B]
    field_simp [ne_of_gt (hr m)] <;> ring
  have U := abs_add_le (S n) (-(S n - S (m+1)))
  rw [abs_neg, show S n + -(S n - S (m+1)) = S (m+1) by ring] at U
  have V := abs_add_le (S (m+1)) (-S m)
  rw [abs_neg, show S (m+1) + -S m = f m by rw [ss]; ring] at V
  change r m / 16 ≤ |S n|
  linarith only [U, V, T, K, div_nonneg hB (hr n).le, pref m, signal, (hr m).le]

-- A time-connected trace that crosses T supplies an actual sample near T.
theorem crossing_witness {X : Type*} (E : X → X → Prop) (t : X → ℝ)
    (r T : ℝ) (hr : 0 < r) (jump : ∀ x y, E x y → |t x - t y| < r)
    {a b : X} (path : Relation.ReflTransGen E a b) (ha : t a ≤ T) :
    T ≤ t b → ∃ z, Relation.ReflTransGen E a z ∧ |t z - T| < r := by
  induction path with
  | refl =>
    intro h
    exact ⟨a, .refl, by simpa [le_antisymm ha h] using hr⟩
  | @tail c d path edge ih =>
    intro hd
    by_cases hc : T ≤ t c
    · exact ih hc
    · obtain ⟨L, U⟩ := abs_lt.mp (jump c d edge)
      exact ⟨d, path.tail edge, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

-- For a separated family of vertical patches, all later-ending conflicting
-- traces can be counted at the endpoint of the trace being colored.
theorem endpoint_pack {S : Set RealL2} {b : ℕ} (hb : DoublingAtMost S b)
    {V I : Type*} [PseudoMetricSpace V] (v : S → V) (t : S → ℝ)
    (ht : ∀ x y, |t x - t y| ≤ dist x y)
    (hv : ∀ x y, dist (v x) (v y) ≤ dist x y)
    (hsum : ∀ x y, dist x y ≤ |t x - t y| + dist (v x) (v y))
    (x : S) (A : Finset I) (w : I → S) (r s : ℝ) (hs : 0 < s) (n : ℕ)
    (hn : 6*r < (2:ℝ)^n*s)
    (timeNear : ∀ i ∈ A, |t (w i) - t x| ≤ 3*r)
    (vertNear : ∀ i ∈ A, dist (v (w i)) (v x) ≤ 3*r)
    (apart : ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
      2*s ≤ |t (w i) - t (w j)| ∨ 2*s ≤ dist (v (w i)) (v (w j))) :
    A.card ≤ b^n := by
  apply prism_pack_labels hb w s hs n x A
  · intro i hi
    linarith only [hsum (w i) x, timeNear i hi, vertNear i hi, hn]
  · intro i hi j hj hij
    rcases apart i hi j hj hij with h | h
    · exact h.trans (ht ..)
    · exact h.trans (hv ..)

end SlabTrace
```

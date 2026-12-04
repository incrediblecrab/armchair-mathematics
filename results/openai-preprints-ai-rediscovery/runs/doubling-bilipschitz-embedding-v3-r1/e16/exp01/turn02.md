```lean
namespace SlabTrace

def Near (t u : X → ℝ) (r : ℝ) (x y : X) : Prop :=
  0 < u x ∧ 0 < u y ∧ |t x - t y| < r

noncomputable def gate (t u : X → ℝ) (r : ℝ) (seed x : X) : ℝ := by
  classical
  exact if Relation.ReflTransGen (Near t u r) seed x then u x else 0

theorem gate_bounds (t u : X → ℝ) (r : ℝ) (seed x : X) (hx : 0 ≤ u x) :
    0 ≤ gate t u r seed x ∧ gate t u r seed x ≤ u x := by
  classical
  unfold gate
  split_ifs <;> simp [hx]

theorem gate_short (t u : X → ℝ) (r : ℝ) (seed x y : X)
    (hx : 0 ≤ u x) (hy : 0 ≤ u y) (ht : |t x - t y| < r) :
    |gate t u r seed x - gate t u r seed y| ≤ |u x - u y| := by
  classical
  obtain ⟨lx, ux⟩ := gate_bounds t u r seed x hx
  obtain ⟨ly, uy⟩ := gate_bounds t u r seed y hy
  by_cases px : 0 < u x
  · by_cases py : 0 < u y
    · have hxy : Near t u r x y := ⟨px, py, ht⟩
      have hyx : Near t u r y x := ⟨py, px, by rwa [abs_sub_comm]⟩
      have eqc : Relation.ReflTransGen (Near t u r) seed x ↔
          Relation.ReflTransGen (Near t u r) seed y :=
        ⟨fun h => h.tail hxy, fun h => h.tail hyx⟩
      by_cases h : Relation.ReflTransGen (Near t u r) seed x
      · simp [gate, h, eqc.mp h]
      · have hn : ¬ Relation.ReflTransGen (Near t u r) seed y :=
          fun h' => h (eqc.mpr h')
        simp [gate, h, hn]
    · have zy : u y = 0 := le_antisymm (le_of_not_gt py) hy
      have gy : gate t u r seed y = 0 := le_antisymm (uy.trans zy.le) ly
      simpa only [zy, gy, sub_zero, abs_of_nonneg lx, abs_of_nonneg hx] using ux
  · have zx : u x = 0 := le_antisymm (le_of_not_gt px) hx
    have gx : gate t u r seed x = 0 := le_antisymm (ux.trans zx.le) lx
    simpa only [zx, gx, zero_sub, abs_neg, abs_of_nonneg ly, abs_of_nonneg hy] using uy

theorem color_max_short {I X : Type*} (F : I → X → ℝ) (winner : X → I)
    (hw : ∀ i x, F i x ≤ F (winner x) x) (x y : X) (B : ℝ)
    (h : ∀ i, |F i x - F i y| ≤ B) :
    |F (winner x) x - F (winner y) y| ≤ B := by
  have hx := (abs_le.mp (h (winner x))).2
  have hy := (abs_le.mp (h (winner y))).1
  exact abs_le.mpr ⟨by linarith [hw (winner y) x], by linarith [hw (winner x) y]⟩

theorem trace_sum_lipschitz {X : Type*} [PseudoMetricSpace X]
    (t : X → ℝ) (ht : ∀ x y, |t x - t y| ≤ dist x y)
    (vSq : X → X → ℝ) (hv : ∀ x y, vSq x y ≤ (dist x y)^2)
    (n : ℕ) (r : ℕ → ℝ) (hr : ∀ i, 0 < r i) (hd : ∀ i, r (i+1) = 2*r i)
    (G : ℕ → X → ℝ) (hG : ∀ i x, 0 ≤ G i x ∧ G i x ≤ r i)
    (short : ∀ i x y, |t x - t y| < r i → |G i x - G i y| ≤ vSq x y / r i) :
    ∀ x y, |(∑ i ∈ Finset.range n, G i x) - (∑ i ∈ Finset.range n, G i y)|
      ≤ 3 * dist x y := by
  have osc (i : ℕ) (x y : X) : |G i x - G i y| ≤ r i := by
    obtain ⟨lx, ux⟩ := hG i x
    obtain ⟨ly, uy⟩ := hG i y
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  apply route_dyadic_scalar_glue n r hr hd G (fun i _ x y => osc i x y)
  intro i _ x y
  by_cases h : |t x - t y| < r i
  · exact (short i x y h).trans (div_le_div_of_nonneg_right (hv x y) (hr i).le)
  · have H := (le_of_not_gt h).trans (ht x y)
    apply (osc i x y).trans
    apply (le_div_iff₀ (hr i)).mpr
    simpa only [pow_two] using mul_self_le_mul_self (hr i).le H

-- In one of eight residue classes, a signal r/8 survives arbitrary signs
-- of all the other increments. The coarse bound uses only d ≤ 2*r.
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
    | zero => simpa [S] using (show 0 ≤ r 0 / 128 by positivity)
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

end SlabTrace
```

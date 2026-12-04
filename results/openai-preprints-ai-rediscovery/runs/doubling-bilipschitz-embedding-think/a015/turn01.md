```lean
/-- First-passage slices of a chart split into one height coordinate `h` and a
remaining chart `z`. Every slice retains the lower bound up to one height step.
The upper bound is averaged over slices and is pair-specific: synchrony is
needed only on the pairs whose expansion is being tested. -/
theorem first_passage_transverse_charts
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (T m : ℕ) (e η a : ℝ) (he : 0 < e)
    (h : X → ℕ → ℝ) (z : X → ℕ → Y) (s : X → ℕ → ℝ)
    (hstart : ∀ x, h x 0 ≤ 0)
    (hend : ∀ x, (m : ℝ) * e ≤ h x T)
    (hstep : ∀ x i, i < T → h x (i+1) ≤ h x i + η)
    (hpath : ∀ x i j, i ≤ j → j ≤ T →
      dist (z x i) (z x j) ≤ s x j - s x i)
    (hlower : ∀ x y i j, i ≤ T → j ≤ T →
      a * dist x y ≤ |h x i - h y j| + dist (z x i) (z y j)) :
    ∃ G : ℕ → X → Y,
      (∀ j < m, ∀ x y, a * dist x y - η ≤ dist (G j x) (G j y)) ∧
      ∀ x y (q : ℕ) (B : ℝ),
        (∀ i ≤ T, |h x i - h y i| ≤ (q : ℝ) * e) →
        (∀ i ≤ T, dist (z x i) (z y i) ≤ B) →
        (∑ j ∈ Finset.range m, dist (G j x) (G j y)) ≤
          (m : ℝ) * B + (q : ℝ) * ((s x T - s x 0) + (s y T - s y 0)) := by
  classical
  let hit (x : X) (j i : ℕ) : Prop :=
    (j < m ∧ ((j : ℝ) + 1) * e ≤ h x i) ∨ i = T
  have existsHit (x : X) (j : ℕ) : ∃ i, hit x j i := ⟨T, Or.inr rfl⟩
  let t (x : X) (j : ℕ) : ℕ := Nat.find (existsHit x j)
  have spec (x : X) (j : ℕ) : hit x j (t x j) := Nat.find_spec (existsHit x j)
  have least (x : X) (j i : ℕ) (hi : hit x j i) : t x j ≤ i :=
    Nat.find_min' (existsHit x j) hi
  have cap (x : X) (j : ℕ) : t x j ≤ T := least x j T (Or.inr rfl)
  have reached (x : X) (j : ℕ) (hj : j < m) :
      ((j : ℝ) + 1) * e ≤ h x (t x j) := by
    rcases spec x j with ⟨_, H⟩ | H
    · exact H
    · rw [H]
      have hj' : (j : ℝ) + 1 ≤ (m : ℝ) := by
        exact_mod_cast (show j + 1 ≤ m from hj)
      exact (mul_le_mul_of_nonneg_right hj' he.le).trans (hend x)
  have overshoot (x : X) (j : ℕ) (hj : j < m) :
      h x (t x j) ≤ ((j : ℝ) + 1) * e + η := by
    cases ht : t x j with
    | zero =>
      have H := reached x j hj
      rw [ht] at H
      have hp : 0 < ((j : ℝ) + 1) * e := by positivity
      linarith only [H, hp, hstart x]
    | succ i =>
      have prev : h x i < ((j : ℝ) + 1) * e := by
        apply lt_of_not_ge
        intro H
        have K := least x j i (Or.inl ⟨hj, H⟩)
        omega
      have K := cap x j
      exact (hstep x i (by omega)).trans (add_le_add_right prev.le η)
  have cross (x y : X) (j q : ℕ) (hj : j < m)
      (hc : ∀ i ≤ T, |h x i - h y i| ≤ (q : ℝ) * e) :
      t x j ≤ t y (j+q) := by
    rcases spec y (j+q) with ⟨_, H⟩ | H
    · refine least x j _ (Or.inl ⟨hj, ?_⟩)
      have C := (abs_le.mp (hc _ (cap y (j+q)))).1
      rw [Nat.cast_add] at H
      linarith only [C, H]
    · rw [H]
      exact cap x j
  have monoS (x : X) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ T) :
      s x i ≤ s x j :=
    sub_nonneg.mp (dist_nonneg.trans (hpath x i j hij hj))
  let u (x : X) (j : ℕ) : ℝ := s x (t x j)
  have bounds (x : X) (j : ℕ) : s x 0 ≤ u x j ∧ u x j ≤ s x T :=
    ⟨monoS x (Nat.zero_le _) (cap x j), monoS x (cap x j) le_rfl⟩
  have advance (x : X) (j q : ℕ) (hj : j < m) : u x j ≤ u x (j+q) := by
    have hc : ∀ i ≤ T, |h x i - h x i| ≤ (q : ℝ) * e := by
      intro i _
      rw [sub_self, abs_zero]
      positivity
    exact monoS x (cross x x j q hj hc) (cap x (j+q))
  have budget (x : X) (q : ℕ) :
      (∑ j ∈ Finset.range m, (u x (j+q) - u x j)) ≤
        (q : ℝ) * (s x T - s x 0) := by
    have tel (k n : ℕ) :
        (∑ j ∈ Finset.range n, (u x (j+(k+1)) - u x (j+k))) =
          u x (n+k) - u x k := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        simp only [Nat.succ_add, Nat.add_succ]
        ring
    induction q with
    | zero => simp
    | succ q ih =>
      have splitSum :
          (∑ j ∈ Finset.range m, (u x (j+(q+1)) - u x j)) =
            (∑ j ∈ Finset.range m, (u x (j+(q+1)) - u x (j+q))) +
            (∑ j ∈ Finset.range m, (u x (j+q) - u x j)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [splitSum, tel, Nat.cast_succ]
      linarith only [ih, (bounds x (m+q)).2, (bounds x q).1]
  refine ⟨fun j x => z x (t x j), ?_, ?_⟩
  · intro j hj x y
    have gap : |h x (t x j) - h y (t y j)| ≤ η := by
      apply abs_le.mpr
      constructor <;> linarith only [reached x j hj, reached y j hj,
        overshoot x j hj, overshoot y j hj]
    linarith only [gap, hlower x y _ _ (cap x j) (cap y j)]
  · intro x y q B hc hb
    have rev (i : ℕ) (hi : i ≤ T) : |h y i - h x i| ≤ (q : ℝ) * e := by
      rw [abs_sub_comm (h y i) (h x i)]
      exact hc i hi
    have each (j : ℕ) (hj : j < m) :
        dist (z x (t x j)) (z y (t y j)) ≤
          B + ((u x (j+q) - u x j) + (u y (j+q) - u y j)) := by
      rcases le_total (t x j) (t y j) with H | H
      · have leg := hpath x _ _ H (cap y j)
        have stop := monoS x (cross y x j q hj rev) (cap x (j+q))
        have inc := advance y j q hj
        have tri := dist_triangle (z x (t x j)) (z x (t y j)) (z y (t y j))
        dsimp only [u] at inc ⊢
        linarith only [leg, stop, inc, tri, hb _ (cap y j)]
      · have leg := hpath y _ _ H (cap x j)
        rw [dist_comm (z y (t y j)) (z y (t x j))] at leg
        have stop := monoS y (cross x y j q hj hc) (cap y (j+q))
        have inc := advance x j q hj
        have tri := dist_triangle (z x (t x j)) (z y (t x j)) (z y (t y j))
        dsimp only [u] at inc ⊢
        linarith only [leg, stop, inc, tri, hb _ (cap x j)]
    calc
      _ ≤ ∑ j ∈ Finset.range m,
          (B + ((u x (j+q) - u x j) + (u y (j+q) - u y j))) :=
        Finset.sum_le_sum fun j hj => each j (Finset.mem_range.mp hj)
      _ = (m : ℝ) * B +
          ((∑ j ∈ Finset.range m, (u x (j+q) - u x j)) +
           (∑ j ∈ Finset.range m, (u y (j+q) - u y j))) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ _ := by linarith only [budget x q, budget y q]
```

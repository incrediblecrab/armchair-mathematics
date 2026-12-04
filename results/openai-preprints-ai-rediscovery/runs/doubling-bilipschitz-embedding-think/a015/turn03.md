```lean
private theorem passage_sparse_level
    {X : Type*} (A : Finset X) (w : X → ℝ) (hw : ∀ x ∈ A, 0 ≤ w x)
    (m : ℕ) (hm : 0 < m) (L V : ℝ) (hL : 0 < L)
    (u : X → ℕ → ℝ) (hu : ∀ x, Monotone (u x))
    (hV : ∀ x, u x m - u x 0 ≤ V) :
    ∃ j < m, ∃ K : Finset X, K ⊆ A ∧
      (m : ℝ) * L * ((∑ x ∈ A, w x) - ∑ x ∈ K, w x) ≤ V * ∑ x ∈ A, w x ∧
      ∀ x ∈ K, ∀ k, j ≤ k → k ≤ m →
        u x k - u x j ≤ L * ((k : ℝ) - (j : ℝ)) := by
  classical
  let bad (x : X) (j : ℕ) : Prop :=
    ∃ k : ℕ, j ≤ k ∧ k ≤ m ∧ L * ((k : ℝ) - (j : ℝ)) < u x k - u x j
  let bill (x : X) (j : ℕ) : ℝ := if bad x j then L else 0
  have maximal (x : X) : (∑ j ∈ Finset.range m, bill x j) ≤ V := by
    let p (j : ℕ) := ∑ i ∈ Finset.range j, bill x i
    have ps (j : ℕ) : p (j+1) = p j + bill x j := by
      simp only [p, Finset.sum_range_succ]
    have slow (j n : ℕ) : p (j+n) - p j ≤ L * (n : ℝ) := by
      induction n with
      | zero => simp
      | succ n ih =>
        have hb : bill x (j+n) ≤ L := by
          by_cases H : bad x (j+n) <;> simp [bill, H, hL.le]
        rw [Nat.add_succ, ps, Nat.cast_succ]
        linarith only [ih, hb]
    have tail (n : ℕ) : ∀ j : ℕ, j+n = m → p m - p j ≤ u x m - u x j := by
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro j hj
        by_cases he : j = m
        · simp [he]
        by_cases H : bad x j
        · obtain ⟨k, hjk, hkm, hk⟩ := H
          have hne : j ≠ k := by
            rintro rfl
            simp at hk
          have R := ih (m-k) (by omega) k (by omega)
          have B := slow j (k-j)
          rw [show j + (k-j) = k by omega, Nat.cast_sub hjk] at B
          linarith only [R, B, hk]
        · have R := ih (m-(j+1)) (by omega) (j+1) (by omega)
          rw [ps, show bill x j = 0 by simp [bill, H], add_zero] at R
          linarith only [R, hu x (Nat.le_succ j)]
    have R := tail m 0 (Nat.zero_add m)
    rw [show p 0 = 0 by simp [p], sub_zero] at R
    exact R.trans (hV x)
  let W := ∑ x ∈ A, w x
  let cost (j : ℕ) := ∑ x ∈ A, w x * bill x j
  have total : (∑ j ∈ Finset.range m, cost j) ≤ V * W := by
    calc
      _ = ∑ x ∈ A, w x * ∑ j ∈ Finset.range m, bill x j := by
        dsimp only [cost]
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ ≤ ∑ x ∈ A, w x * V :=
        Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (maximal x) (hw x hx)
      _ = V * W := by rw [← Finset.sum_mul]; exact mul_comm _ _
  have small : ∃ j ∈ Finset.range m, (m : ℝ) * cost j ≤ V * W := by
    by_contra H
    have big (j : ℕ) (hj : j ∈ Finset.range m) : V * W < (m : ℝ) * cost j :=
      lt_of_not_ge fun h => H ⟨j, hj, h⟩
    have C : (∑ _j ∈ Finset.range m, V * W) <
        ∑ j ∈ Finset.range m, (m : ℝ) * cost j :=
      Finset.sum_lt_sum (fun j hj => (big j hj).le)
        ⟨0, Finset.mem_range.mpr hm, big 0 (Finset.mem_range.mpr hm)⟩
    have C' : (m : ℝ) * (V * W) < (m : ℝ) * (∑ j ∈ Finset.range m, cost j) := calc
      _ = ∑ _j ∈ Finset.range m, V * W := by simp [nsmul_eq_mul]
      _ < _ := C
      _ = _ := (Finset.mul_sum ..).symm
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left total (Nat.cast_nonneg m))) C'
  obtain ⟨j, hj, hc⟩ := small
  let K := A.filter (fun x => ¬bad x j)
  have identity : cost j = L * (W - ∑ x ∈ K, w x) := by
    simp only [cost, W, K, Finset.sum_filter, mul_sub, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases H : bad x j <;> simp [bill, H, mul_comm]
  rw [identity, ← mul_assoc] at hc
  refine ⟨j, Finset.mem_range.mp hj, K, Finset.filter_subset _ _, hc, ?_⟩
  intro x hx k hjk hkm
  have H : ¬bad x j := (Finset.mem_filter.mp hx).2
  exact le_of_not_gt fun h => H ⟨k, hjk, hkm, h⟩

/-- A common height gives a transverse chart on at least half the mass,
with simultaneous bounds on every surviving pair. The unit error is the
vertical mesh in chart units; neither bound depends on the sample size. -/
theorem first_passage_half_mass_chart
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (A : Finset X) (w : X → ℝ) (hw : ∀ x ∈ A, 0 ≤ w x)
    (T m : ℕ) (hm : 0 < m) (D L : ℝ) (hD : 0 ≤ D) (hL : 0 < L)
    (hTL : 2 * (T : ℝ) ≤ (m : ℝ) * L)
    (h : X → ℕ → ℝ) (z : X → ℕ → Y)
    (hstart : ∀ x, h x 0 ≤ 0) (hend : ∀ x, (m : ℝ) ≤ h x T)
    (hstep : ∀ x i, i < T → h x (i+1) ≤ h x i + 1)
    (hz : ∀ x i k, i ≤ k → k ≤ T →
      dist (z x i) (z x k) ≤ (k : ℝ) - (i : ℝ))
    (hsync : ∀ x y i, i ≤ T →
      |h x i - h y i| ≤ D * dist x y ∧ dist (z x i) (z y i) ≤ D * dist x y)
    (hlower : ∀ x y i k, i ≤ T → k ≤ T →
      dist x y ≤ |h x i - h y k| + dist (z x i) (z y k)) :
    ∃ K : Finset X, ∃ G : X → Y, K ⊆ A ∧
      (∑ x ∈ A, w x) ≤ 2 * ∑ x ∈ K, w x ∧
      ∀ x ∈ K, ∀ y ∈ K,
        dist x y - 1 ≤ dist (G x) (G y) ∧
        dist (G x) (G y) ≤ D * dist x y + L * (D * dist x y + 1) := by
  classical
  let hit (x : X) (j i : ℕ) : Prop := (j < m ∧ (j : ℝ) + 1 ≤ h x i) ∨ i = T
  have ex (x : X) (j : ℕ) : ∃ i, hit x j i := ⟨T, Or.inr rfl⟩
  let t (x : X) (j : ℕ) := Nat.find (ex x j)
  have spec (x : X) (j : ℕ) : hit x j (t x j) := Nat.find_spec (ex x j)
  have least (x : X) (j i : ℕ) (H : hit x j i) : t x j ≤ i := Nat.find_min' (ex x j) H
  have cap (x : X) (j : ℕ) : t x j ≤ T := least x j T (Or.inr rfl)
  have flat (x : X) (k : ℕ) (hk : m ≤ k) : t x k = T := by
    rcases spec x k with ⟨H, _⟩ | H
    · omega
    · exact H
  let u (x : X) (j : ℕ) : ℝ := (t x j : ℝ)
  have monoU (x : X) : Monotone (u x) := by
    intro i j hij
    have M : t x i ≤ t x j := by
      rcases spec x j with ⟨hj, H⟩ | H
      · have H' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
        exact least x i _ (Or.inl ⟨lt_of_le_of_lt hij hj, by linarith only [H, H']⟩)
      · rw [H]
        exact cap x i
    dsimp only [u]
    exact_mod_cast M
  have size (x : X) : u x m - u x 0 ≤ (T : ℝ) := by
    have C : (t x m : ℝ) ≤ (T : ℝ) := by exact_mod_cast cap x m
    dsimp only [u]
    linarith only [C, Nat.cast_nonneg (α := ℝ) (t x 0)]
  obtain ⟨j, hj, K, hKA, hmass, growth⟩ :=
    passage_sparse_level A w hw m hm L (T : ℝ) hL u monoU size
  have W0 : 0 ≤ ∑ x ∈ A, w x := Finset.sum_nonneg hw
  have half : (∑ x ∈ A, w x) ≤ 2 * ∑ x ∈ K, w x := by
    by_contra! H
    have pos : 0 < (m : ℝ) * L := mul_pos (by exact_mod_cast hm) hL
    nlinarith only [hmass, mul_le_mul_of_nonneg_right hTL W0,
      mul_pos pos (sub_pos.mpr H)]
  have advance (x : X) (hx : x ∈ K) (q : ℕ) :
      u x (j+q) - u x j ≤ L * (q : ℝ) := by
    let k := min (j+q) m
    have hk : k ≤ j+q := min_le_left .. 
    have E : u x (j+q) = u x k := by
      by_cases H : j+q ≤ m
      · simp [k, min_eq_left H]
      · have H' : m ≤ j+q := by omega
        simp only [k, min_eq_right H', u, flat x _ H', flat x m le_rfl]
    have R := growth x hx k (le_min (by omega) hj.le) (min_le_right ..)
    have H : (k : ℝ) ≤ (j : ℝ) + (q : ℝ) := by exact_mod_cast hk
    rw [E]
    exact R.trans (mul_le_mul_of_nonneg_left (by linarith only [H]) hL.le)
  have reach (x : X) : (j : ℝ) + 1 ≤ h x (t x j) := by
    rcases spec x j with ⟨_, H⟩ | H
    · exact H
    · rw [H]
      have C : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show j+1 ≤ m from hj)
      exact C.trans (hend x)
  have over (x : X) : h x (t x j) ≤ (j : ℝ) + 1 + 1 := by
    cases H : t x j with
    | zero =>
      rw [← H]
      have R := reach x
      rw [H] at R
      linarith only [R, hstart x, Nat.cast_nonneg (α := ℝ) j]
    | succ i =>
      have prev : h x i < (j : ℝ) + 1 := by
        apply lt_of_not_ge
        intro h'
        have ht := least x j i (Or.inl ⟨hj, h'⟩)
        omega
      have C := cap x j
      linarith only [hstep x i (by omega), prev]
  have cross (x y : X) (q : ℕ) (Hq : D * dist x y ≤ (q : ℝ)) :
      t x j ≤ t y (j+q) := by
    rcases spec y (j+q) with ⟨_, H⟩ | H
    · have C := (abs_le.mp (hsync x y _ (cap y (j+q))).1).1
      rw [Nat.cast_add] at H
      exact least x j _ (Or.inl ⟨hj, by linarith only [C, H, Hq]⟩)
    · rw [H]
      exact cap x j
  refine ⟨K, fun x => z x (t x j), hKA, half, ?_⟩
  intro x hx y hy
  constructor
  · have gap : |h x (t x j) - h y (t y j)| ≤ 1 := by
      apply abs_le.mpr
      constructor <;> linarith only [reach x, reach y, over x, over y]
    linarith only [gap, hlower x y _ _ (cap x j) (cap y j)]
  · let q := ⌈D * dist x y⌉₊
    have Hq : D * dist x y ≤ (q : ℝ) := Nat.le_ceil _
    have Hq' : (q : ℝ) ≤ D * dist x y + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg hD dist_nonneg)).le
    have extra := mul_le_mul_of_nonneg_left Hq' hL.le
    rcases le_total (t x j) (t y j) with H | H
    · have R : D * dist y x ≤ (q : ℝ) := by rwa [dist_comm y x]
      have del : (t y j : ℝ) ≤ (t x (j+q) : ℝ) := by exact_mod_cast cross y x q R
      have inc := advance x hx q
      dsimp only [u] at inc
      have tri := dist_triangle (z x (t x j)) (z x (t y j)) (z y (t y j))
      linarith only [hz x _ _ H (cap y j), del, inc, tri,
        (hsync x y _ (cap y j)).2, extra]
    · have del : (t x j : ℝ) ≤ (t y (j+q) : ℝ) := by exact_mod_cast cross x y q Hq
      have inc := advance y hy q
      dsimp only [u] at inc
      have leg := hz y _ _ H (cap x j)
      rw [dist_comm (z y (t y j)) (z y (t x j))] at leg
      have tri := dist_triangle (z x (t x j)) (z y (t x j)) (z y (t y j))
      linarith only [leg, del, inc, tri, (hsync x y _ (cap x j)).2, extra]
```

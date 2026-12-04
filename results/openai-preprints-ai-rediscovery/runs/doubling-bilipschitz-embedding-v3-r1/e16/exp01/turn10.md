```lean
namespace SlabTrace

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

theorem four_binary_chart {X : Type*} [PseudoMetricSpace X] {K : ℕ}
    (t : X → ℝ) (ht : ∀ x y, |t x - t y| ≤ dist x y)
    (r : ℕ → ℝ) (hr : ∀ i, 0 < r i) (step : ∀ i, r (i+1) = 4*r i)
    (n : ℕ) (window : ∀ x y : X, 0 < dist x y →
      2*r 0 ≤ dist x y ∧ dist x y < 2*r n)
    (c : ℕ → X → Fin K)
    (quiet : ∀ i (x y : X), dist x y < r i → c i x = c i y)
    (detect : ∀ i < n, ∀ x y : X, 2*r i ≤ dist x y → dist x y < 8*r i →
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

-- Turn finite scalar detectors into the precise Euclidean target used by P.
theorem detectors_euclidean {S : Set RealL2} {I : Type*} [Fintype I] [Nonempty I]
    (F : I → S → ℝ)
    (upper : ∀ i x y, |F i x - F i y| ≤ 4*dist x y/3)
    (lower : ∀ x y, ∃ i, dist x y/12 ≤ |F i x - F i y|) :
    ∃ f : S → EuclideanSpace ℝ (Fin (Fintype.card I)), ∀ x y,
      dist x y/12 ≤ dist (f x) (f y) ∧
      dist (f x) (f y) ≤ (4*dist x y/3)*Real.sqrt (Fintype.card I) := by
  classical
  let e := Fintype.equivFin I
  let f (x : S) : EuclideanSpace ℝ (Fin (Fintype.card I)) :=
    WithLp.toLp 2 (fun j => F (e.symm j) x)
  refine ⟨f, fun x y => ?_⟩
  let B := 4*dist x y/3
  have B0 : 0 ≤ B := by dsimp [B]; positivity
  have eqd : dist (f x) (f y) =
      Real.sqrt (∑ j : Fin (Fintype.card I), (F (e.symm j) x - F (e.symm j) y)^2) := by
    rw [EuclideanSpace.dist_eq]
    simp [f, Real.dist_eq, sq_abs]
  rw [eqd]
  obtain ⟨i, hi⟩ := lower x y
  constructor
  · refine hi.trans ?_
    rw [← Real.sqrt_sq_eq_abs (F i x - F i y)]
    apply Real.sqrt_le_sqrt
    have H := Finset.single_le_sum (f := fun j : Fin (Fintype.card I) =>
      (F (e.symm j) x - F (e.symm j) y)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ (e i))
    simpa using H
  · have H : (∑ j : Fin (Fintype.card I), (F (e.symm j) x - F (e.symm j) y)^2) ≤
          B^2 * (Fintype.card I : ℝ) := calc
        _ ≤ ∑ _j : Fin (Fintype.card I), B^2 := by
          apply Finset.sum_le_sum
          intro j _
          simpa only [sq_abs] using
            pow_le_pow_left₀ (abs_nonneg _) (upper (e.symm j) x y) 2
        _ = _ := by simp [nsmul_eq_mul, mul_comm]
    exact (Real.sqrt_le_sqrt H).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq B0])

end SlabTrace
```

```lean
open MeasureTheory
open scoped BigOperators

noncomputable def smoothedMob (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius k : ℝ) * (x - k)

noncomputable def smoothedSlope (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℝ)

theorem smoothedMob_cell (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    smoothedMob (n + t) = smoothedMob n + t * smoothedSlope n := by
  have hn : n ≤ ⌊(n : ℝ) + t⌋₊ :=
    (Nat.le_floor_iff (by positivity)).2 (by linarith)
  have he := Finset.sum_subset
    (show Finset.Icc 1 n ⊆ Finset.Icc 1 ⌊(n : ℝ) + t⌋₊ from
      fun _ hk => Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans hn⟩)
    (f := fun k : ℕ => (ArithmeticFunction.moebius k : ℝ) * ((n : ℝ) + t - k))
  have hz : ∀ k ∈ Finset.Icc 1 ⌊(n : ℝ) + t⌋₊, k ∉ Finset.Icc 1 n →
      (ArithmeticFunction.moebius k : ℝ) * ((n : ℝ) + t - k) = 0 := by
    intro k hk hk'
    have h := Finset.mem_Icc.mp hk
    have hl : n + 1 ≤ k := by
      by_contra! hle
      exact hk' (Finset.mem_Icc.mpr ⟨h.1, by omega⟩)
    have hlow : (n : ℝ) + 1 ≤ k := by exact_mod_cast hl
    have hu := (Nat.le_floor_iff (show 0 ≤ (n : ℝ) + t by positivity)).1 h.2
    rw [show (n : ℝ) + t - k = 0 by linarith, mul_zero]
  unfold smoothedMob smoothedSlope
  rw [← he hz, Nat.floor_natCast, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun k _ => by ring)

theorem smoothedMob_shell_four_discrete :
    (∑ n ∈ Finset.Ico (4 : ℕ) 8,
      (3 * smoothedMob n ^ 2 + 3 * smoothedMob n * smoothedSlope n +
        smoothedSlope n ^ 2)) = 127 := by
  simp only [smoothedMob, smoothedSlope, Nat.floor_natCast]
  exact_mod_cast (show
    (∑ n ∈ Finset.Ico (4 : ℕ) 8,
      (3 * (∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.moebius k * ((n : ℤ) - k)) ^ 2 +
       3 * (∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.moebius k * ((n : ℤ) - k)) *
         (∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.moebius k) +
       (∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.moebius k) ^ 2)) = (127 : ℤ) by
    decide +kernel)

theorem smoothedMob_cell_integral (n : ℕ) :
    IntervalIntegrable (fun x => smoothedMob x ^ 2) volume (n : ℝ) ((n : ℝ) + 1) ∧
    3 * (∫ x in (n : ℝ)..((n : ℝ) + 1), smoothedMob x ^ 2) =
      3 * smoothedMob n ^ 2 + 3 * smoothedMob n * smoothedSlope n + smoothedSlope n ^ 2 := by
  let a := smoothedMob n
  let b := smoothedSlope n
  let g (x : ℝ) := (a + (x - n) * b)^2
  let G (x : ℝ) := a^2 * (x - n) + (a*b) * (x - n)^2 + b^2 * (x - n)^3 / 3
  have heq : Set.EqOn (fun x => smoothedMob x ^ 2) g (Set.uIcc (n : ℝ) (n + 1)) := by
    rw [Set.uIcc_of_le (by linarith)]
    intro x hx
    obtain ⟨hx₁, hx₂⟩ := hx
    have h := smoothedMob_cell n (t := x - n) (by linarith) (by linarith)
    rw [show (n : ℝ) + (x - n) = x by ring] at h
    exact congrArg (fun y : ℝ => y^2) h
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hcont : ContinuousOn (fun x => smoothedMob x ^ 2) (Set.uIcc (n : ℝ) (n + 1)) :=
    hg.continuousOn.congr heq
  have hder (x : ℝ) : HasDerivAt G (g x) x := by
    have hd := (hasDerivAt_id x).sub_const (n : ℝ)
    convert (((hd.const_mul (a^2)).add ((hd.pow 2).const_mul (a*b))).add
      (((hd.pow 3).const_mul (b^2)).div_const 3)) using 1 <;> dsimp [G, g] <;> ring
  have hi : (∫ x in (n : ℝ)..((n : ℝ) + 1), g x) = G (n + 1) - G n :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x) (hg.intervalIntegrable ..)
  refine ⟨hcont.intervalIntegrable, ?_⟩
  rw [intervalIntegral.integral_congr heq, hi]
  dsimp only [G, a, b]
  ring

theorem smoothedMob_shell_integral (X : ℕ) :
    3 * (∫ x in (X : ℝ)..(2 * (X : ℝ)), smoothedMob x ^ 2) =
      ∑ n ∈ Finset.Ico X (2 * X),
        (3 * smoothedMob n ^ 2 + 3 * smoothedMob n * smoothedSlope n + smoothedSlope n ^ 2) := by
  let F (x : ℝ) := smoothedMob x ^ 2
  let B (n : ℕ) := 3 * smoothedMob n ^ 2 + 3 * smoothedMob n * smoothedSlope n + smoothedSlope n ^ 2
  have H (k : ℕ) : IntervalIntegrable F volume (X : ℝ) ((X+k : ℕ) : ℝ) ∧
      3 * (∫ x in (X : ℝ)..((X+k : ℕ) : ℝ), F x) = ∑ n ∈ Finset.Ico X (X+k), B n := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := smoothedMob_cell_integral (X+k)
      rw [Nat.add_succ, Nat.cast_succ, Finset.sum_Ico_succ_top (by omega : X ≤ X+k)]
      refine ⟨ih.1.trans h.1, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals ih.1 h.1, mul_add, ih.2]
      exact congrArg (fun z : ℝ => (∑ n ∈ Finset.Ico X (X+k), B n) + z) h.2
  simpa only [two_mul, Nat.cast_add, F, B] using (H X).2

theorem smoothedMob_integral_four :
    3 * (∫ x in (4 : ℝ)..8, smoothedMob x ^ 2) = 127 := by
  exact (smoothedMob_shell_integral 4).trans smoothedMob_shell_four_discrete

theorem smoothedMob_unsigned_obstruction (m : ℕ) (hm : 0 < m) {x : ℝ}
    (hl : 8 * (m : ℝ) ≤ x) (hu : x ≤ 10 * (m : ℝ)) :
    2 * (m : ℝ)^2 ≤ ∑ d ∈ Finset.Icc 2 ⌊x⌋₊, |(d : ℝ) * smoothedMob (x / d)| := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  let S := Finset.Ico (5*m) (6*m)
  have hcard : S.card = m := by dsimp [S]; rw [Nat.card_Ico]; omega
  have bounds (d : ℕ) (hd : d ∈ S) : 5*(m : ℝ) ≤ d ∧ (d : ℝ) < 6*m := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.mp hd
    exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
  have hsub : S ⊆ Finset.Icc 2 ⌊x⌋₊ := by
    intro d hd
    obtain ⟨h₁, h₂⟩ := bounds d hd
    have hnat : 5*m ≤ d := (Finset.mem_Ico.mp hd).1
    exact Finset.mem_Icc.mpr ⟨by omega, (Nat.le_floor_iff (by linarith)).2 (by linarith)⟩
  have hone (u : ℝ) (h₁ : 1 ≤ u) (h₂ : u ≤ 2) : smoothedMob u = u-1 := by
    have h := smoothedMob_cell 1 (t := u-1) (by linarith) (by linarith)
    have ha : smoothedMob 1 = 0 := by norm_num [smoothedMob]
    have hb : smoothedSlope 1 = 1 := by simp [smoothedSlope]
    simpa [ha, hb, show (1 : ℝ) + (u-1) = u by ring] using h
  have term (d : ℕ) (hd : d ∈ S) :
      2 * (m : ℝ) ≤ |(d : ℝ) * smoothedMob (x / d)| := by
    obtain ⟨h₁, h₂⟩ := bounds d hd
    have hd' : 0 < (d : ℝ) := by linarith
    rw [hone _ ((le_div_iff₀ hd').2 (by linarith)) ((div_le_iff₀ hd').2 (by linarith)),
      show (d : ℝ) * (x / d - 1) = x-d by field_simp [hd'.ne']]
    exact (show 2 * (m : ℝ) ≤ x-d by linarith).trans (le_abs_self _)
  calc
    _ = ∑ _d ∈ S, 2 * (m : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
    _ ≤ ∑ d ∈ S, |(d : ℝ) * smoothedMob (x / d)| := Finset.sum_le_sum term
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
```

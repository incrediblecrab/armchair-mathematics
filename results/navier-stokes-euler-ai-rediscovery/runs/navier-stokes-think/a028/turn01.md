```lean
open Filter
open scoped Topology

/-- For the projected mild equation `u = d + B u u`, a right inverse of the
linearization at a trial `w` gives an existence certificate in a closed ball.
The non-strict budget suffices even at `2 * K * R = 1`, where the usual
strict contraction argument does not apply. -/
theorem mild_solution_of_closed_ball_budget
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (B : X →L[ℝ] X →L[ℝ] X) (d w : X) (S : X →L[ℝ] X)
    (hright : ∀ y, S y - B w (S y) - B (S y) w = y)
    {K R : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hop : ∀ x y, ‖S (B x y)‖ ≤ K * ‖x‖ * ‖y‖)
    (hbudget : ‖S (d + B w w - w)‖ + K * R ^ 2 ≤ R) :
    ∃ u : X, u = d + B u u ∧ ‖u - w‖ ≤ R := by
  let r : X := d + B w w - w
  let z : X := S r
  let e : ℕ → X := Nat.rec (0 : X) (fun _ x => z + S (B x x))
  let s : ℕ → ℝ := Nat.rec (0 : ℝ) (fun _ a => ‖z‖ + K * a ^ 2)
  have heb (n : ℕ) : ‖e n‖ ≤ s n := by
    induction n with
    | zero => simp [e, s]
    | succ n ih =>
      change ‖z + S (B (e n) (e n))‖ ≤ ‖z‖ + K * (s n) ^ 2
      calc
        _ ≤ ‖z‖ + ‖S (B (e n) (e n))‖ := norm_add_le _ _
        _ ≤ ‖z‖ + K * ‖e n‖ * ‖e n‖ := add_le_add_left (hop _ _) _
        _ ≤ ‖z‖ + K * (s n) ^ 2 := by
          simpa only [pow_two, mul_assoc] using
            add_le_add_left (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg (e n)) ih 2) hK) ‖z‖
  have hsR (n : ℕ) : s n ≤ R := by
    induction n with
    | zero => exact hR
    | succ n ih =>
      change ‖z‖ + K * (s n) ^ 2 ≤ R
      exact (add_le_add_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ ((norm_nonneg (e n)).trans (heb n)) ih 2) hK) ‖z‖).trans hbudget
  have hdiag (x y : X) :
      ‖S (B x x) - S (B y y)‖ ≤ K * ‖x - y‖ * (‖x‖ + ‖y‖) := by
    have hsplit : S (B x x) - S (B y y) =
        S (B (x - y) x) + S (B y (x - y)) := by
      simp only [map_sub, ContinuousLinearMap.sub_apply] <;> abel
    rw [hsplit]
    calc
      _ ≤ ‖S (B (x - y) x)‖ + ‖S (B y (x - y))‖ := norm_add_le _ _
      _ ≤ K * ‖x - y‖ * ‖x‖ + K * ‖y‖ * ‖x - y‖ := add_le_add (hop _ _) (hop _ _)
      _ = _ := by ring
  -- Scalar Picard increments dominate the vector increments, not just their norms at zero.
  have hinc (i : ℕ) : ∀ j : ℕ, i ≤ j → ‖e j - e i‖ ≤ s j - s i := by
    induction i with
    | zero =>
      intro j _
      change ‖e j - 0‖ ≤ s j - 0
      simpa only [sub_zero] using heb j
    | succ i ih =>
      intro j hij
      cases j with
      | zero => omega
      | succ j =>
        have hji := ih j (Nat.le_of_succ_le_succ hij)
        calc
          ‖e (j + 1) - e (i + 1)‖ =
              ‖S (B (e j) (e j)) - S (B (e i) (e i))‖ := by
            apply congrArg (fun x : X => ‖x‖)
            change z + S (B (e j) (e j)) - (z + S (B (e i) (e i))) = _
            abel
          _ ≤ K * ‖e j - e i‖ * (‖e j‖ + ‖e i‖) := hdiag _ _
          _ ≤ K * (s j - s i) * (s j + s i) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hji hK) (add_le_add (heb j) (heb i))
              (add_nonneg (norm_nonneg _) (norm_nonneg _))
              (mul_nonneg hK ((norm_nonneg (e j - e i)).trans hji))
          _ = s (j + 1) - s (i + 1) := by
            change K * (s j - s i) * (s j + s i) =
              (‖z‖ + K * (s j) ^ 2) - (‖z‖ + K * (s i) ^ 2)
            ring
  have hmon : Monotone s := by
    intro i j hij
    exact sub_nonneg.mp ((norm_nonneg _).trans (hinc i j hij))
  have hdist (i j : ℕ) : dist (e i) (e j) ≤ dist (s i) (s j) := by
    rcases le_total j i with h | h
    · simpa only [dist_eq_norm, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hmon h))]
        using hinc j i h
    · rw [dist_comm (e i) (e j), dist_comm (s i) (s j)]
      simpa only [dist_eq_norm, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hmon h))]
        using hinc i j h
  have hbdd : BddAbove (Set.range s) := by
    refine ⟨R, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hsR n
  have hsc : Tendsto s atTop (𝓝 (⨆ n, s n)) := by
    first
    | exact tendsto_atTop_ciSup hmon hbdd
    | exact tendsto_atTop_ciSup hbdd hmon
  have hce : CauchySeq e := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hsc.cauchySeq ε hε
    refine ⟨N, ?_⟩
    intros
    apply lt_of_le_of_lt (hdist _ _)
    apply hN <;> assumption
  obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete hce
  have hshift : Tendsto (fun n : ℕ => n + 1) atTop atTop :=
    tendsto_atTop.2 fun N => eventually_atTop.2 ⟨N, fun n hn => hn.trans (Nat.le_succ n)⟩
  have hcont : Continuous (fun x : X => z + S (B x x)) := by
    first
    | exact continuous_const.add (S.continuous.comp (B.continuous.clm_apply continuous_id))
    | fun_prop
  have h₁ : Tendsto (fun n : ℕ => e (n + 1)) atTop (𝓝 q) := hq.comp hshift
  have h₂ : Tendsto (fun n : ℕ => e (n + 1)) atTop (𝓝 (z + S (B q q))) :=
    (hcont.tendsto q).comp hq
  have hfix := tendsto_nhds_unique h₁ h₂
  have hqR : ‖q‖ ≤ R :=
    le_of_tendsto hq.norm (Eventually.of_forall fun n => (heb n).trans (hsR n))
  have hSq : S (r + B q q) = q := by
    rw [map_add]
    exact hfix.symm
  have hid := hright (r + B q q)
  rw [hSq] at hid
  refine ⟨w + q, ?_, ?_⟩
  · calc
      w + q = w + (q - B w q - B q w) + B w q + B q w := by abel
      _ = d + B (w + q) (w + q) := by
        rw [hid]
        simp only [r, map_add, ContinuousLinearMap.add_apply] <;> abel
  · simpa only [show w + q - w = q by abel] using hqR
```

```lean
open scoped BigOperators

theorem reciprocal_defect_finite_disk_obstruction
    (c : ℕ → ℝ) (b : ℕ → ℂ) (hc : ∀ k, 0 ≤ c k) (hc0 : c 0 = 1)
    (hinv : ∀ n : ℕ, (∑ j ∈ Finset.range (n + 1), b j * (c (n - j) : ℂ)) =
      if n = 0 then 1 else 0)
    {r : ℝ} (hr : 0 ≤ r)
    (hs : Summable (fun k : ℕ => c k * r ^ k))
    (hd : Summable (fun k : ℕ => (k : ℝ) * (c k * r ^ k)))
    {z : ℂ} (hzr : ‖z‖ ≤ r) (hz : (∑' k : ℕ, (c k : ℂ) * z ^ k) = 0)
    (N : ℕ) :
    (N : ℝ) ≤ (∑' k : ℕ, (k : ℝ) * (c k * r ^ k)) *
      (1 + (∑' k : ℕ, c k * r ^ k) *
        ∑ j ∈ Finset.range N, (‖b j‖ - (b j).re) * r ^ j) := by
  let U (w : ℂ) (k : ℕ) := (c k : ℂ) * w ^ k
  let B (w : ℂ) (j : ℕ) := b j * w ^ j
  let S (w : ℂ) (m : ℕ) := ∑ k ∈ Finset.range m, U w k
  let A (k : ℕ) := c k * r ^ k
  let H (k : ℕ) := (k : ℝ) * A k
  change Summable A at hs
  change Summable H at hd
  have ha (k : ℕ) : 0 ≤ A k := mul_nonneg (hc k) (pow_nonneg hr k)
  have hh (k : ℕ) : 0 ≤ H k := mul_nonneg (Nat.cast_nonneg k) (ha k)
  have hu (k : ℕ) : ‖U z k‖ ≤ A k := by
    simpa [U, A, norm_mul, norm_pow, Real.norm_eq_abs, abs_of_nonneg (hc k)] using
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzr k) (hc k)
  have diag (w : ℂ) (n : ℕ) :
      (∑ j ∈ Finset.range (n + 1), B w j * U w (n - j)) =
        if n = 0 then 1 else 0 := by
    calc
      _ = (∑ j ∈ Finset.range (n + 1), b j * (c (n - j) : ℂ)) * w ^ n := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j hj
        have hj' := Finset.mem_range.mp hj
        calc
          _ = (b j * (c (n - j) : ℂ)) * (w ^ j * w ^ (n - j)) := by
            dsimp [B, U]; ring
          _ = _ := by rw [← pow_add, show j + (n - j) = n by omega]
      _ = _ := by rw [hinv]; by_cases h : n = 0 <;> simp [h]
  have step (a u v : ℕ → ℂ) (h0 : u 0 = 0)
      (hstep : ∀ m, u (m + 1) = u m + v m) (n : ℕ) :
      (∑ j ∈ Finset.range (n + 1), a j * u (n + 1 - j)) =
        (∑ j ∈ Finset.range n, a j * u (n - j)) +
        ∑ j ∈ Finset.range (n + 1), a j * v (n - j) := by
    have he : (∑ j ∈ Finset.range (n + 1), a j * u (n + 1 - j)) =
        ∑ j ∈ Finset.range (n + 1), (a j * u (n - j) + a j * v (n - j)) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [show n + 1 - j = n - j + 1 by omega, hstep, mul_add]
    have hend : (∑ j ∈ Finset.range (n + 1), a j * u (n - j)) =
        ∑ j ∈ Finset.range n, a j * u (n - j) := by
      rw [Finset.sum_range_succ]
      simp [h0]
    rw [he, Finset.sum_add_distrib, hend]
  have acc (w : ℂ) (n : ℕ) := step (B w) (S w) (U w) (by simp [S])
    (fun m => Finset.sum_range_succ (U w) m) n
  have pref (w : ℂ) (n : ℕ) :
      (∑ j ∈ Finset.range (n + 1), B w j * S w (n + 1 - j)) = 1 := by
    induction n with
    | zero => rw [acc w 0, diag w 0] <;> simp
    | succ n ih => rw [acc w (n + 1), ih, diag w (n + 1)] <;> simp
  -- Twice summing the inverse convolution gives N rather than 1.
  let Q (m : ℕ) := ∑ k ∈ Finset.range m, ((m : ℂ) - (k : ℂ)) * U z k
  have qstep (m : ℕ) : Q (m + 1) = Q m + S z (m + 1) := by
    simp only [Q, S, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, Nat.cast_succ]
    have he : (∑ k ∈ Finset.range m, ((m : ℂ) + 1 - (k : ℂ)) * U z k) =
        ∑ k ∈ Finset.range m, (((m : ℂ) - (k : ℂ)) * U z k + U z k) :=
      Finset.sum_congr rfl (fun k _ => by ring)
    rw [he, Finset.sum_add_distrib]
    ring
  have qid (n : ℕ) : (∑ j ∈ Finset.range n, B z j * Q (n - j)) = (n : ℂ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have he : (∑ j ∈ Finset.range (n + 1), B z j * S z (n - j + 1)) = 1 := by
        refine Eq.trans (Finset.sum_congr rfl ?_) (pref z n)
        intro j hj
        have hj' := Finset.mem_range.mp hj
        rw [show n - j + 1 = n + 1 - j by omega]
      rw [step (B z) Q (fun m => S z (m + 1)) (by simp [Q]) qstep n, ih, he]
      push_cast <;> ring
  -- At a zero, Q m is the negative of a sum with weights min m k.
  have su : Summable (U z) := hs.of_norm_bounded hu
  have sz : HasSum (U z) 0 := by
    have e : (∑' k, U z k) = 0 := hz
    rw [← e]
    exact su.hasSum
  have qbound (m : ℕ) : ‖Q m‖ ≤ ∑' k, H k := by
    let g (k : ℕ) := ((min m k : ℕ) : ℂ) * U z k
    have hg (k : ℕ) : ‖g k‖ ≤ H k := by
      dsimp only [g, H]
      rw [norm_mul, Complex.norm_natCast]
      exact mul_le_mul (by exact_mod_cast min_le_right m k) (hu k) (norm_nonneg _)
        (Nat.cast_nonneg k)
    have sg : Summable (fun k => ‖g k‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hg hd
    have he : (∑' k, ((m : ℂ) * U z k - g k)) = -(∑' k, g k) := by
      simpa using ((sz.mul_left (m : ℂ)).sub sg.of_norm.hasSum).tsum_eq
    have hf : (∑' k, ((m : ℂ) * U z k - g k)) =
        ∑ k ∈ Finset.range m, ((m : ℂ) * U z k - g k) := by
      apply tsum_eq_sum
      intro k hk
      have hmk : m ≤ k := le_of_not_gt (fun h => hk (Finset.mem_range.mpr h))
      simp [g, min_eq_left hmk]
    have eqQ : Q m = ∑ k ∈ Finset.range m, ((m : ℂ) * U z k - g k) := by
      apply Finset.sum_congr rfl
      intro k hk
      simp only [g, min_eq_right (Finset.mem_range.mp hk).le, sub_mul]
    rw [eqQ, ← hf, he, norm_neg]
    exact (norm_tsum_le_tsum_norm sg).trans (sg.tsum_le_tsum hg hd)
  have lower : (N : ℝ) ≤ (∑' k, H k) * ∑ j ∈ Finset.range N, ‖b j‖ * r ^ j := by
    calc
      (N : ℝ) = ‖(N : ℂ)‖ := (Complex.norm_natCast N).symm
      _ = ‖∑ j ∈ Finset.range N, B z j * Q (N - j)‖ := by rw [qid]
      _ ≤ ∑ j ∈ Finset.range N, ‖B z j * Q (N - j)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range N, (∑' k, H k) * (‖b j‖ * r ^ j) := by
        apply Finset.sum_le_sum
        intro j _
        have hb : ‖B z j‖ ≤ ‖b j‖ * r ^ j := by
          simpa only [B, norm_mul, norm_pow] using
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzr j) (norm_nonneg (b j))
        rw [norm_mul, mul_comm (∑' k, H k)]
        exact mul_le_mul hb (qbound _) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (pow_nonneg hr _))
      _ = _ := by rw [Finset.mul_sum]
  let s (m : ℕ) := ∑ k ∈ Finset.range m, A k
  have hcast (m : ℕ) : S (r : ℂ) m = (s m : ℂ) := by
    dsimp only [S, s, U, A]
    push_cast <;> rfl
  have hreal (j m : ℕ) : (B (r : ℂ) j * S (r : ℂ) m).re =
      (b j).re * r ^ j * s m := by
    simp only [B, hcast, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  have slo (m : ℕ) (hm : 0 < m) : 1 ≤ s m := by
    have h := Finset.single_le_sum (fun k (_ : k ∈ Finset.range m) => ha k)
      (Finset.mem_range.mpr hm)
    simpa [s, A, hc0] using h
  have shi (m : ℕ) : s m ≤ ∑' k, A k := by
    first
    | exact hs.sum_le_tsum _ (fun k _ => ha k)
    | exact hs.sum_le_tsum _ ha
  apply lower.trans
  apply mul_le_mul_of_nonneg_left _ (tsum_nonneg hh)
  change (∑ j ∈ Finset.range N, ‖b j‖ * r ^ j) ≤
    1 + (∑' k, A k) * ∑ j ∈ Finset.range N, (‖b j‖ - (b j).re) * r ^ j
  cases N with
  | zero => simp
  | succ n =>
    have hp := congrArg Complex.re (pref (r : ℂ) n)
    simp only [Complex.re_sum, hreal, Complex.one_re] at hp
    rw [← hp, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hpos := slo (n + 1 - j) (by omega)
    have hdef := mul_nonneg (sub_nonneg.mpr (Complex.re_le_norm (b j))) (pow_nonneg hr j)
    calc
      ‖b j‖ * r ^ j ≤ ‖b j‖ * r ^ j * s (n + 1 - j) :=
        le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) (pow_nonneg hr _)) hpos
      _ = (b j).re * r ^ j * s (n + 1 - j) +
          s (n + 1 - j) * ((‖b j‖ - (b j).re) * r ^ j) := by ring
      _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_right (shi _) hdef) _
```

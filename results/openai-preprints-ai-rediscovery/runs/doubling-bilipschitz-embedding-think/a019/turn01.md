```lean
open scoped BigOperators

/-- Select crossings of common unit-height slabs on staggered tracks. Each track
has its own exceptional levels, charged to its elapsed time, not to the number
of other tracks. At every nonexceptional level its clock bound holds against
*all* other tracks, even ones for which that level is exceptional. -/
theorem staggered_track_slab_selection
    {ι : Type*} (N H : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (clock z : ι → ℕ → ℝ) (hc : ∀ i, Monotone (clock i))
    (hstart : ∀ i, z i 0 ≤ 0) (hend : ∀ i, (H : ℝ) ≤ z i N)
    (hrise : ∀ i, ∀ n < N, z i (n+1) ≤ z i n + 1)
    (lag : ι → ι → ℕ) (skew : ι → ι → ℝ)
    (hmatch : ∀ i j, ∀ n ≤ N, ∃ m ≤ N,
      clock i m ≤ clock j n + skew i j ∧ z j n - (lag i j : ℝ) ≤ z i m) :
    ∃ q : ι → ℕ → ℕ, ∃ bad : ι → Finset ℕ,
      (∀ i, ((bad i).card : ℝ) * K ≤ clock i N - clock i 0) ∧
      ∀ s : ℕ, 0 < s → s ≤ H →
        (∀ i, q i s ≤ N ∧ (s : ℝ) ≤ z i (q i s) ∧
          z i (q i s) < (s : ℝ) + 1) ∧
        ∀ i, s ∉ bad i → ∀ j,
          clock i (q i s) ≤ clock j (q j s) + skew i j + K * (lag i j : ℝ) := by
  classical
  let ok (i : ι) (s n : ℕ) : Prop := s = 0 ∨ ((min s H : ℕ) : ℝ) ≤ z i n
  have top (i : ι) (s : ℕ) : ok i s N := by
    apply Or.inr
    exact (show ((min s H : ℕ) : ℝ) ≤ (H : ℝ) by
      exact_mod_cast min_le_right s H).trans (hend i)
  have ex (i : ι) (s : ℕ) : ∃ n, ok i s n := ⟨N, top i s⟩
  let q (i : ι) (s : ℕ) := Nat.find (ex i s)
  have spec (i : ι) (s : ℕ) : ok i s (q i s) := Nat.find_spec (ex i s)
  have least (i : ι) (s n : ℕ) (h : ok i s n) : q i s ≤ n :=
    Nat.find_min' (ex i s) h
  have qb (i : ι) (s : ℕ) : q i s ≤ N := least i s N (top i s)
  have q0 (i : ι) : q i 0 = 0 := by
    have h := least i 0 0 (Or.inl rfl)
    omega
  have qm (i : ι) : Monotone (q i) := by
    intro a b hab
    apply least
    rcases spec i b with hb | hb
    · exact Or.inl (by omega)
    · apply Or.inr
      exact (show ((min a H : ℕ) : ℝ) ≤ ((min b H : ℕ) : ℝ) by
        exact_mod_cast (show min a H ≤ min b H by omega)).trans hb
  have hit (i : ι) {s : ℕ} (hs : 0 < s) (hH : s ≤ H) :
      (s : ℝ) ≤ z i (q i s) := by
    rcases spec i s with h | h
    · omega
    · simpa only [min_eq_left hH] using h

  let u (i : ι) (s : ℕ) := clock i (q i s)
  -- Clip the first-passage clock to slope K. Every level where it falls
  -- strictly below the true clock spends a full increment K.
  let cap (i : ι) : ℕ → ℝ := Nat.rec (u i 0)
    (fun s prev => min (u i (s+1)) (prev + K))
  have cs (i : ι) (s : ℕ) :
      cap i (s+1) = min (u i (s+1)) (cap i s + K) := rfl
  have cle (i : ι) (s : ℕ) : cap i s ≤ u i s := by
    cases s with
    | zero => exact le_rfl
    | succ s => exact min_le_left _ _
  have inc (i : ι) (s : ℕ) : cap i s ≤ cap i (s+1) := by
    rw [cs]
    exact le_min ((cle i s).trans (hc i (qm i (Nat.le_succ s)))) (by linarith)
  have slope (i : ι) (a t : ℕ) (hat : a ≤ t) :
      cap i t ≤ cap i a + ((t : ℝ) - (a : ℝ)) * K := by
    induction t with
    | zero =>
      have he : a = 0 := by omega
      simp [he]
    | succ t ih =>
      by_cases h : a ≤ t
      · have h₁ := ih h
        have h₂ : cap i (t+1) ≤ cap i t + K := min_le_right _ _
        simp only [Nat.cast_succ]
        nlinarith only [h₁, h₂]
      · have he : a = t+1 := by omega
        simp [he]
  have charge (i : ι) (s : ℕ) :
      (if cap i (s+1) ≠ u i (s+1) then K else 0) ≤ cap i (s+1) - cap i s := by
    by_cases h : cap i (s+1) = u i (s+1)
    · rw [if_neg (show ¬ (cap i (s+1) ≠ u i (s+1)) from fun hn => hn h)]
      exact sub_nonneg.mpr (inc i s)
    · rw [if_pos h]
      have he : cap i (s+1) = cap i s + K := by
        by_cases h' : u i (s+1) ≤ cap i s + K
        · exact (h ((cs i s).trans (min_eq_left h'))).elim
        · exact (cs i s).trans (min_eq_right (le_of_not_ge h'))
      linarith only [he]
  have total (i : ι) (s : ℕ) :
      (∑ t ∈ Finset.range (s+1), if cap i t ≠ u i t then K else 0) ≤
        cap i s - cap i 0 := by
    induction s with
    | zero => simp [Finset.sum_range_succ, cap]
    | succ s ih =>
      rw [Finset.sum_range_succ]
      linarith only [ih, charge i s]

  let bad (i : ι) := (Finset.range (H+1)).filter (fun t => cap i t ≠ u i t)
  refine ⟨q, bad, ?_, ?_⟩
  · intro i
    calc
      ((bad i).card : ℝ) * K = ∑ _t ∈ bad i, K := by simp [nsmul_eq_mul]
      _ = ∑ t ∈ Finset.range (H+1), if cap i t ≠ u i t then K else 0 := by
        simp only [bad, Finset.sum_filter]
      _ ≤ cap i H - cap i 0 := total i H
      _ ≤ clock i N - clock i 0 := by
        have ht : cap i H ≤ clock i N := (cle i H).trans (hc i (qb i H))
        have hz : cap i 0 = clock i 0 := by
          change clock i (q i 0) = clock i 0
          rw [q0]
        linarith only [ht, hz]
  · intro s hs hH
    constructor
    · intro i
      refine ⟨qb i s, hit i hs hH, ?_⟩
      cases e : q i s with
      | zero =>
        have hn : (0 : ℝ) ≤ (s : ℝ) := by positivity
        linarith only [hstart i, hn]
      | succ n =>
        have hn : n < N := by
          have h := qb i s
          omega
        have hlo : z i n < (s : ℝ) := by
          by_contra h
          have hok : ok i s n := Or.inr (by
            rw [min_eq_left hH]
            exact le_of_not_gt h)
          have hq := least i s n hok
          omega
        linarith only [hrise i n hn, hlo]
    · intro i hi j
      have he : cap i s = u i s := by
        by_contra h
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩)
      obtain ⟨m, _, ht, hz⟩ := hmatch i j (q j s) (qb j s)
      have hok : ok i (s - lag i j) m := by
        by_cases h : s ≤ lag i j
        · exact Or.inl (Nat.sub_eq_zero_of_le h)
        · apply Or.inr
          rw [min_eq_left (show s - lag i j ≤ H by omega),
            Nat.cast_sub (show lag i j ≤ s by omega)]
          linarith only [hit j hs hH, hz]
      have hback : u i (s - lag i j) ≤ u j s + skew i j :=
        (hc i (least i _ m hok)).trans ht
      have hgap : (s : ℝ) - ((s - lag i j : ℕ) : ℝ) ≤ (lag i j : ℝ) := by
        have h : (s : ℝ) ≤ ((s - lag i j : ℕ) : ℝ) + (lag i j : ℝ) := by
          exact_mod_cast (show s ≤ s - lag i j + lag i j by omega)
        linarith only [h]
      change u i s ≤ u j s + skew i j + K * (lag i j : ℝ)
      nlinarith only [he, slope i (s - lag i j) s (Nat.sub_le ..),
        cle i (s - lag i j), hback, mul_le_mul_of_nonneg_right hgap hK]
```

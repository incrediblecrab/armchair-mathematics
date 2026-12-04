```lean
-- A local obstruction for the entire quartic branch. The odd part h of a
-- Boolean quartic is ternary and has only linear and cubic Fourier levels.
-- At h(x)=1 its cube Laplacian is therefore 6 - 4*linearPart(x).
private theorem q4_char_laplacian {n : ℕ} (s : Finset (Fin n)) (x : Cube (Fin n)) :
    ∑ i, (character s x - character s (cutToggle i x)) =
      2 * (s.card : ℝ) * character s x := by
  classical
  have he (i : Fin n) : character s x - character s (cutToggle i x) =
      if i ∈ s then 2 * character s x else 0 := by
    rw [cut_toggle_char]
    by_cases hi : i ∈ s <;> simp [hi] <;> ring
  simp_rw [he]
  simp [nsmul_eq_mul] <;> ring

-- c_i is an adjustable charge; take c_i=1 on nonzero singletons and
-- zero elsewhere, using quartic singleton granularity b_i ∈ (1/8)ℤ.
private theorem q4_corner_bound {n : ℕ} (b c : Fin n → ℝ)
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1 ∧ c i ≤ 8*b i)
    (h : Cube (Fin n) → ℝ)
    (ht : ∀ x, h x = -1 ∨ h x = 0 ∨ h x = 1)
    (lap : ∀ x, h x = 1 → ∑ i, (1 - h (cutToggle i x)) =
      6 - 4 * ∑ i, b i * sign (x i)) :
    ∀ x, h x = 1 → ∑ i, (8*b i-c i)*sign (x i) ≤ 12 - ∑ i, c i := by
  classical
  let neg (x : Cube (Fin n)) := Finset.univ.filter (fun i => x i = true)
  let G (x : Cube (Fin n)) := ∑ i, (8*b i-c i)*sign (x i)
  have aux : ∀ k : ℕ, ∀ x : Cube (Fin n), (neg x).card = k →
      h x = 1 → G x ≤ 12 - ∑ i, c i := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro x hk hx
      by_cases hp : ∃ i, x i = true ∧ h (cutToggle i x) = 1
      · obtain ⟨i, hi, hh⟩ := hp
        have hset : neg (cutToggle i x) = (neg x).erase i := by
          ext j
          by_cases hj : i = j
          · subst j; simp [neg, cutToggle, hi]
          · simp [neg, cutToggle, hj, Ne.symm hj]
        have hlt : (neg (cutToggle i x)).card < k := by
          rw [hset, ← hk]
          exact Finset.card_erase_lt_of_mem (by simp [neg, hi])
        apply le_trans _ (ih _ hlt _ rfl hh)
        dsimp only [G]
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : i = j
        · subst j
          simp [cutToggle, hi, sign]
          linarith [(hc i).2.2]
        · simp [cutToggle, hj]
      · have localBound (i : Fin n) :
            c i * (1 - sign (x i)) ≤ 2 * (1 - h (cutToggle i x)) := by
          cases hi : x i with
          | false =>
            simp only [sign, Bool.false_eq_true, if_false, sub_self, mul_zero]
            rcases ht (cutToggle i x) with he | he | he <;> rw [he] <;> norm_num
          | true =>
            have hn : h (cutToggle i x) ≠ 1 := fun he => hp ⟨i,hi,he⟩
            rcases ht (cutToggle i x) with he | he | he
            · simp [sign, he]; linarith [(hc i).2.1]
            · simp [sign, he]; linarith [(hc i).2.1]
            · exact (hn he).elim
        have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => localBound i)
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib] at hs
        have hs' : (∑ i, c i) - (∑ i, c i * sign (x i)) ≤
            2 * (6 - 4 * ∑ i, b i * sign (x i)) := by
          rw [← lap x hx, Finset.mul_sum]
          simpa only [mul_sub, mul_one, Finset.sum_sub_distrib] using hs
        have he : G x = 8 * (∑ i, b i * sign (x i)) -
            ∑ i, c i * sign (x i) := by
          simp only [G, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
        rw [he]
        linarith only [hs']
  exact fun x hx => aux _ x rfl hx

-- Consequently a nonzero odd h with this Laplacian and aligned
-- singleton coefficients cannot carry total charge >12.
private theorem q4_charge_bound {n : ℕ} (b c : Fin n → ℝ)
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1 ∧ c i ≤ 8*b i)
    (h : Cube (Fin n) → ℝ)
    (ht : ∀ x, h x = -1 ∨ h x = 0 ∨ h x = 1)
    (ho : ∀ x, h (fun i => !(x i)) = -h x)
    (hn : ∃ x, h x ≠ 0)
    (hb : ∀ i, fourierCoeff h {i} = b i)
    (lap : ∀ x, h x = 1 → ∑ i, (1 - h (cutToggle i x)) =
      6 - 4 * ∑ i, b i * sign (x i)) :
    ∑ i, c i ≤ 12 := by
  classical
  by_contra! hbig
  let G (x : Cube (Fin n)) := ∑ i, (8*b i-c i)*sign (x i)
  have hg (x : Cube (Fin n)) : G (fun i => !(x i)) = -G x := by
    dsimp only [G]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases he : x i <;> simp [sign]
  have negAt (x : Cube (Fin n)) (hx : h x ≠ 0) : h x * G x < 0 := by
    rcases ht x with he | he | he
    · have hp : h (fun i => !(x i)) = 1 := by rw [ho, he]; norm_num
      have hh := q4_corner_bound b c hc h ht lap _ hp
      change G (fun i => !(x i)) ≤ _ at hh
      rw [hg] at hh
      rw [he]
      linarith
    · exact (hx he).elim
    · have hh := q4_corner_bound b c hc h ht lap _ he
      change G x ≤ _ at hh
      rw [he, one_mul]
      linarith
  obtain ⟨x₀,h₀⟩ := hn
  have hsum : (∑ x, h x * G x) < 0 := by
    apply Finset.sum_neg'
    · intro x _
      by_cases hz : h x = 0
      · simp [hz]
      · exact (negAt x hz).le
    · exact ⟨x₀, Finset.mem_univ _, negAt _ h₀⟩
  have hneg : average (fun x => h x * G x) < 0 := by
    unfold average
    exact mul_neg_of_pos_of_neg (by positivity) hsum
  have hfun (x : Cube (Fin n)) : h x * G x =
      ∑ i, (8*b i-c i)*(h x*character {i} x) := by
    simp only [G, Finset.mul_sum, character, Finset.prod_singleton]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [hfun] at hneg
  rw [cut_avg_sum Finset.univ
    (fun i x => (8*b i-c i)*(h x*character {i} x))] at hneg
  simp_rw [cut_avg_scale] at hneg
  have hi (i : Fin n) : average (fun x => h x * character {i} x) = b i := hb i
  simp_rw [hi] at hneg
  exact hneg.not_ge (Finset.sum_nonneg fun i _ =>
    mul_nonneg (sub_nonneg.mpr (hc i).2.2) (by linarith [(hc i).1, (hc i).2.2]))
```

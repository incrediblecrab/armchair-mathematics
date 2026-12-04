```lean
private def tqRank {n : ℕ} (x : Cube n) : ℕ :=
  ∑ i : Fin n, if x i then 1 else 0

@[simp] private theorem tqRankFalse {n : ℕ} (x : Cube n) :
    tqRank (Fin.cons false x) = tqRank x := by
  unfold tqRank
  rw [Fin.sum_univ_succ]
  simp

@[simp] private theorem tqRankTrue {n : ℕ} (x : Cube n) :
    tqRank (Fin.cons true x) = (tqRank x).succ := by
  unfold tqRank
  rw [Fin.sum_univ_succ]
  simp [Nat.succ_eq_add_one, Nat.add_comm]

private theorem tqSplit {n : ℕ} (W : Cube (n+1) → ℕ) :
    (∑ x, W x) = ∑ y : Cube n, (W (Fin.cons false y) + W (Fin.cons true y)) := by
  rw [← (blockSplitCube n).sum_comp W, Fintype.sum_prod_type]
  change (∑ s : Bool, ∑ y : Cube n, W (Fin.cons s y)) = _
  rw [Fintype.sum_bool, Finset.sum_add_distrib] <;> omega

private theorem tqZeroSum (W : Cube 0 → ℕ) :
    (∑ x, W x) = W (fun _ => false) := by
  let z : Cube 0 := fun _ => false
  have he : (Finset.univ : Finset (Cube 0)) = {z} := by
    apply Finset.ext
    intro x
    constructor
    · intro _
      exact Finset.mem_singleton.mpr (funext fun i => Fin.elim0 i)
    · intro _
      exact Finset.mem_univ _
  rw [he, Finset.sum_singleton]

private theorem tqLayer (n : ℕ) :
    ∀ k : ℕ, (∑ x : Cube n, if tqRank x = k then (1 : ℕ) else 0) = n.choose k := by
  induction n with
  | zero =>
    intro k
    rw [tqZeroSum]
    cases k <;> simp [tqRank]
  | succ n ih =>
    intro k
    rw [tqSplit, Finset.sum_add_distrib]
    cases k with
    | zero =>
      simp only [tqRankFalse, tqRankTrue, Nat.succ_ne_zero, if_false,
        Finset.sum_const_zero, add_zero, ih] <;> simp
    | succ k =>
      simp only [tqRankFalse, tqRankTrue, Nat.succ.injEq, ih, Nat.choose_succ_succ,
        Nat.succ_eq_add_one] <;> omega

private theorem tqConsLE {n : ℕ} {s t : Bool} {x y : Cube n}
    (hb : s ≤ t) (hx : x ≤ y) : (Fin.cons s x : Cube (n+1)) ≤ Fin.cons t y := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using hb
  · simpa using hx j

private theorem tqChainSum (n : ℕ) (F G : Cube n → ℕ)
    (h : ∀ (b l : ℕ) (c : ℕ → Cube n), b+b+l = n →
      (∀ i, i ≤ l → tqRank (c i) = b+i) →
      (∀ i j, i ≤ j → j ≤ l → c i ≤ c j) →
      (∑ i ∈ Finset.range (l+1), F (c i)) ≤ ∑ i ∈ Finset.range (l+1), G (c i)) :
    (∑ x, F x) ≤ ∑ x, G x := by
  induction n with
  | zero =>
    rw [tqZeroSum F, tqZeroSum G]
    simpa using h 0 0 (fun _ _ => false) rfl (by
      intro i hi
      have he : i = 0 := by omega
      subst i
      simp [tqRank]) (by intros; exact le_rfl)
  | succ n ih =>
    rw [tqSplit F, tqSplit G]
    apply ih
    intro b l c hn hr hm
    let L (i : ℕ) : Cube (n+1) := Fin.cons false (c i)
    let H (i : ℕ) : Cube (n+1) := Fin.cons true (c i)
    let E (i : ℕ) := if i ≤ l then L i else H l
    have er (i : ℕ) (hi : i ≤ l+1) : tqRank (E i) = b+i := by
      by_cases hl : i ≤ l
      · simpa [E, hl, L] using hr i hl
      · have he : i = l+1 := by omega
        simp [E, hl, H, hr l le_rfl, he, Nat.add_assoc, Nat.succ_eq_add_one]
    have em (i j : ℕ) (hij : i ≤ j) (_ : j ≤ l+1) : E i ≤ E j := by
      by_cases hj : j ≤ l
      · simp only [E, if_pos (hij.trans hj), if_pos hj]
        exact tqConsLE le_rfl (hm i j hij hj)
      · by_cases hi : i ≤ l
        · simp only [E, if_pos hi, if_neg hj]
          exact tqConsLE (by decide) (hm i l hi le_rfl)
        · simp only [E, if_neg hi, if_neg hj, le_refl]
    have big := h b (l+1) E (by omega) er em
    have splitE (W : Cube (n+1) → ℕ) :
        (∑ i ∈ Finset.range (l+1+1), W (E i)) =
          (∑ i ∈ Finset.range (l+1), W (L i)) + W (H l) := by
      rw [Finset.sum_range_succ]
      have hnot : ¬ l+1 ≤ l := by omega
      simp only [E, if_neg hnot]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
    rw [splitE F, splitE G] at big
    change (∑ i ∈ Finset.range (l+1), (F (L i) + F (H i))) ≤
      ∑ i ∈ Finset.range (l+1), (G (L i) + G (H i))
    simp only [Finset.sum_add_distrib]
    cases l with
    | zero => simpa using big
    | succ t =>
      have small := h (b+1) t H (by omega) (by
        intro i hi
        change tqRank (Fin.cons true (c i)) = _
        rw [tqRankTrue, hr i (by omega)]
        omega) (fun i j hij hj => tqConsLE le_rfl (hm i j hij (by omega)))
      have expandH (W : Cube (n+1) → ℕ) :
          (∑ i ∈ Finset.range (t+1+1), W (H i)) =
            (∑ i ∈ Finset.range (t+1), W (H i)) + W (H (t+1)) :=
        Finset.sum_range_succ _ _
      rw [expandH F, expandH G]
      omega

private theorem tqMiddle {n b l : ℕ} {c : ℕ → Cube n} (M : ℕ)
    (hn : b+b+l = n) (hr : ∀ i, i ≤ l → tqRank (c i) = b+i) :
    (∑ i ∈ Finset.range (l+1), if tqRank (c i) = n/2 then M else 0) = M := by
  let j := n/2-b
  have hj : j ≤ l := by dsimp [j]; omega
  have he : b+j = n/2 := by dsimp [j]; omega
  calc
    _ = (if tqRank (c j) = n/2 then M else 0) := by
      apply Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega))
      intro i hi hij
      apply if_neg
      rw [hr i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
      omega
    _ = M := if_pos ((hr j hj).trans he)

private theorem tqComparable {n l i j : ℕ} {c : ℕ → Cube n}
    (hm : ∀ r s, r ≤ s → s ≤ l → c r ≤ c s)
    (hi : i ∈ Finset.range (l+1)) (hj : j ∈ Finset.range (l+1)) :
    c i ≤ c j ∨ c j ≤ c i := by
  rcases le_total i j with h | h
  · exact Or.inl (hm i j h (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  · exact Or.inr (hm j i h (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))

private theorem tqIndex {n b l i j : ℕ} {c : ℕ → Cube n}
    (hr : ∀ r, r ≤ l → tqRank (c r) = b+r)
    (hi : i ∈ Finset.range (l+1)) (hj : j ∈ Finset.range (l+1))
    (he : c i = c j) : i = j := by
  have h := congrArg tqRank he
  rw [hr i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),
    hr j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))] at h
  omega

theorem transverseCubePacking {n m : ℕ} (A : Cube n → Cube m → Prop)
    [∀ x y, Decidable (A x y)]
    (h : ∀ x x' y y', A x y → A x' y' →
      (x ≤ x' ∨ x' ≤ x) → (y ≤ y' ∨ y' ≤ y) → x = x' ∧ y = y') :
    (∑ x : Cube n, ∑ y : Cube m, if A x y then (1 : ℕ) else 0) ≤
      n.choose (n/2) * m.choose (m/2) := by
  calc
    _ ≤ ∑ x : Cube n, if tqRank x = n/2 then m.choose (m/2) else 0 := by
      apply tqChainSum
      intro b l c hn hr hm
      rw [tqMiddle _ hn hr, Finset.sum_comm]
      calc
        _ ≤ ∑ y : Cube m, if tqRank y = m/2 then (1 : ℕ) else 0 := by
          apply tqChainSum
          intro a k e hk hs ht
          rw [tqMiddle _ hk hs]
          by_cases hit : ∃ j ∈ Finset.range (k+1), ∃ i ∈ Finset.range (l+1), A (c i) (e j)
          · obtain ⟨j₀,hj₀,i₀,hi₀,h₀⟩ := hit
            have uniq (i j : ℕ) (hi : i ∈ Finset.range (l+1))
                (hj : j ∈ Finset.range (k+1)) (hh : A (c i) (e j)) :
                i = i₀ ∧ j = j₀ := by
              obtain ⟨hx,hy⟩ := h _ _ _ _ hh h₀
                (tqComparable hm hi hi₀) (tqComparable ht hj hj₀)
              exact ⟨tqIndex hr hi hi₀ hx, tqIndex hs hj hj₀ hy⟩
            calc
              _ = ∑ i ∈ Finset.range (l+1), if A (c i) (e j₀) then (1 : ℕ) else 0 := by
                apply Finset.sum_eq_single_of_mem j₀ hj₀
                intro j hj hne
                apply Finset.sum_eq_zero
                intro i hi
                exact if_neg (fun hh => hne (uniq i j hi hj hh).2)
              _ = (if A (c i₀) (e j₀) then (1 : ℕ) else 0) := by
                apply Finset.sum_eq_single_of_mem i₀ hi₀
                intro i hi hne
                exact if_neg (fun hh => hne (uniq i j₀ hi hj₀ hh).1)
              _ ≤ 1 := by simp [h₀]
          · calc
              _ = 0 := by
                apply Finset.sum_eq_zero
                intro j hj
                apply Finset.sum_eq_zero
                intro i hi
                exact if_neg (fun hh => hit ⟨j,hj,i,hi,hh⟩)
              _ ≤ 1 := by decide
        _ = _ := tqLayer m (m/2)
    _ = _ := by
      rw [← tqLayer n (n/2), Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      by_cases he : tqRank x = n/2 <;> simp [he]

noncomputable def transverseScore {n : ℕ} (w : Fin n → ℝ) (x : Cube n) : ℝ :=
  ∑ i : Fin n, if x i then w i else 0

private theorem tqGap {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 1 ≤ w i)
    {x y : Cube n} (hle : x ≤ y) :
    transverseScore w x + (if x = y then 0 else 1) ≤ transverseScore w y := by
  classical
  by_cases he : x = y
  · simp [he]
  · obtain ⟨k,hk⟩ : ∃ k, x k ≠ y k := by
      by_contra! hh
      exact he (funext hh)
    have term (i : Fin n) : (if x i then w i else 0) + (if i = k then 1 else 0) ≤
        (if y i then w i else 0) := by
      have hi := hle i
      have hw₀ : 0 ≤ w i := le_trans zero_le_one (hw i)
      have hw₁ := hw i
      by_cases hik : i = k
      · subst i
        cases hx : x k <;> cases hy : y k <;> simp_all <;>
          exact False.elim ((by decide : ¬ (true ≤ false)) hi)
      · cases hx : x i <;> cases hy : y i <;> simp_all <;>
          exact False.elim ((by decide : ¬ (true ≤ false)) hi)
    have hh := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun i _ => term i)
    simpa [transverseScore, Finset.sum_add_distrib, he] using hh

theorem transverseQuadraticSlopeSmallBall {n m : ℕ}
    (a c : Fin n → ℝ) (b d : Fin m → ℝ)
    (ha : ∀ i, 1 ≤ a i) (hc : ∀ i, 1 ≤ c i)
    (hb : ∀ i, 1 ≤ b i) (hd : ∀ i, 1 ≤ d i) (u v : ℝ) :
    (∑ x : Cube n, ∑ y : Cube m, if
      u ≤ transverseScore a x + transverseScore b y ∧
      transverseScore a x + transverseScore b y < u+1 ∧
      v ≤ transverseScore c x - transverseScore d y ∧
      transverseScore c x - transverseScore d y < v+1
      then (1 : ℕ) else 0) ≤ n.choose (n/2) * m.choose (m/2) := by
  apply transverseCubePacking
  intro x x' y y' h₁ h₂ hx hy
  obtain ⟨p₁,p₂,p₃,p₄⟩ := h₁
  obtain ⟨q₁,q₂,q₃,q₄⟩ := h₂
  by_contra hn
  have cost : (1 : ℝ) ≤ (if x = x' then 0 else 1) + (if y = y' then 0 else 1) := by
    by_cases ex : x = x' <;> by_cases ey : y = y' <;> simp [ex, ey] at hn ⊢
  have sx : (if x' = x then (0 : ℝ) else 1) = (if x = x' then 0 else 1) := by
    by_cases h : x = x'
    · simp [h]
    · simp [h, Ne.symm h]
  have sy : (if y' = y then (0 : ℝ) else 1) = (if y = y' then 0 else 1) := by
    by_cases h : y = y'
    · simp [h]
    · simp [h, Ne.symm h]
  rcases hx with hx | hx <;> rcases hy with hy | hy
  all_goals
    have hA := tqGap a ha hx
    have hB := tqGap b hb hy
    have hC := tqGap c hc hx
    have hD := tqGap d hd hy
    try simp only [sx] at hA hC
    try simp only [sy] at hB hD
    linarith only [cost, hA, hB, hC, hD, p₁, p₂, p₃, p₄, q₁, q₂, q₃, q₄]

private theorem tqTwoBitPair (X Y u v : ℝ) :
    (∑ s : Bool, ∑ t : Bool,
      ((if s then (1 : ℝ) else -1) * thresholdSign (X - (if t then u else u+1))) *
      ((if t then (1 : ℝ) else -1) * thresholdSign (Y - (if s then v else v+1)))) =
    4 * ((if (u ≤ X ∧ X < u+1) ∧ (v ≤ Y ∧ Y < v+1) then 1 else 0 : ℕ) : ℝ) := by
  have jump (z w : ℝ) :
      thresholdSign (z-w) - thresholdSign (z-(w+1)) =
        if w ≤ z ∧ z < w+1 then 2 else 0 := by
    by_cases h : w ≤ z
    · by_cases h' : z < w+1
      · norm_num [thresholdSign, sub_nonneg, h, h', not_le.mpr h']
      · norm_num [thresholdSign, sub_nonneg, h, h', le_of_not_gt h']
    · have hn : ¬ w+1 ≤ z := by linarith
      norm_num [thresholdSign, sub_nonneg, h, hn]
  calc
    _ = (thresholdSign (X-u) - thresholdSign (X-(u+1))) *
        (thresholdSign (Y-v) - thresholdSign (Y-(v+1))) := by
      simp only [Fintype.sum_bool, Bool.false_eq_true, if_false, if_true]
      ring
    _ = _ := by
      rw [jump, jump]
      by_cases hx : u ≤ X ∧ X < u+1 <;> by_cases hy : v ≤ Y ∧ Y < v+1 <;>
        norm_num [hx, hy]

-- The off-diagonal term in the squared edge orientation, with all other
-- coordinates conditioned on. The cuts u and v can depend on that conditioning.
theorem transverseQuadraticPairFlux {n m : ℕ}
    (a c : Fin n → ℝ) (b d : Fin m → ℝ)
    (ha : ∀ i, 1 ≤ a i) (hc : ∀ i, 1 ≤ c i)
    (hb : ∀ i, 1 ≤ b i) (hd : ∀ i, 1 ≤ d i) (u v : ℝ) :
    (∑ x : Cube n, ∑ y : Cube m, ∑ s : Bool, ∑ t : Bool,
      ((if s then (1 : ℝ) else -1) * thresholdSign
        (transverseScore a x + transverseScore b y - (if t then u else u+1))) *
      ((if t then (1 : ℝ) else -1) * thresholdSign
        (transverseScore c x - transverseScore d y - (if s then v else v+1)))) ≤
    4 * ((n.choose (n/2) : ℝ) * (m.choose (m/2) : ℝ)) := by
  simp_rw [tqTwoBitPair]
  simp only [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have h := transverseQuadraticSlopeSmallBall a c b d ha hc hb hd u v
  have hh := (Nat.cast_le (α := ℝ)).2 h
  simpa only [and_assoc, Nat.cast_sum, Nat.cast_mul] using hh
```

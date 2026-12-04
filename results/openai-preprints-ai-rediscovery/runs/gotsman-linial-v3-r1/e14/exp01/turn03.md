```lean
private theorem fhExistsDominatingScale {X : Type*} [Fintype X] (a b : X → ℝ) :
    ∃ c : ℝ, ∀ x, a x ≠ 0 → |b x| < c * |a x| := by
  classical
  let w (x : X) := (|b x| + 1) / |a x|
  have hw (x : X) : 0 ≤ w x := div_nonneg (by positivity) (abs_nonneg _)
  refine ⟨∑ y, w y, ?_⟩
  intro x hx
  have h : w x ≤ ∑ y, w y :=
    Finset.single_le_sum (fun y _ => hw y) (Finset.mem_univ x)
  have h' := (div_le_iff₀ (abs_pos.mpr hx)).mp h
  linarith

private theorem fhDominatingSign (a b c : ℝ) (h : |b| < c * |a|) :
    thresholdSign (c*a + b) = thresholdSign a := by
  unfold thresholdSign
  by_cases ha : 0 ≤ a
  · rw [abs_of_nonneg ha] at h
    have h' := neg_abs_le b
    rw [if_pos ha, if_pos (show 0 ≤ c*a + b by linarith)]
  · rw [abs_of_neg (lt_of_not_ge ha)] at h
    have h' := le_abs_self b
    rw [if_neg ha, if_neg (show ¬ 0 ≤ c*a + b by linarith)]

private theorem fhScaleAdd {n d : ℕ} (a b : MvPolynomial (Fin n) ℝ) (c : ℝ)
    (ha : IsMultilinear a ∧ a.totalDegree ≤ d)
    (hb : IsMultilinear b ∧ b.totalDegree ≤ d) :
    IsMultilinear (MvPolynomial.C c * a + b) ∧
      (MvPolynomial.C c * a + b).totalDegree ≤ d := by
  classical
  constructor
  · intro m hm i
    by_contra hi
    have za : a.coeff m = 0 := by
      by_contra h
      exact hi (ha.1 m (MvPolynomial.mem_support_iff.mpr h) i)
    have zb : b.coeff m = 0 := by
      by_contra h
      exact hi (hb.1 m (MvPolynomial.mem_support_iff.mpr h) i)
    exact (MvPolynomial.mem_support_iff.mp hm) (by simp [za, zb])
  · apply (MvPolynomial.totalDegree_add _ _).trans
    apply max_le _ hb.2
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa using ha.2)

noncomputable def fhFirstSign {n : ℕ} :
    List (MvPolynomial (Fin n) ℝ) → Cube n → ℝ
  | [], _ => 1
  | a :: l, x => if polynomialValue a x = 0 then fhFirstSign l x
      else thresholdSign (polynomialValue a x)

theorem fhLexPTF {n d : ℕ} (l : List (MvPolynomial (Fin n) ℝ))
    (hl : ∀ a ∈ l, IsMultilinear a ∧ a.totalDegree ≤ d) :
    ∃ p : MvPolynomial (Fin n) ℝ, IsMultilinear p ∧ p.totalDegree ≤ d ∧
      ∀ x, polynomialThreshold p x = fhFirstSign l x := by
  classical
  induction l with
  | nil =>
    refine ⟨0, ?_, ?_, ?_⟩
    · simp [IsMultilinear]
    · simp
    · intro x
      simp [polynomialThreshold, polynomialValue, thresholdSign, fhFirstSign]
  | cons a l ih =>
    obtain ⟨b, hb, hd, he⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
    obtain ⟨c, hc⟩ := fhExistsDominatingScale (polynomialValue a) (polynomialValue b)
    obtain ⟨hm, hdeg⟩ := fhScaleAdd a b c (hl a (by simp)) ⟨hb, hd⟩
    refine ⟨MvPolynomial.C c * a + b, hm, hdeg, ?_⟩
    intro x
    have hv : polynomialValue (MvPolynomial.C c * a + b) x =
        c * polynomialValue a x + polynomialValue b x := by
      simp [polynomialValue]
    change thresholdSign (polynomialValue _ x) = _
    rw [hv]
    by_cases hz : polynomialValue a x = 0
    · simpa [fhFirstSign, hz, polynomialThreshold] using he x
    · simpa only [fhFirstSign, if_neg hz] using
        fhDominatingSign _ _ _ (hc x hz)

private theorem fhCoordSquare {m : ℕ} (x : Cube m) (j : Fin m) :
    cubeCoord x j * cubeCoord x j = 1 := by
  cases h : x j <;> simp [cubeCoord, h]

theorem fhBucketMask {n m : ℕ} (h : Fin n → Fin m) (S : Finset (Fin n)) :
    ∃ T : Finset (Fin m), T.card ≤ S.card ∧ ∀ x : Cube m,
      (∏ i ∈ S, cubeCoord x (h i)) = ∏ j ∈ T, cubeCoord x j := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨T, hcard, hT⟩ := ih
    rw [Finset.card_insert_of_notMem ha]
    by_cases hj : h a ∈ T
    · refine ⟨T.erase (h a), ?_, ?_⟩
      · exact ((Finset.card_le_card (Finset.erase_subset _ _)).trans hcard).trans
          (Nat.le_succ _)
      · intro x
        have hsplit : cubeCoord x (h a) * (∏ j ∈ T.erase (h a), cubeCoord x j) =
            ∏ j ∈ T, cubeCoord x j := by
          calc
            _ = ∏ j ∈ insert (h a) (T.erase (h a)), cubeCoord x j :=
              (Finset.prod_insert (Finset.notMem_erase _ _)).symm
            _ = _ := by rw [Finset.insert_erase hj]
        rw [Finset.prod_insert ha, hT x, ← hsplit, ← mul_assoc, fhCoordSquare, one_mul]
    · refine ⟨insert (h a) T, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hj]
        exact Nat.succ_le_succ hcard
      · intro x
        rw [Finset.prod_insert ha, Finset.prod_insert hj, hT x]

private def fhMaskExp {m : ℕ} (T : Finset (Fin m)) : Fin m →₀ ℕ where
  support := T
  toFun i := if i ∈ T then 1 else 0
  mem_support_toFun i := by by_cases hi : i ∈ T <;> simp [hi]

private theorem fhMaskTerm_good {m : ℕ} (T : Finset (Fin m)) (c : ℝ) :
    IsMultilinear (MvPolynomial.monomial (fhMaskExp T) c) ∧
      (MvPolynomial.monomial (fhMaskExp T) c).totalDegree ≤ T.card := by
  classical
  have onlyExp (s : Fin m →₀ ℕ)
      (hs : s ∈ (MvPolynomial.monomial (fhMaskExp T) c).support) : s = fhMaskExp T := by
    by_contra hn
    exact (MvPolynomial.mem_support_iff.mp hs)
      (by simp [MvPolynomial.coeff_monomial, hn, Ne.symm hn])
  constructor
  · intro s hs i
    rw [onlyExp s hs]
    change (if i ∈ T then (1 : ℕ) else 0) ≤ 1
    split <;> decide
  · apply Finset.sup_le
    intro s hs
    rw [onlyExp s hs]
    change (∑ j ∈ T, if j ∈ T then (1 : ℕ) else 0) ≤ T.card
    calc
      _ = ∑ _j ∈ T, (1 : ℕ) := Finset.sum_congr rfl fun j hj => if_pos hj
      _ ≤ T.card := by simp

private theorem fhMaskTerm_eval {m : ℕ} (T : Finset (Fin m)) (c : ℝ) (x : Cube m) :
    polynomialValue (MvPolynomial.monomial (fhMaskExp T) c) x =
      c * ∏ j ∈ T, cubeCoord x j := by
  unfold polynomialValue
  rw [MvPolynomial.eval_monomial]
  apply congrArg (c * ·)
  change (∏ j ∈ T, cubeCoord x j ^ (if j ∈ T then (1 : ℕ) else 0)) = _
  exact Finset.prod_congr rfl fun j hj => by simp [hj]

#check MvPolynomial.as_sum
#check MvPolynomial.eval_monomial
#check MvPolynomial.totalDegree
```

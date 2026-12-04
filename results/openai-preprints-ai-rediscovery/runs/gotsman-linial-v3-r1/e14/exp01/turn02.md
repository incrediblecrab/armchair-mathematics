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
    have za : MvPolynomial.coeff m a = 0 := by
      by_contra h
      exact hi (ha.1 m (MvPolynomial.mem_support_iff.mpr h) i)
    have zb : MvPolynomial.coeff m b = 0 := by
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
```

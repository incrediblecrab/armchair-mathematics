```lean
-- Cancellation by a many-slope affine form only needs an isolated-face
-- degree bound. At a zero of the affine form, flipping a nonempty subset
-- of same-direction slopes leaves its zero set.
private def cfAlt {I : Type*} [DecidableEq I] (f : Finset I → ℝ) :
    List I → Finset I → ℝ
  | [], T => f T
  | j :: l, T => cfAlt f l T - cfAlt f l (insert j T)

private theorem cfIgnore {I : Type*} [DecidableEq I] (f : Finset I → ℝ)
    (i : I) (h : ∀ T, f (insert i T) = f T) (l : List I) (T : Finset I) :
    cfAlt f l (insert i T) = cfAlt f l T := by
  induction l generalizing T with
  | nil => exact h T
  | cons j l ih =>
    simp only [cfAlt, Finset.insert_comm j i T, ih]

private theorem cfKill {I : Type*} [DecidableEq I] (f : Finset I → ℝ)
    (i : I) (h : ∀ T, f (insert i T) = f T) (l : List I) (hi : i ∈ l)
    (T : Finset I) : cfAlt f l T = 0 := by
  induction l generalizing T with
  | nil => simp at hi
  | cons j l ih =>
    rcases List.mem_cons.mp hi with rfl | ht
    · simp [cfAlt, cfIgnore f i h]
    · simp [cfAlt, ih ht]

private theorem cfDelta {I : Type*} [DecidableEq I] (c : ℝ) (l : List I) (T : Finset I) :
    cfAlt (fun U => if U = ∅ then c else 0) l T = if T = ∅ then c else 0 := by
  induction l generalizing T with
  | nil => rfl
  | cons j l ih => simp [cfAlt, ih]

private theorem cfSum {I J : Type*} [DecidableEq I] (v : J → Finset I → ℝ)
    (S : Finset J) (l : List I) (T : Finset I) :
    cfAlt (fun U => ∑ j ∈ S, v j U) l T = ∑ j ∈ S, cfAlt (v j) l T := by
  induction l generalizing T with
  | nil => rfl
  | cons i l ih => simp only [cfAlt, ih, Finset.sum_sub_distrib]

-- The face need not be presented by renaming variables in a polynomial.
-- Each face bit only has to modify its own distinct ambient coordinate.
theorem cfIsolatedFace {n D : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (e : I ↪ Fin n) (z : Finset I → Cube n)
    (hlocal : ∀ i T j, j ≠ e i → z (insert i T) j = z T j)
    (p : MvPolynomial (Fin n) ℝ) (hd : p.totalDegree ≤ D)
    (hwide : D < Fintype.card I)
    (hisol : ∀ T, T.Nonempty → polynomialValue p (z T) = 0) :
    polynomialValue p (z ∅) = 0 := by
  classical
  let l := (Finset.univ : Finset I).toList
  let v (s : Fin n →₀ ℕ) (T : Finset I) :=
    polynomialValue (MvPolynomial.monomial s (p.coeff s)) (z T)
  have he (T : Finset I) : polynomialValue p (z T) = ∑ s ∈ p.support, v s T := by
    calc
      _ = MvPolynomial.eval (cubeCoord (z T))
          (∑ s ∈ p.support, MvPolynomial.monomial s (p.coeff s)) :=
        congrArg (MvPolynomial.eval (cubeCoord (z T))) p.as_sum
      _ = _ := map_sum _ _ _
  have van (s : Fin n →₀ ℕ) (hs : s ∈ p.support) : cfAlt (v s) l ∅ = 0 := by
    have hc : s.support.card ≤ s.sum (fun _ a => a) := by
      calc
        _ = ∑ _j ∈ s.support, 1 := by simp
        _ ≤ ∑ j ∈ s.support, s j := Finset.sum_le_sum fun j hj =>
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
        _ = _ := rfl
    have hd' := hc.trans ((MvPolynomial.le_totalDegree hs).trans hd)
    obtain ⟨i,hi⟩ : ∃ i, e i ∉ s.support := by
      by_contra! h
      have hsub : (Finset.univ : Finset I).map e ⊆ s.support := by
        intro j hj
        obtain ⟨t,_,rfl⟩ := Finset.mem_map.mp hj
        exact h t
      have hle : Fintype.card I ≤ s.support.card := by
        simpa using Finset.card_le_card hsub
      omega
    apply cfKill (v s) i _ l (by simp [l])
    intro T
    simp only [v, polynomialValue, MvPolynomial.eval_monomial]
    apply congrArg (p.coeff s * ·)
    apply Finsupp.prod_congr
    intro j hj
    have hne : j ≠ e i := by rintro rfl; exact hi hj
    simp [cubeCoord, hlocal i T j hne]
  have hsingle : (fun T => polynomialValue p (z T)) =
      (fun T => if T = ∅ then polynomialValue p (z ∅) else 0) := by
    funext T
    by_cases h : T = ∅
    · simp [h]
    · simp [h, hisol T (Finset.nonempty_iff_ne_empty.mpr h)]
  have he' := funext he
  calc
    polynomialValue p (z ∅) =
        cfAlt (fun T => polynomialValue p (z T)) l ∅ := by rw [hsingle, cfDelta]; simp
    _ = ∑ s ∈ p.support, cfAlt (v s) l ∅ := by rw [he', cfSum]
    _ = 0 := Finset.sum_eq_zero van
```

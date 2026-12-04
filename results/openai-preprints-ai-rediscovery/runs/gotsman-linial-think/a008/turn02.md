```lean
/-- Envelope for the flux when the signs of the supporting slopes switch
one coordinate at a time in a fixed order. The empty prefix is allowed. -/
noncomputable def fluxPrefixMax {n : ℕ} (w : Fin n → ℝ) :
    List (Fin n) → Cube n → ℝ
  | [], _ => 0
  | i :: l, x => max 0 (w i * cubeCoord x i + fluxPrefixMax w l x)

theorem flux_flip_odd_sum {n : ℕ} (i : Fin n) (F : Cube n → ℝ)
    (h : ∀ x, F (flipAt i x) = -F x) : ∑ x, F x = 0 := by
  classical
  have inv (x : Cube n) : flipAt i (flipAt i x) = x := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [flipAt]
    · simp [flipAt, hj]
  let e : Cube n ≃ Cube n := ⟨flipAt i, flipAt i, inv, inv⟩
  have H : (∑ x : Cube n, F (flipAt i x)) = ∑ x : Cube n, F x := e.sum_comp F
  simp_rw [h] at H
  rw [Finset.sum_neg_distrib] at H
  linarith

/-- A dimension-free maximal estimate: even if the maximizing prefix is
chosen after seeing every bit, its mean square costs only the sum of the
squared weights, with no logarithm in the number of prefixes. -/
theorem fluxPrefixMax_energy {n : ℕ} (w : Fin n → ℝ) (l : List (Fin n))
    (hl : l.Nodup) :
    (∑ x : Cube n, (fluxPrefixMax w l x)^2) ≤
      ((Finset.univ : Finset (Cube n)).card : ℝ) *
        (l.map (fun i => (w i)^2)).sum := by
  classical
  have freeze (s : List (Fin n)) (i : Fin n) (hi : i ∉ s) (x : Cube n) :
      fluxPrefixMax w s (flipAt i x) = fluxPrefixMax w s x := by
    induction s with
    | nil => rfl
    | cons j s ih =>
      have hji : j ≠ i := by
        rintro rfl
        exact hi (by simp)
      have his : i ∉ s := fun h => hi (by simp [h])
      have hc : cubeCoord (flipAt i x) j = cubeCoord x j := by
        simp [cubeCoord, flipAt, hji]
      simp only [fluxPrefixMax, hc, ih his]
  induction l with
  | nil => simp [fluxPrefixMax]
  | cons i l ih =>
    obtain ⟨hi, ht⟩ := List.nodup_cons.mp hl
    have cross :
        (∑ x : Cube n, (w i * cubeCoord x i) * fluxPrefixMax w l x) = 0 := by
      apply flux_flip_odd_sum i
      intro x
      have hc : cubeCoord (flipAt i x) i = -cubeCoord x i := by
        cases hx : x i <;> simp [cubeCoord, flipAt, hx]
      rw [hc, freeze l i hi x]
      ring
    calc
      _ ≤ ∑ x : Cube n, ((w i)^2 + (fluxPrefixMax w l x)^2 +
            2 * ((w i * cubeCoord x i) * fluxPrefixMax w l x)) := by
        apply Finset.sum_le_sum
        intro x _
        have hc : (w i * cubeCoord x i)^2 = (w i)^2 := by
          cases hx : x i <;> simp [cubeCoord, hx]
        rw [fluxPrefixMax]
        calc
          _ ≤ (w i * cubeCoord x i + fluxPrefixMax w l x)^2 := by
            rcases le_total 0 (w i * cubeCoord x i + fluxPrefixMax w l x) with h | h
            · rw [max_eq_right h]
            · rw [max_eq_left h]
              simpa using sq_nonneg (w i * cubeCoord x i + fluxPrefixMax w l x)
          _ = _ := by linarith only [hc]
      _ ≤ _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, cross, mul_zero,
          add_zero, Finset.sum_const, nsmul_eq_mul, List.map_cons, List.sum_cons, mul_add]
        exact add_le_add_left (ih ht) _
```

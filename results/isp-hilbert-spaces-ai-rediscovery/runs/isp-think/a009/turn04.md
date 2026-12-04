```lean
-- For an ℓ¹ target, take L to be the coordinate functionals. This gives
-- uniform approximation of V by finite coordinate truncations, hence also
-- of any proposed polynomial factorization p(S) = VU.
theorem hilbert_factor_uniform_coordinate_tails
    {ι E Y : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (V : E →L[ℂ] Y) (L : ι → Y →L[ℂ] ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hL : ∀ (s : Finset ι) (y : Y), (∑ j ∈ s, ‖L j y‖) ≤ C * ‖y‖)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ s : Finset ι, ∀ t : Finset ι, Disjoint s t →
      ∀ x : E, (∑ j ∈ t, ‖L j (V x)‖) ≤ ε * ‖x‖ := by
  classical
  let f (j : ι) : E →L[ℂ] ℂ := (L j).comp V
  let D := C * ‖V‖
  have hD : 0 ≤ D := mul_nonneg hC (norm_nonneg _)
  have bound (s : Finset ι) (y : E) : (∑ j ∈ s, ‖f j y‖) ≤ D * ‖y‖ := by
    calc
      _ ≤ C * ‖V y‖ := hL s (V y)
      _ ≤ C * (‖V‖ * ‖y‖) := mul_le_mul_of_nonneg_left (V.le_opNorm y) hC
      _ = _ := (mul_assoc ..).symm
  let good (s : Finset ι) (u : E) : Prop :=
    ∀ y : E, ‖inner ℂ u y‖ ≤ ∑ j ∈ s, ‖f j y‖
  let A : Set ℝ := {r | ∃ (s : Finset ι) (u : E), good s u ∧ r = ‖u‖ ^ 2}
  have hnonempty : A.Nonempty := by
    refine ⟨0, ∅, 0, ?_, by simp⟩
    intro y
    simp
  have hb : BddAbove A := by
    refine ⟨D ^ 2, ?_⟩
    rintro _ ⟨s, u, hu, rfl⟩
    have h := (hu u).trans (bound s u)
    have hself : ‖inner ℂ u u‖ = ‖u‖ ^ 2 := by
      simp [inner_self_eq_norm_sq_to_K, norm_pow, Real.norm_eq_abs]
    rw [hself] at h
    apply pow_le_pow_left₀ (norm_nonneg _)
    by_contra! hgt
    have hp : 0 < ‖u‖ := hD.trans_lt hgt
    nlinarith [mul_lt_mul_of_pos_right hgt hp]
  have near : ∃ r ∈ A, sSup A - ε ^ 2 < r := by
    by_contra! hn
    have hh := csSup_le hnonempty hn
    linarith [show 0 < ε ^ 2 by positivity]
  obtain ⟨_, ⟨s, u, hu, rfl⟩, hnear⟩ := near
  refine ⟨s, fun t hst x => ?_⟩
  have small (v : E) (hv : good t v) : ‖v‖ ≤ ε := by
    have hp : good (s ∪ t) (u + v) := by
      intro y
      rw [inner_add_left, Finset.sum_union hst]
      exact (norm_add_le _ _).trans (add_le_add (hu y) (hv y))
    have hm : good (s ∪ t) (u - v) := by
      intro y
      rw [inner_sub_left, Finset.sum_union hst]
      exact (norm_sub_le _ _).trans (add_le_add (hu y) (hv y))
    have bp := le_csSup hb (show ‖u + v‖ ^ 2 ∈ A from ⟨_, _, hp, rfl⟩)
    have bm := le_csSup hb (show ‖u - v‖ ^ 2 ∈ A from ⟨_, _, hm, rfl⟩)
    have par : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
      first
      | exact parallelogram_law_with_norm_sq ℂ u v
      | linarith only [parallelogram_law_with_norm_sq ℂ u v]
      | linarith only [parallelogram_law_with_norm_sq u v]
      | have z : inner ℂ (u + v) (u + v) + inner ℂ (u - v) (u - v) =
            2 * (inner ℂ u u + inner ℂ v v) := by
          simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
          ring
        simp only [inner_self_eq_norm_sq_to_K] at z
        exact_mod_cast z
    have hh : ‖v‖ ^ 2 < ε ^ 2 := by linarith only [bp, bm, par, hnear]
    by_contra! hn
    exact (not_lt_of_ge (pow_le_pow_left₀ hε.le hn.le 2)) hh
  let a (j : ι) : ℂ := (‖f j x‖ : ℂ) / f j x
  have ha (j : ι) : ‖a j‖ ≤ 1 := by
    by_cases hj : f j x = 0
    · simp [a, hj]
    · simp [a, norm_div, Real.norm_eq_abs, (norm_pos_iff.mpr hj).ne']
  have hamul (j : ι) : a j * f j x = (‖f j x‖ : ℂ) := by
    by_cases hj : f j x = 0
    · simp [a, hj]
    · exact div_mul_cancel₀ _ hj
  have evalSum (b : Finset ι) (y : E) :
      (∑ j ∈ b, a j • f j) y = ∑ j ∈ b, a j * f j y := by
    induction b using Finset.induction_on with
    | empty => simp
    | @insert j b hj ih =>
      simp only [Finset.sum_insert hj]
      change a j * f j y + (∑ k ∈ b, a k • f k) y = _
      rw [ih]
  let g : E →L[ℂ] ℂ := ∑ j ∈ t, a j • f j
  let v := (InnerProductSpace.toDual ℂ E).symm g
  have repr (y : E) : inner ℂ v y = ∑ j ∈ t, a j * f j y := by
    change ((InnerProductSpace.toDual ℂ E) v) y = _
    rw [show (InnerProductSpace.toDual ℂ E) v = g from
      (InnerProductSpace.toDual ℂ E).apply_symm_apply _]
    exact evalSum t y
  have hv : good t v := by
    intro y
    rw [repr]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (ha j) (norm_nonneg (f j y))
  have hval : inner ℂ v x = ((∑ j ∈ t, ‖f j x‖ : ℝ) : ℂ) := by
    calc
      _ = ∑ j ∈ t, a j * f j x := repr x
      _ = ∑ j ∈ t, (‖f j x‖ : ℂ) := Finset.sum_congr rfl fun j _ => hamul j
      _ = _ := by push_cast <;> rfl
  have hn : 0 ≤ ∑ j ∈ t, ‖f j x‖ := Finset.sum_nonneg fun j _ => norm_nonneg _
  calc
    (∑ j ∈ t, ‖f j x‖) = ‖inner ℂ v x‖ := by
      rw [hval]
      simp [Real.norm_eq_abs, abs_of_nonneg hn]
    _ ≤ ‖v‖ * ‖x‖ := norm_inner_le_norm _ _
    _ ≤ ε * ‖x‖ := mul_le_mul_of_nonneg_right (small v hv) (norm_nonneg _)
```

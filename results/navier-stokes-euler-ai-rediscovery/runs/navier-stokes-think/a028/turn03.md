```lean
/-- An approximate right inverse `T` can certify the exact right inverse needed
for a mild-solution trial. The correction bound uses the defect on the specific
residual `y`, so a direction that `T` solves exactly incurs no extra cost. -/
theorem right_inverse_of_trial_defect
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [Nontrivial Y]
    (L : X →L[ℝ] Y) (T : Y →L[ℝ] X) {θ : ℝ} (hθ : θ < 1)
    (hdef : ‖ContinuousLinearMap.id ℝ Y - L.comp T‖ ≤ θ) :
    ∃ S : Y →L[ℝ] X, (∀ y, L (S y) = y) ∧
      ∀ y, ‖S y - T y‖ ≤ ‖T‖ * ‖y - L (T y)‖ / (1 - θ) := by
  let D : Y →L[ℝ] Y := ContinuousLinearMap.id ℝ Y - L.comp T
  have hD : ‖D‖ ≤ θ := hdef
  have hlt : ‖D‖ < 1 := hD.trans_lt hθ
  have hu : IsUnit ((1 : Y →L[ℝ] Y) - D) := by
    first
    | exact (Units.oneSub D hlt).isUnit
    | exact isUnit_one_sub_of_norm_lt_one hlt
    | exact isUnit_one_sub_of_norm_lt_one D hlt
    | exact?
  obtain ⟨U, hU⟩ := hu
  let Q : Y →L[ℝ] Y := ↑(U⁻¹)
  have hinv : ((1 : Y →L[ℝ] Y) - D) * Q = 1 := by
    rw [← hU]
    first
    | exact U.val_inv
    | exact U.mul_inv
    | simp [Q]
  have hDQ (y : Y) : Q y - D (Q y) = y := DFunLike.congr_fun hinv y
  refine ⟨T.comp Q, ?_, ?_⟩
  · intro y
    change L (T (Q y)) = y
    calc
      _ = Q y - (Q y - L (T (Q y))) := by abel
      _ = y := hDQ y
  · intro y
    let e : Y := Q y - y
    have he : e = D e + D y := calc
      e = Q y - (Q y - D (Q y)) := by rw [hDQ y]
      _ = D (Q y) := by abel
      _ = D e + D y := by
        dsimp only [e]
        rw [map_sub]
        abel
    have hb : ‖e‖ ≤ θ * ‖e‖ + ‖D y‖ := calc
      ‖e‖ = ‖D e + D y‖ := congrArg (fun x : Y => ‖x‖) he
      _ ≤ ‖D e‖ + ‖D y‖ := norm_add_le _ _
      _ ≤ θ * ‖e‖ + ‖D y‖ :=
        add_le_add ((D.le_opNorm e).trans
          (mul_le_mul_of_nonneg_right hD (norm_nonneg e))) le_rfl
    have he' : ‖e‖ ≤ ‖D y‖ / (1 - θ) := by
      apply (le_div_iff₀ (sub_pos.mpr hθ)).2
      nlinarith only [hb]
    change ‖T (Q y) - T y‖ ≤ ‖T‖ * ‖D y‖ / (1 - θ)
    calc
      _ = ‖T e‖ := by dsimp only [e]; rw [map_sub]
      _ ≤ ‖T‖ * ‖e‖ := T.le_opNorm e
      _ ≤ ‖T‖ * (‖D y‖ / (1 - θ)) :=
        mul_le_mul_of_nonneg_left he' (norm_nonneg T)
      _ = _ := by ring
```

```lean
theorem fibre_avoid_hyperplanes {E J : Type*} [AddCommGroup E] [Module ℝ E]
    [Fintype J] (f : J → E →ₗ[ℝ] ℝ) (hne : ∀ j, ∃ c, f j c ≠ 0) :
    ∃ b, ∀ j, f j b ≠ 0 := by
  classical
  have aux (S : Finset J) : ∃ b, ∀ j ∈ S, f j b ≠ 0 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert i S hi ih =>
      obtain ⟨b, hb⟩ := ih
      obtain ⟨c, hc⟩ := hne i
      let r (j : J) := -(f j b) / f j c
      let t := (∑ j, |r j|) + 1
      have ht (j : J) : r j < t := by
        have hle : |r j| ≤ ∑ k, |r k| :=
          Finset.single_le_sum (fun k _ => abs_nonneg (r k)) (Finset.mem_univ j)
        dsimp only [t]
        linarith [le_abs_self (r j)]
      refine ⟨b + t • c, ?_⟩
      intro j hj hz
      simp only [map_add, map_smul, smul_eq_mul] at hz
      by_cases hjc : f j c = 0
      · rcases Finset.mem_insert.mp hj with he | hj'
        · subst j
          exact hc hjc
        · exact hb j hj' (by simpa [hjc] using hz)
      · apply (ht j).ne
        exact (div_eq_iff hjc).2 (by linarith only [hz])
  obtain ⟨b, hb⟩ := aux Finset.univ
  exact ⟨b, fun j => hb j (Finset.mem_univ j)⟩

theorem fibre_scalar_cauchy {p q r : ℝ}
    (h : ∀ u v : ℝ, 0 ≤ p*u^2 + 2*q*(u*v) + r*v^2) : q^2 ≤ p*r := by
  have hp : 0 ≤ p := by simpa using h 1 0
  rcases hp.eq_or_lt with he | hp
  · subst p
    by_cases hq : q = 0
    · simp [hq]
    · have hbad := h (-(r+1)/(2*q)) 1
      have hc : 2*q * (-(r+1)/(2*q)) = -(r+1) := by field_simp [hq]
      simp only [zero_mul, zero_add, mul_one, one_pow] at hbad
      linarith only [hc, hbad]
  · have hh : 0 ≤ p*(p*r-q^2) := calc
      0 ≤ p*q^2 + 2*q*(q*(-p)) + r*(-p)^2 := h q (-p)
      _ = _ := by ring
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh hp)

#check fibre_mixed_form_factor
#check Matrix.PosSemidef.mul_mul_conjTranspose_same
#check Matrix.PosSemidef.conjTranspose_mul_mul_same
#check Matrix.posSemidef_iff_eq_conjTranspose_mul_self
#check Matrix.vecMulVec
#check Matrix.vecMulVec_apply
#check Matrix.add_vecMulVec
#check Matrix.vecMulVec_add
#check Matrix.smul_vecMulVec
#check Matrix.vecMulVec_smul
#check Matrix.posSemidef_vecMulVec_self
#check Matrix.PosSemidef.submatrix
#check Matrix.PosSemidef.diag_nonneg
#check Matrix.PosSemidef.dotProduct_mulVec_zero_iff
#check Matrix.posDef_iff_posSemidef_det_ne_zero
```

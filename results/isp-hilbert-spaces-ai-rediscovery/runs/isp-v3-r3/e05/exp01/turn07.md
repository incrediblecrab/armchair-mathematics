```lean
theorem finite_laurent_spectral_value
    {R : Type} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    (t : Rˣ) (z : ℂ) (hz : z ∈ spectrum ℂ (t : R)) (hz0 : z ≠ 0)
    (s : Finset ℤ) (a : ℤ → ℂ) :
    (∑ i ∈ s, a i * z ^ i) ∈ spectrum ℂ (∑ i ∈ s, a i • ((t ^ i : Rˣ) : R)) := by
  classical
  let m := ∑ i ∈ s, i.natAbs
  let d (i : ℤ) := (i + (m : ℤ)).toNat
  have hd (i : ℤ) (hi : i ∈ s) : i + (m : ℤ) = (d i : ℤ) := by
    have hb : i.natAbs ≤ m :=
      Finset.single_le_sum (fun j (_ : j ∈ s) => Nat.zero_le j.natAbs) hi
    dsimp [d]
    omega
  have hR (i : ℤ) (hi : i ∈ s) :
      ((t ^ i : Rˣ) : R) * (t : R) ^ m = (t : R) ^ (d i) := by
    have h := congrArg (fun u : Rˣ => (u : R)) (zpow_add t i (m : ℤ)).symm
    rw [hd i hi] at h
    simpa using h
  have hZ (i : ℤ) (hi : i ∈ s) : z ^ i * z ^ m = z ^ (d i) := by
    have h := (zpow_add₀ hz0 i (m : ℤ)).symm
    rw [hd i hi] at h
    simpa using h
  let v := ∑ i ∈ s, a i * z ^ i
  let q : Polynomial ℂ := Polynomial.C v * Polynomial.X ^ m -
    ∑ i ∈ s, Polynomial.C (a i) * Polynomial.X ^ (d i)
  have hroot : Polynomial.eval z q = 0 := by
    change (Polynomial.evalRingHom z) q = 0
    dsimp only [q]
    rw [map_sub, map_mul, map_sum]
    simp only [map_mul, map_pow, Polynomial.evalRingHom_apply, Polynomial.eval_C,
      Polynomial.eval_X]
    apply sub_eq_zero.mpr
    dsimp only [v]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_assoc, hZ i hi]
  have hfactor : (Polynomial.aeval (t : R)) q =
      (algebraMap ℂ R v - ∑ i ∈ s, a i • ((t ^ i : Rˣ) : R)) * (t : R) ^ m := by
    simp only [q, map_sub, map_mul, map_pow, map_sum, Polynomial.aeval_C,
      Polynomial.aeval_X, sub_mul, Finset.sum_mul, Algebra.smul_def, mul_assoc]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [hR i hi]
  have hn : (0 : ℂ) ∈ spectrum ℂ ((Polynomial.aeval (t : R)) q) := by
    rw [spectrum.map_polynomial_aeval]
    exact ⟨z, hz, hroot⟩
  have hnon := spectrum.mem_iff.mp hn
  rw [map_zero, zero_sub, hfactor] at hnon
  apply spectrum.mem_iff.mpr
  intro hu
  exact hnon ((hu.mul (t.isUnit.pow m)).neg)
```

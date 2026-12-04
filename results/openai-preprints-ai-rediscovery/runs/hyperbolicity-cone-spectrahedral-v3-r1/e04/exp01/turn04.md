```lean
open scoped BigOperators
open Matrix

theorem er_unitary_psd_iff {m : Type} [Fintype m] [DecidableEq m]
    (U : ↥(unitary (Matrix m m ℝ))) (D : Matrix m m ℝ) :
    (((Unitary.conjStarAlgAut ℝ (Matrix m m ℝ)) U) D).PosSemidef ↔ D.PosSemidef := by
  let V : Matrix m m ℝ := U
  have hv : star V * V = 1 := U.property.1
  constructor
  · intro h
    have H := h.conjTranspose_mul_mul_same V
    change (star V * (V * D * star V) * V).PosSemidef at H
    have he : star V * (V * D * star V) * V = (star V * V) * D * (star V * V) := by
      simp only [mul_assoc]
    simpa only [he, hv, one_mul, mul_one] using H
  · intro h
    exact h.mul_mul_conjTranspose_same V

theorem er_threshold {m : Type} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.IsHermitian) (t : ℝ) :
    (t • (1 : Matrix m m ℝ) - A).PosSemidef ↔ ∀ i, hA.eigenvalues i ≤ t := by
  let f := (Unitary.conjStarAlgAut ℝ (Matrix m m ℝ)) hA.eigenvectorUnitary
  have hd : f (diagonal hA.eigenvalues) = A := hA.spectral_theorem.symm
  have hc : diagonal (fun _ : m => t) = t • (1 : Matrix m m ℝ) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.diagonal, Matrix.one_apply, h]
  have he : f (diagonal (fun i => t - hA.eigenvalues i)) = t • 1 - A := by
    rw [← Matrix.diagonal_sub (fun _ : m => t) hA.eigenvalues, map_sub, hc,
      map_smul, map_one, hd]
  rw [← he, er_unitary_psd_iff, Matrix.posSemidef_diagonal_iff]
  simp only [sub_nonneg]

theorem er_axis_trace {m : Type} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.PosSemidef) {a : ℝ}
    (ht : ∀ t : ℝ, (t • (1 : Matrix m m ℝ) - A).PosSemidef → a ≤ t) :
    a ≤ A.trace := by
  apply ht
  rw [er_threshold hA.isHermitian, hA.isHermitian.trace_eq_sum_eigenvalues]
  intro i
  exact Finset.single_le_sum (fun j _ => hA.eigenvalues_nonneg j) (Finset.mem_univ i)

theorem er_normalized_size {ι m : Type} [Fintype ι] [Fintype m] [DecidableEq m]
    (A : ι → Matrix m m ℝ) (hA : ∀ i, (A i).PosSemidef) (hs : ∑ i, A i = 1)
    (a : ι → ℝ)
    (ht : ∀ i (t : ℝ), (t • (1 : Matrix m m ℝ) - A i).PosSemidef → a i ≤ t) :
    ∑ i, a i ≤ (Fintype.card m : ℝ) := by
  calc ∑ i, a i ≤ ∑ i, (A i).trace := Finset.sum_le_sum fun i _ => er_axis_trace (hA i) (ht i)
       _ = (∑ i, A i).trace := (Matrix.trace_sum _ _).symm
       _ = _ := by simp [hs]

theorem er_eval_line {ι : Type} (p : MvPolynomial ι ℝ) (e x : ι → ℝ) (s : ℂ) :
    Polynomial.aeval s (linePolynomial p e x) =
      MvPolynomial.eval₂ (algebraMap ℝ ℂ) (fun i => (e i : ℂ)*s - x i) p := by
  change (Polynomial.aeval s).toRingHom ((MvPolynomial.eval₂Hom _ _) p) = _
  rw [MvPolynomial.map_eval₂Hom]
  congr 1 <;> ext <;> simp

#check MvPolynomial.isHomogeneous_iff
#check MvPolynomial.IsHomogeneous.eq_degree
#check MvPolynomial.IsHomogeneous.map
#check MvPolynomial.eval₂_map
#check Finset.prod_ite_eq'
#check Finset.sum_filter
#check MvPolynomial.eval₂_eq
#check MvPolynomial.eval₂Hom_C
#check Complex.ofReal_injective
```

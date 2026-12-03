```lean
def linearCoords {I J : Type} [Fintype J] (T : I → J → ℝ) (x : J → ℝ) : I → ℝ :=
  fun i => ∑ j, T i j * x j

noncomputable def linearSubst {I J : Type} [Fintype J] (T : I → J → ℝ) :
    MvPolynomial I ℝ →+* MvPolynomial J ℝ :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i => ∑ j, MvPolynomial.C (T i j) * MvPolynomial.X j)

theorem linePolynomial_linearSubst {I J : Type} [Fintype J] (T : I → J → ℝ)
    (p : MvPolynomial I ℝ) (e x : J → ℝ) :
    linePolynomial (linearSubst T p) e x =
      linePolynomial p (linearCoords T e) (linearCoords T x) := by
  classical
  let L {S : Type} (u v : S → ℝ) : MvPolynomial S ℝ →+* Polynomial ℝ :=
    MvPolynomial.eval₂Hom Polynomial.C
      (fun i => Polynomial.C (u i) * Polynomial.X - Polynomial.C (v i))
  have hh : (L e x).comp (linearSubst T) = L (linearCoords T e) (linearCoords T x) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [L, linearSubst]
    · intro i
      simp [L, linearSubst, linearCoords, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib,
        mul_assoc]
  exact DFunLike.congr_fun hh p

theorem hyperbolicityCone_linearSubst {I J : Type} [Fintype J] (T : I → J → ℝ)
    (p : MvPolynomial I ℝ) (e : J → ℝ) :
    hyperbolicityCone (linearSubst T p) e =
      linearCoords T ⁻¹' hyperbolicityCone p (linearCoords T e) := by
  ext x
  simp only [Set.mem_preimage, hyperbolicityCone, Set.mem_ofPred_eq, linePolynomial_linearSubst]

theorem isSpectrahedral_linearPreimage {I J : Type} [Fintype I] [Fintype J]
    (T : I → J → ℝ) {K : Set (I → ℝ)} (h : IsSpectrahedral K) :
    IsSpectrahedral (linearCoords T ⁻¹' K) := by
  classical
  obtain ⟨N, hN, A, hA, hK⟩ := h
  let B (j : J) : Matrix (Fin N) (Fin N) ℝ := ∑ i, T i j • A i
  have hsym (j : J) : (B j).IsSymm := by
    change (B j).transpose = B j
    apply Matrix.ext
    intro a b
    change (B j) b a = (B j) a b
    simp only [B, Matrix.sum_apply, Matrix.smul_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [show A i b a = A i a b from congrFun (congrFun (hA i) a) b]
  have hsum (x : J → ℝ) :
      (∑ i, linearCoords T x i • A i) = ∑ j, x j • B j := by
    simp only [linearCoords, B, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  refine ⟨N, hN, B, hsym, ?_⟩
  rw [hK]
  apply Set.ext
  intro x
  change (∑ i, linearCoords T x i • A i).PosSemidef ↔ (∑ j, x j • B j).PosSemidef
  rw [hsum]

theorem isSpectrahedral_linearSubst {I J : Type} [Fintype I] [Fintype J]
    (T : I → J → ℝ) (p : MvPolynomial I ℝ) (e : J → ℝ)
    (h : IsSpectrahedral (hyperbolicityCone p (linearCoords T e))) :
    IsSpectrahedral (hyperbolicityCone (linearSubst T p) e) := by
  rw [hyperbolicityCone_linearSubst]
  exact isSpectrahedral_linearPreimage T h
```

```lean
noncomputable def splitSlice {ι : Type} [DecidableEq ι] (i : ι) (v : ι → ℂ) :
    MvPolynomial ι ℝ →+* Polynomial ℂ :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Complex.ofRealHom)
    (fun j => if j = i then Polynomial.X else Polynomial.C (v j))

theorem splitSlice_eval {ι : Type} [DecidableEq ι] (i : ι) (v : ι → ℂ)
    (p : MvPolynomial ι ℝ) (z : ℂ) :
    (splitSlice i v p).eval z =
      MvPolynomial.eval₂Hom Complex.ofRealHom (Function.update v i z) p := by
  induction p using MvPolynomial.induction_on
  · simp [splitSlice]
  · rename_i p q hp hq
    simp only [map_add, Polynomial.eval_add, hp, hq]
  · rename_i p j hp
    simp only [map_mul, Polynomial.eval_mul, hp]
    congr 1
    by_cases h : j = i <;> simp [splitSlice, h, Function.update]

theorem splitSlice_pderiv {ι : Type} [DecidableEq ι] (i : ι) (v : ι → ℂ)
    (p : MvPolynomial ι ℝ) :
    splitSlice i v (MvPolynomial.pderiv i p) = (splitSlice i v p).derivative := by
  induction p using MvPolynomial.induction_on
  · simp [splitSlice]
  · rename_i p q hp hq
    simp only [map_add, Polynomial.derivative_add, hp, hq]
  · rename_i p j hp
    have hX : splitSlice i v (MvPolynomial.pderiv i (MvPolynomial.X j)) =
        (splitSlice i v (MvPolynomial.X j)).derivative := by
      by_cases h : j = i
      · subst j
        simp [splitSlice, MvPolynomial.pderiv_X]
      · simp [splitSlice, MvPolynomial.pderiv_X, h, Ne.symm h]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hp, hX,
      Polynomial.derivative_mul] <;> ring

noncomputable def splitLift {ι : Type} [DecidableEq ι] (i : ι) (m : ℕ)
    (p : MvPolynomial ι ℝ) : MvPolynomial (Option ι) ℝ :=
  MvPolynomial.rename some p +
    MvPolynomial.C (m : ℝ)⁻¹ * (MvPolynomial.X none - MvPolynomial.X (some i)) *
      MvPolynomial.rename some (MvPolynomial.pderiv i p)

theorem splitLift_diag {ι : Type} [DecidableEq ι] (i : ι) (m : ℕ)
    (p : MvPolynomial ι ℝ) :
    MvPolynomial.rename (fun o : Option ι => o.elim i id) (splitLift i m p) = p := by
  simp [splitLift, MvPolynomial.rename_rename, Function.comp_def]

theorem splitLift_eval {ι : Type} [DecidableEq ι] (i : ι) (m : ℕ)
    (p : MvPolynomial ι ℝ) (v : Option ι → ℂ) :
    MvPolynomial.eval₂Hom Complex.ofRealHom v (splitLift i m p) =
      let q := splitSlice i (v ∘ some) p
      q.eval (v (some i)) + (v none - v (some i)) * q.derivative.eval (v (some i)) / (m : ℂ) := by
  have he (f : MvPolynomial ι ℝ) :
      MvPolynomial.eval₂Hom Complex.ofRealHom v (MvPolynomial.rename some f) =
        MvPolynomial.eval₂Hom Complex.ofRealHom (v ∘ some) f := by
    change MvPolynomial.eval₂ _ _ _ = MvPolynomial.eval₂ _ _ _
    rw [MvPolynomial.eval₂_rename]
  have hs (f : MvPolynomial ι ℝ) :
      (splitSlice i (v ∘ some) f).eval (v (some i)) =
        MvPolynomial.eval₂Hom Complex.ofRealHom (v ∘ some) f := by
    rw [splitSlice_eval]
    have hu : Function.update (v ∘ some) i (v (some i)) = v ∘ some := by
      ext j
      by_cases h : j = i <;> simp [h, Function.update]
    rw [hu]
  dsimp only
  rw [← splitSlice_pderiv, hs, hs]
  simp only [splitLift, map_add, map_mul, map_sub, he]
  simp [div_eq_mul_inv] <;> ring

#check MvPolynomial.as_sum
#check MvPolynomial.degreeOf_le_iff
#check MvPolynomial.le_degreeOf_of_mem_support
#check MvPolynomial.eval₂_monomial
#check Finsupp.prod_erase_mul
#check Polynomial.natDegree_sum_le_of_forall_le
#check Polynomial.natDegree_finset_sum_le
#check MvPolynomial.IsHomogeneous.pderiv
#check MvPolynomial.IsHomogeneous.rename
```

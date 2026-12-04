```lean
open scoped Polynomial
open MvPolynomial

abbrev MatePlane := MvPolynomial (Fin 2) ℂ[X]
abbrev MateTri := MvPolynomial (Fin 3) ℂ

noncomputable def mateExpand : MateTri →ₐ[ℂ] MatePlane :=
  aeval (Fin.cases (C Polynomial.X) (fun j : Fin 2 => X j))

theorem mateExpand_base : mateExpand (X 0) = C Polynomial.X := aeval_X _ _

theorem mateExpand_succ (j : Fin 2) : mateExpand (X j.succ) = X j := aeval_X _ _

noncomputable def mateBase : ℂ[X] →ₐ[ℂ] MateTri := Polynomial.aeval (X 0)

noncomputable def mateFlatten : MatePlane →ₐ[ℂ] MateTri :=
  { MvPolynomial.eval₂Hom mateBase.toRingHom (fun j : Fin 2 => X j.succ) with
    commutes' := fun c => by
      change MvPolynomial.eval₂ mateBase.toRingHom (fun j : Fin 2 => X j.succ)
        (C (Polynomial.C c)) = C c
      rw [MvPolynomial.eval₂_C]
      exact mateBase.commutes c }

theorem mateFlatten_base (r : ℂ[X]) : mateFlatten (C r) = mateBase r := by
  change MvPolynomial.eval₂ mateBase.toRingHom _ (C r) = _
  rw [MvPolynomial.eval₂_C]
  rfl

theorem mateFlatten_X (i : Fin 2) : mateFlatten (X i) = X i.succ := by
  change MvPolynomial.eval₂ mateBase.toRingHom _ (X i) = _
  rw [MvPolynomial.eval₂_X]

theorem mateExpand_coeff (r : ℂ[X]) : mateExpand (mateBase r) = C r := by
  let c : ℂ[X] →ₐ[ℂ] MatePlane := IsScalarTower.toAlgHom ℂ ℂ[X] MatePlane
  have he : mateExpand.comp mateBase = c := by
    apply Polynomial.algHom_ext
    change mateExpand (mateBase Polynomial.X) = C Polynomial.X
    rw [show mateBase Polynomial.X = X 0 from Polynomial.aeval_X _, mateExpand_base]
  exact DFunLike.congr_fun he r

noncomputable def mateStackEquiv : MatePlane ≃ₐ[ℂ] MateTri := by
  apply AlgEquiv.ofAlgHom mateFlatten mateExpand
  · apply MvPolynomial.algHom_ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change mateFlatten (mateExpand (X 0)) = X 0
      rw [mateExpand_base, mateFlatten_base]
      exact Polynomial.aeval_X _
    · change mateFlatten (mateExpand (X j.succ)) = X j.succ
      rw [mateExpand_succ, mateFlatten_X]
  · apply AlgHom.ext
    intro p
    change mateExpand (mateFlatten p) = p
    induction p using MvPolynomial.induction_on with
    | C r => rw [mateFlatten_base, mateExpand_coeff]
    | add f g hf hg => rw [map_add, map_add, hf, hg]
    | mul_X f i hf => rw [map_mul, map_mul, hf, mateFlatten_X, mateExpand_succ]

theorem mate_coordinate_of_relative (F : MvPolynomial (Fin 3) ℂ)
    (e : MatePlane ≃ₐ[ℂ[X]] MatePlane) (he : e (X 0) = mateExpand F) :
    IsCoordinate 3 F := by
  let T := mateStackEquiv
  refine ⟨(T.symm.trans (e.restrictScalars ℂ)).trans T, (0 : Fin 2).succ, ?_⟩
  change T (e (mateExpand (X (0 : Fin 2).succ))) = F
  rw [mateExpand_succ, he]
  exact T.apply_symm_apply F

theorem mate_generic_good_open
    (θ : MatePlane →ₐ[ℂ[X]] MatePlane)
    (hg : ∀ i : Fin 2, ∃ d : ℂ[X], d ≠ 0 ∧ C d * X i ∈ θ.range) :
    ∃ b : ℂ[X], b ≠ 0 ∧ ∀ a : ℂ, b.eval a ≠ 0 →
      ∃ e : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ,
        ∀ i : Fin 2, e (X i) = MvPolynomial.map (Polynomial.evalRingHom a) (θ (X i)) := by
  choose d hd p hp using hg
  have eqn (i : Fin 2) : θ (p i) = C (d i) * X i := hp i
  refine ⟨d 0 * d 1, mul_ne_zero (hd 0) (hd 1), ?_⟩
  intro a ha
  have hd' (i : Fin 2) : (d i).eval a ≠ 0 := by
    rw [Polynomial.eval_mul] at ha
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
    rcases hi with h | h <;> subst i
    · exact left_ne_zero_of_mul ha
    · exact right_ne_zero_of_mul ha
  let M := MvPolynomial.map (σ := Fin 2) (Polynomial.evalRingHom a)
  let U : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
    aeval (fun i => M (θ (X i)))
  have ux (i : Fin 2) : U (X i) = M (θ (X i)) := aeval_X _ _
  have mx (i : Fin 2) : M (X i) = X i := by simp [M]
  have mc (c : ℂ[X]) : M (C c) = C (c.eval a) := by simp [M]
  have tc (c : ℂ[X]) : θ (C c) = C c := θ.commutes c
  have uc (c : ℂ) : U (C c) = C c := U.commutes c
  have natl (f : MatePlane) : U (M f) = M (θ f) := by
    induction f using MvPolynomial.induction_on with
    | C c => rw [tc, mc, uc]
    | add f g hf hg => simp only [map_add, hf, hg]
    | mul_X f i hf => simp only [map_mul, hf, mx, ux]
  have pre (i : Fin 2) : X i ∈ U.range := by
    refine ⟨C ((d i).eval a)⁻¹ * M (p i), ?_⟩
    change U (C ((d i).eval a)⁻¹ * M (p i)) = X i
    rw [map_mul, uc, natl, eqn, map_mul, mc, mx, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ (hd' i), map_one, one_mul]
  have hs : Function.Surjective U := by
    intro f
    change f ∈ U.range
    induction f using MvPolynomial.induction_on with
    | C c => exact U.range.algebraMap_mem c
    | add f g hf hg => exact U.range.add_mem hf hg
    | mul_X f i hf => exact U.range.mul_mem hf (pre i)
  exact ⟨AlgEquiv.ofBijective U ⟨Problem.pencil_hopfian U.toRingHom hs, hs⟩, ux⟩
```

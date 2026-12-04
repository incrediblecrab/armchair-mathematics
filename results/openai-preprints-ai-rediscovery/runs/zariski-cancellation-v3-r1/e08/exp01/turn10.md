```lean
namespace PlaneTower

noncomputable section

abbrev B (R : Type) [CommRing R] := MvPolynomial Bool R
abbrev T (R : Type) [CommRing R] := Polynomial (Polynomial R)

variable (R : Type) [CommRing R]

private def toTower : B R →ₐ[R] T R :=
  MvPolynomial.aeval (fun i : Bool => cond i Polynomial.X (Polynomial.C Polynomial.X))

private def fromTower : T R →ₐ[R] B R :=
  Polynomial.eval₂AlgHom (Polynomial.aeval (MvPolynomial.X false))
    (MvPolynomial.X true) (fun _ => Commute.all _ _)

theorem toTower_false :
    toTower R (MvPolynomial.X false) = Polynomial.C Polynomial.X :=
  MvPolynomial.aeval_X _ _

theorem toTower_true : toTower R (MvPolynomial.X true) = Polynomial.X :=
  MvPolynomial.aeval_X _ _

private theorem fromTower_C (p : Polynomial R) :
    fromTower R (Polynomial.C p) = Polynomial.aeval (MvPolynomial.X false) p := by
  simp [fromTower, Polynomial.eval₂AlgHom_apply]

private theorem fromTower_X : fromTower R Polynomial.X = MvPolynomial.X true := by
  simp [fromTower, Polynomial.eval₂AlgHom_apply]

def boolTower : B R ≃ₐ[R] T R := by
  refine AlgEquiv.ofAlgHom (toTower R) (fromTower R) ?_ ?_
  · apply Polynomial.algHom_ext'
    · apply Polynomial.algHom_ext'
      · apply AlgHom.ext
        intro c
        exact ((toTower R).comp (fromTower R)).commutes c
      · change toTower R (fromTower R (Polynomial.C Polynomial.X)) = Polynomial.C Polynomial.X
        rw [fromTower_C, Polynomial.aeval_X, toTower_false]
    · change toTower R (fromTower R Polynomial.X) = Polynomial.X
      rw [fromTower_X, toTower_true]
  · apply MvPolynomial.algHom_ext
    intro i
    cases i
    · change fromTower R (toTower R (MvPolynomial.X false)) = MvPolynomial.X false
      rw [toTower_false, fromTower_C, Polynomial.aeval_X]
    · change fromTower R (toTower R (MvPolynomial.X true)) = MvPolynomial.X true
      rw [toTower_true, fromTower_X]

@[simp] theorem boolTower_false :
    boolTower R (MvPolynomial.X false) = Polynomial.C Polynomial.X := toTower_false R

@[simp] theorem boolTower_true : boolTower R (MvPolynomial.X true) = Polynomial.X :=
  toTower_true R

def swap : T R ≃ₐ[R] T R :=
  (boolTower R).symm.trans ((MvPolynomial.renameEquiv R (Equiv.swap false true)).trans
    (boolTower R))

@[simp] theorem swap_X : swap R Polynomial.X = Polynomial.C Polynomial.X := by
  change boolTower R ((MvPolynomial.renameEquiv R (Equiv.swap false true))
    ((boolTower R).symm Polynomial.X)) = Polynomial.C Polynomial.X
  have h : (boolTower R).symm Polynomial.X = MvPolynomial.X true :=
    (boolTower R).symm_apply_eq.mpr (boolTower_true R).symm
  rw [h]
  simp

@[simp] theorem swap_CX : swap R (Polynomial.C Polynomial.X) = Polynomial.X := by
  change boolTower R ((MvPolynomial.renameEquiv R (Equiv.swap false true))
    ((boolTower R).symm (Polynomial.C Polynomial.X))) = Polynomial.X
  have h : (boolTower R).symm (Polynomial.C Polynomial.X) = MvPolynomial.X false :=
    (boolTower R).symm_apply_eq.mpr (boolTower_false R).symm
  rw [h]
  simp

theorem eval_CX (p : Polynomial R) :
    Polynomial.aeval (Polynomial.C Polynomial.X : T R) p = Polynomial.C p := by
  let f : Polynomial R →ₐ[R] T R := Polynomial.CAlgHom
  have h : Polynomial.aeval (Polynomial.C Polynomial.X : T R) = f := by
    apply Polynomial.algHom_ext'
    · apply AlgHom.ext
      intro c
      exact ((Polynomial.aeval (Polynomial.C Polynomial.X : T R)).commutes c).trans
        (f.commutes c).symm
    · exact Polynomial.aeval_X _
  exact DFunLike.congr_fun h p

end
end PlaneTower

#check Polynomial.mapAlgEquiv_apply
#check Polynomial.map_C
#check Polynomial.map_X
#check MvPolynomial.uniqueAlgEquiv
#check Polynomial.C_ne_zero
#check Polynomial.C_injective
#check AlgEquiv.symm_apply_eq
```

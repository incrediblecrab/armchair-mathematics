```lean
open MvPolynomial

noncomputable section

abbrev PencilRing (A : Type*) [CommRing A] := MvPolynomial (Fin 3) A

def pencilF {A : Type*} [CommRing A] : PencilRing A := X 0 + X 1 ^ 2

def pencilY {A : Type*} [CommRing A] (u : PencilRing A) : PencilRing A :=
  X 1 + 2 * u * pencilF - u ^ 2

def repairedHom {A : Type*} [CommRing A] (u : PencilRing A) :
    PencilRing A →ₐ[A] PencilRing A :=
  aeval ![pencilF - u - pencilY u ^ 2, pencilY u, X 2]

theorem repaired_translates {A : Type*} [CommRing A] (u : PencilRing A) :
    repairedHom u pencilF = pencilF - u := by
  simp [pencilF, repairedHom]

theorem repaired_fixes_lift {A : Type*} [CommRing A] (u : PencilRing A) :
    repairedHom u (X 1 + pencilF ^ 2) = X 1 + pencilF ^ 2 := by
  rw [map_add, map_pow, repaired_translates]
  simp [repairedHom, pencilY]
  ring

theorem repaired_at_graph {A : Type*} [CommRing A] :
    repairedHom (pencilF : PencilRing A) =
      aeval ![-(X 1 + pencilF ^ 2) ^ 2, X 1 + pencilF ^ 2, X 2] := by
  have h : pencilY (pencilF : PencilRing A) = X 1 + pencilF ^ 2 := by
    unfold pencilY
    ring
  simp [repairedHom, h]

theorem repaired_at_zero {A : Type*} [CommRing A] :
    repairedHom (0 : PencilRing A) = AlgHom.id A _ := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [repairedHom, pencilY, pencilF]

theorem repaired_composition {A : Type*} [CommRing A] (u v : A) :
    (repairedHom (C u)).comp (repairedHom (C v)) =
      repairedHom (C (u + v)) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [AlgHom.comp_apply, repairedHom, pencilY, pencilF] <;> ring

#check AlgEquiv.ofAlgHom
#check Polynomial.irreducible_C
#check Polynomial.dvd_iff_isRoot
#check Polynomial.isUnit_iff
#check Polynomial.not_isUnit_X_sub_C
#check Irreducible.isUnit_or_isUnit
#check MulEquiv.irreducible_iff

end
```

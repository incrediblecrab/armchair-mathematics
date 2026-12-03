import Mathlib

namespace Problem

def IsCoordinate (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ (φ : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) (i : Fin n), φ (MvPolynomial.X i) = F

def QuotientIsPolynomialRing (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  Nonempty ((MvPolynomial (Fin n) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin (n - 1)) ℂ)

def P : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ F : MvPolynomial (Fin n) ℂ, QuotientIsPolynomialRing n F → IsCoordinate n F


-- from e03/library/l00
namespace Problem

open MvPolynomial

theorem lowDegree_unit_residue {n : ℕ} {F G : MvPolynomial (Fin n) ℂ}
    (hF : QuotientIsPolynomialRing n F) (hdeg : G.totalDegree < F.totalDegree)
    (hu : IsUnit (Ideal.Quotient.mk (Ideal.span {F}) G)) :
    ∃ a : ℂ, IsUnit a ∧ G = C a := by
  obtain ⟨e⟩ := hF
  let ψ := e.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ (Ideal.span {F}))
  have hu' : IsUnit (ψ G) := hu.map e.toAlgHom
  obtain ⟨ha, hd⟩ := isUnit_iff_totalDegree_of_isReduced.mp hu'
  obtain ⟨a, ha, he⟩ : ∃ a : ℂ, IsUnit a ∧ ψ G = C a :=
    ⟨_, ha, totalDegree_eq_zero_iff_eq_C.mp hd⟩
  refine ⟨a, ha, ?_⟩
  have hres : Ideal.Quotient.mk (Ideal.span {F}) G =
      Ideal.Quotient.mk (Ideal.span {F}) (C a) :=
    e.injective (he.trans (ψ.commutes a).symm)
  obtain ⟨Q, hQ⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hres)
  by_contra hne
  have hs := sub_ne_zero.mpr hne
  have hf : F ≠ 0 := fun h => hs (by rw [hQ, h, zero_mul])
  have hq : Q ≠ 0 := fun h => hs (by rw [hQ, h, mul_zero])
  have hle := totalDegree_sub G (C a)
  rw [hQ, totalDegree_mul_of_isDomain hf hq, totalDegree_C] at hle
  omega

theorem quotientPolynomial_totalDegree_pos {n : ℕ} (hn : 1 ≤ n)
    {F : MvPolynomial (Fin n) ℂ} (hF : QuotientIsPolynomialRing n F) :
    0 < F.totalDegree := by
  obtain ⟨e⟩ := hF
  by_contra h
  obtain ⟨a, ha⟩ : ∃ a : ℂ, F = C a :=
    ⟨_, totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_not_pos h)⟩
  by_cases hc : a = 0
  · have hzero : F = 0 := ha.trans (by rw [hc, map_zero])
    have hI : Ideal.span {F} = ⊥ := by rw [hzero, Ideal.span_singleton_zero]
    let q := Ideal.Quotient.mkₐ ℂ (Ideal.span {F})
    have hbij : Function.Bijective q := by
      refine ⟨?_, Ideal.Quotient.mk_surjective⟩
      intro x y hxy
      have hm : x - y ∈ Ideal.span {F} := Ideal.Quotient.eq.mp hxy
      rw [hI, Ideal.mem_bot] at hm
      exact sub_eq_zero.mp hm
    have hdim := ((AlgEquiv.ofBijective q hbij).trans e).trdeg_eq
    have dim (m : ℕ) : Algebra.trdeg ℂ (MvPolynomial (Fin m) ℂ) = (m : Cardinal) := by
      simpa only [Cardinal.mk_fin] using
        (IsTranscendenceBasis.mvPolynomial (Fin m) ℂ).cardinalMk_eq_trdeg.symm
    rw [dim n, dim (n - 1)] at hdim
    have he : n = n - 1 := by exact_mod_cast hdim
    omega
  · have hu : IsUnit F := ha.symm ▸ (isUnit_iff_ne_zero.mpr hc).map (C (σ := Fin n))
    have hp := (Ideal.Quotient.isDomain_iff_prime (Ideal.span {F})).mp
      (Function.Injective.isDomain e e.injective)
    exact hp.ne_top (Ideal.span_singleton_eq_top.mpr hu)

theorem allFibers_irreducible {n : ℕ} (hn : 1 ≤ n) {F : MvPolynomial (Fin n) ℂ}
    (hF : QuotientIsPolynomialRing n F) (c : ℂ) : Irreducible (F - C c) := by
  have hpos := quotientPolynomial_totalDegree_pos hn hF
  have hd : (F - C c).totalDegree = F.totalDegree := by
    have upper := totalDegree_sub F (C c)
    have lower := totalDegree_add (F - C c) (C c)
    have cancel : F - C c + C c = F := sub_add_cancel F (C c)
    rw [cancel] at lower
    simp only [totalDegree_C, Nat.max_zero] at upper lower
    exact Nat.le_antisymm upper lower
  have hpos' : 0 < (F - C c).totalDegree := hd.symm ▸ hpos
  have hne : F - C c ≠ 0 := by
    intro h
    simp [h] at hpos'
  by_cases hc : c = 0
  · subst c
    simp only [map_zero, sub_zero] at hne ⊢
    obtain ⟨e⟩ := hF
    have hp := (Ideal.Quotient.isDomain_iff_prime (Ideal.span {F})).mp
      (Function.Injective.isDomain e e.injective)
    exact ((Ideal.span_singleton_prime hne).mp hp).irreducible
  refine irreducible_iff.mpr ⟨fun hu =>
    (Nat.ne_of_gt hpos') (isUnit_iff_totalDegree_of_isReduced.mp hu).2, ?_⟩
  intro G H hGH
  have hG : G ≠ 0 := fun h => hne (by rw [hGH, h, zero_mul])
  have hH : H ≠ 0 := fun h => hne (by rw [hGH, h, mul_zero])
  have hsum := congrArg MvPolynomial.totalDegree hGH
  rw [totalDegree_mul_of_isDomain hG hH] at hsum
  let q := Ideal.Quotient.mk (Ideal.span {F})
  have hqF : q F = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hu : IsUnit (q G * q H) := by
    rw [← map_mul, ← hGH, map_sub, hqF, zero_sub]
    exact ((isUnit_iff_ne_zero.mpr hc).map (q.comp C)).neg
  have hsmall : G.totalDegree < F.totalDegree ∨ H.totalDegree < F.totalDegree := by
    omega
  rcases hsmall with hg | hh
  · obtain ⟨a, ha, rfl⟩ := lowDegree_unit_residue hF hg (isUnit_of_mul_isUnit_left hu)
    exact Or.inl (ha.map C)
  · obtain ⟨a, ha, rfl⟩ := lowDegree_unit_residue hF hh (isUnit_of_mul_isUnit_right hu)
    exact Or.inr (ha.map C)

end Problem

open MvPolynomial

noncomputable section

abbrev PencilRing (A : Type*) [CommRing A] := MvPolynomial (Fin 3) A

def pencilF {A : Type*} [CommRing A] : PencilRing A := X 0 + X 1 ^ 2

def pencilY {A : Type*} [CommRing A] (u : PencilRing A) : PencilRing A :=
  X 1 + pencilF ^ 2 - (pencilF - u) ^ 2

def repairedHom {A : Type*} [CommRing A] (u : PencilRing A) :
    PencilRing A →ₐ[A] PencilRing A :=
  aeval ![pencilF - u - pencilY u ^ 2, pencilY u, X 2]

theorem repair_x {A : Type*} [CommRing A] (u : PencilRing A) :
    repairedHom u (X 0) = pencilF - u - pencilY u ^ 2 := by
  rw [repairedHom, aeval_X] <;> rfl

theorem repair_y {A : Type*} [CommRing A] (u : PencilRing A) :
    repairedHom u (X 1) = pencilY u := by
  rw [repairedHom, aeval_X] <;> rfl

theorem repair_z {A : Type*} [CommRing A] (u : PencilRing A) :
    repairedHom u (X 2) = X 2 := by
  rw [repairedHom, aeval_X] <;> rfl

theorem repair_c {A : Type*} [CommRing A] (u : PencilRing A) (v : A) :
    repairedHom u (C v) = C v := (repairedHom u).commutes v

theorem repaired_translates {A : Type*} [CommRing A] (u : PencilRing A) :
    repairedHom u pencilF = pencilF - u := by
  change repairedHom u (X 0 + X 1 ^ 2) = _
  rw [map_add, map_pow, repair_x, repair_y, sub_add_cancel]

theorem repaired_fixes_lift {A : Type*} [CommRing A] (u : PencilRing A) :
    repairedHom u (X 1 + pencilF ^ 2) = X 1 + pencilF ^ 2 := by
  rw [map_add, map_pow, repair_y, repaired_translates, pencilY, sub_add_cancel]

theorem repaired_at_graph {A : Type*} [CommRing A] :
    repairedHom (pencilF : PencilRing A) =
      aeval ![-(X 1 + pencilF ^ 2) ^ 2, X 1 + pencilF ^ 2, X 2] := by
  simp [repairedHom, pencilY]

theorem repaired_at_zero {A : Type*} [CommRing A] :
    repairedHom (0 : PencilRing A) = AlgHom.id A _ := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [repair_x, repair_y, repair_z, pencilY, pencilF]

theorem repaired_sum_y {A : Type*} [CommRing A] (u v : A) :
    repairedHom (C u) (pencilY (C v)) = pencilY (C (u + v)) := by
  simp only [pencilY, map_sub, map_pow, map_add, repair_y, repair_c, repaired_translates]
  ring

theorem repaired_composition {A : Type*} [CommRing A] (u v : A) :
    (repairedHom (C u)).comp (repairedHom (C v)) = repairedHom (C (u + v)) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · change repairedHom (C u) (repairedHom (C v) (X 0)) = repairedHom (C (u+v)) (X 0)
    simp only [repair_x, map_sub, map_pow, repaired_translates, repair_c, repaired_sum_y, map_add]
    ring
  · change repairedHom (C u) (repairedHom (C v) (X 1)) = repairedHom (C (u+v)) (X 1)
    rw [repair_y, repair_y, repaired_sum_y]
  · change repairedHom (C u) (repairedHom (C v) (X 2)) = repairedHom (C (u+v)) (X 2)
    simp only [repair_z]

def repairedEquiv {A : Type*} [CommRing A] (u : A) : PencilRing A ≃ₐ[A] PencilRing A :=
  AlgEquiv.ofAlgHom (repairedHom (C u)) (repairedHom (C (-u)))
    (by rw [repaired_composition, add_neg_cancel, map_zero, repaired_at_zero])
    (by rw [repaired_composition, neg_add_cancel, map_zero, repaired_at_zero])

#check Polynomial.evalRingHom
#check Polynomial.mapRingHom
#check Polynomial.C_dvd_iff_dvd_coeff
#check Polynomial.eval₂RingHom
#check Polynomial.induction_on'
#check Polynomial.C_injective
#check Ideal.Quotient.liftₐ
#check MvPolynomial.finSuccEquiv
#check Polynomial.hom_ext
#check Polynomial.eval₂_at_apply

end



end Problem

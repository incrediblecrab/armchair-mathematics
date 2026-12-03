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

open scoped BigOperators
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def quadValue (c : ι → ℂ) (L : Matrix ι ι ℂ) (Q : ι → Matrix ι ι ℂ)
    (x : ι → ℂ) (i : ι) : ℂ :=
  c i + (∑ j, L i j * x j) + ∑ j, ∑ k, Q i j k * (x j * x k)

def quadJac (L : Matrix ι ι ℂ) (Q : ι → Matrix ι ι ℂ)
    (m : ι → ℂ) : Matrix ι ι ℂ :=
  fun i j => L i j + ∑ k, (Q i j k + Q i k j) * m k

def quadMid (x y : ι → ℂ) (j : ι) : ℂ := (x j + y j) / 2

theorem quadJac_action (L : Matrix ι ι ℂ) (Q : ι → Matrix ι ι ℂ)
    (m d : ι → ℂ) (i : ι) :
    (quadJac L Q m).mulVec d i =
      (∑ j, L i j * d j) + ∑ j, ∑ k, Q i j k * (d j * m k + m j * d k) := by
  change (∑ j, (L i j + ∑ k, (Q i j k + Q i k j) * m k) * d j) = _
  have hs : (∑ j, ∑ k, Q i k j * m k * d j) =
      ∑ k, ∑ j, Q i k j * m k * d j := Finset.sum_comm
  simp only [add_mul, Finset.sum_mul, mul_add, Finset.sum_add_distrib]
  rw [hs]
  simp only [mul_assoc, mul_comm, mul_left_comm]

theorem quad_midpoint_difference (c : ι → ℂ) (L : Matrix ι ι ℂ)
    (Q : ι → Matrix ι ι ℂ) (x y : ι → ℂ) :
    (quadJac L Q (quadMid x y)).mulVec (x - y) =
      quadValue c L Q x - quadValue c L Q y := by
  funext i
  rw [quadJac_action]
  simp only [Pi.sub_apply, quadMid, quadValue]
  have h (j k : ι) :
      (x j - y j) * ((x k + y k) / 2) + (x j + y j) / 2 * (x k - y k) =
        x j * x k - y j * y k := by ring
  simp only [h, mul_sub, Finset.sum_sub_distrib]
  ring

theorem quad_injective_of_det (c : ι → ℂ) (L : Matrix ι ι ℂ)
    (Q : ι → Matrix ι ι ℂ) (hdet : ∀ m, IsUnit (quadJac L Q m).det) :
    Function.Injective (quadValue c L Q) := by
  intro x y hxy
  let J := quadJac L Q (quadMid x y)
  have he : J.mulVec (x - y) = 0 := by
    change (quadJac L Q (quadMid x y)).mulVec (x - y) = 0
    rw [quad_midpoint_difference, hxy, sub_self]
  have h := congrArg (fun v => (J⁻¹).mulVec v) he
  change (J⁻¹).mulVec (J.mulVec (x - y)) = (J⁻¹).mulVec 0 at h
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hdet _),
    Matrix.one_mulVec, Matrix.mulVec_zero] at h
  exact sub_eq_zero.mp h

theorem quad_total_injective (c : ℂ → ι → ℂ) (L : ℂ → Matrix ι ι ℂ)
    (Q : ℂ → ι → Matrix ι ι ℂ)
    (hdet : ∀ u m, IsUnit (quadJac (L u) (Q u) m).det) :
    Function.Injective (fun p : ℂ × (ι → ℂ) =>
      (p.1, quadValue (c p.1) (L p.1) (Q p.1) p.2)) := by
  rintro ⟨u, x⟩ ⟨v, y⟩ hp
  obtain ⟨rfl, hxy⟩ := Prod.mk.inj hp
  exact congrArg (Prod.mk u) (quad_injective_of_det _ _ _ (hdet u) hxy)

section Example

variable {A : Type*} [CommRing A]

def exChart (p : A × A × A) : A × A × A :=
  let f := p.1 + p.2.1 ^ 2
  (f, p.2.1 + f ^ 2, p.2.2)

def exUnchart (p : A × A × A) : A × A × A :=
  let y := p.2.1 - p.1 ^ 2
  (p.1 - y ^ 2, y, p.2.2)

def exEquiv : (A × A × A) ≃ (A × A × A) where
  toFun := exChart
  invFun := exUnchart
  left_inv := by rintro ⟨x, y, z⟩; simp [exChart, exUnchart]
  right_inv := by rintro ⟨f, b, z⟩; simp [exChart, exUnchart]

def exRepair (u : A) (p : A × A × A) : A × A × A :=
  exUnchart ((exChart p).1 - u, (exChart p).2)

theorem exRepair_inverse (u : A) (p : A × A × A) :
    exRepair (-u) (exRepair u p) = p := by
  have h := exEquiv.apply_symm_apply ((exChart p).1 - u, (exChart p).2)
  change exChart (exUnchart _) = _ at h
  simp only [exRepair, h, sub_neg_eq_add, sub_add_cancel]
  exact exEquiv.symm_apply_apply p

theorem exRepair_formula (u x y z : A) :
    let f := x + y ^ 2
    let Y := y + 2 * u * f - u ^ 2
    exRepair u (x,y,z) = (f-u-Y^2,Y,z) := by
  dsimp [exRepair, exChart, exUnchart]
  congr 1 <;> first | ring | congr 1 <;> ring

end Example
end



end Problem

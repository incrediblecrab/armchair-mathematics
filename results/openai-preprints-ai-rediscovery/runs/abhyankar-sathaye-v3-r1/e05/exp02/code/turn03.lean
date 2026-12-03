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

open scoped Polynomial
open MvPolynomial

private theorem completion_dvd {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (k : R) (p d : R[X])
    (h : Polynomial.C k ∣ d.comp p - Polynomial.X) (s t : S) :
    f k ∣ t - d.eval₂ f (f k * s + p.eval₂ f t) := by
  let I : Ideal S := Ideal.span {f k}
  let q := Ideal.Quotient.mk I
  have hk : q (f k) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  obtain ⟨l, hl⟩ := h
  have he := congrArg (Polynomial.eval₂ (q.comp f) (q t)) hl
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_comp, Polynomial.eval₂_X,
    Polynomial.eval₂_mul, Polynomial.eval₂_C, RingHom.comp_apply, hk, zero_mul,
    sub_eq_zero] at he
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
  change q (t - _) = 0
  rw [map_sub, sub_eq_zero, Polynomial.hom_eval₂, map_add, map_mul, hk, zero_mul,
    zero_add, Polynomial.hom_eval₂]
  exact he.symm

private abbrev Tri := MvPolynomial (Fin 3) ℂ

noncomputable abbrev planeCoeffHom : ℂ[X] →+* MvPolynomial (Fin 3) ℂ :=
  (Polynomial.aeval (X 0 : Tri)).toRingHom

private theorem tri_fix (φ : Tri →ₐ[ℂ] Tri) (hx : φ (X 0) = X 0) :
    φ.toRingHom.comp planeCoeffHom = planeCoeffHom := by
  have h : φ.comp (Polynomial.aeval (X 0 : Tri)) = Polynomial.aeval (X 0) :=
    Polynomial.algHom_ext (by simpa using hx)
  exact congrArg AlgHom.toRingHom h

private theorem tri_eval (φ : Tri →ₐ[ℂ] Tri) (hx : φ (X 0) = X 0)
    (p : (ℂ[X])[X]) (s : Tri) :
    φ (p.eval₂ planeCoeffHom s) = p.eval₂ planeCoeffHom (φ s) := by
  change φ.toRingHom (p.eval₂ planeCoeffHom s) = _
  rw [Polynomial.hom_eval₂, tri_fix φ hx]
  rfl

theorem coordinate_of_inverse_mod (k : ℂ[X]) (hk : k ≠ 0)
    (p d : (ℂ[X])[X])
    (hdp : Polynomial.C k ∣ d.comp p - Polynomial.X)
    (hpd : Polynomial.C k ∣ p.comp d - Polynomial.X) :
    IsCoordinate 3 (planeCoeffHom k * X 2 + p.eval₂ planeCoeffHom (X 1)) := by
  let x : Tri := X 0
  let w : Tri := X 1
  let y : Tri := X 2
  let K := planeCoeffHom k
  let F := K * y + p.eval₂ planeCoeffHom w
  have hK : K ≠ 0 := by
    let r : Tri →ₐ[ℂ] ℂ[X] := aeval (fun _ => Polynomial.X)
    have h : r.comp (Polynomial.aeval x) = AlgHom.id ℂ ℂ[X] :=
      Polynomial.algHom_ext (by simp [r, x])
    have hh := DFunLike.congr_fun h k
    change r K = k at hh
    intro hz
    exact hk (by rw [← hh, hz, map_zero])
  obtain ⟨G, hG⟩ := completion_dvd planeCoeffHom k p d hdp y w
  change w - d.eval₂ planeCoeffHom F = K * G at hG
  let W := K * w + d.eval₂ planeCoeffHom y
  obtain ⟨Y, hY⟩ := completion_dvd planeCoeffHom k d p hpd w y
  change y - p.eval₂ planeCoeffHom W = K * Y at hY
  let φ : Tri →ₐ[ℂ] Tri := aeval ![x, G, F]
  let ψ : Tri →ₐ[ℂ] Tri := aeval ![x, W, Y]
  have fx : φ x = x := aeval_X _ _
  have fw : φ w = G := aeval_X _ _
  have fy : φ y = F := aeval_X _ _
  have gx : ψ x = x := aeval_X _ _
  have gw : ψ w = W := aeval_X _ _
  have gy : ψ y = Y := aeval_X _ _
  have fK : φ K = K := DFunLike.congr_fun (tri_fix φ fx) k
  have gK : ψ K = K := DFunLike.congr_fun (tri_fix ψ gx) k
  have fW : φ W = w := by
    change φ (K * w + d.eval₂ planeCoeffHom y) = w
    rw [map_add, map_mul, fK, fw, tri_eval φ fx, fy, ← hG, sub_add_cancel]
  have gF : ψ F = y := by
    change ψ (K * y + p.eval₂ planeCoeffHom w) = y
    rw [map_add, map_mul, gK, gy, tri_eval ψ gx, gw, ← hY, sub_add_cancel]
  have fY : φ Y = y := by
    have e := congrArg φ hY
    rw [map_sub, tri_eval φ fx, fW, fy, map_mul, fK] at e
    apply mul_left_cancel₀ hK
    rw [← e]
    simp [F]
  have gG : ψ G = w := by
    have e := congrArg ψ hG
    rw [map_sub, tri_eval ψ gx, gF, gw, map_mul, gK] at e
    apply mul_left_cancel₀ hK
    rw [← e]
    simp [W]
  have fg : φ.comp ψ = AlgHom.id ℂ Tri := by
    apply algHom_ext
    intro i
    fin_cases i
    · exact (congrArg φ gx).trans fx
    · exact (congrArg φ gw).trans fW
    · exact (congrArg φ gy).trans fY
  have gf : ψ.comp φ = AlgHom.id ℂ Tri := by
    apply algHom_ext
    intro i
    fin_cases i
    · exact (congrArg ψ fx).trans gx
    · exact (congrArg ψ fw).trans gG
    · exact (congrArg ψ fy).trans gF
  exact ⟨AlgEquiv.ofAlgHom φ ψ fg gf, 2, fy⟩



end Problem

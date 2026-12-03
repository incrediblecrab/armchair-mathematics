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

noncomputable def cyclicSpecialize {ι K : Type*} [CommRing K] [Algebra ℂ K] (c : K) :
    MvPolynomial (Option ι) ℂ →ₐ[ℂ] MvPolynomial ι K :=
  aeval (fun | none => C c | some i => X i)

theorem cyclicSpecialize_none {ι K : Type*} [CommRing K] [Algebra ℂ K] (c : K) :
    cyclicSpecialize (ι := ι) c (X none) = C c := aeval_X _ _

theorem cyclicSpecialize_some {ι K : Type*} [CommRing K] [Algebra ℂ K] (c : K) (i : ι) :
    cyclicSpecialize c (X (some i)) = X i := aeval_X _ _

noncomputable def cyclicFiberMap {ι κ K : Type*} [CommRing K] [Algebra ℂ K] (c : K)
    (q : MvPolynomial (Option ι) ℂ →ₐ[ℂ] MvPolynomial (Option κ) ℂ) :
    MvPolynomial ι K →ₐ[K] MvPolynomial κ K :=
  aeval (fun i => cyclicSpecialize c (q (X (some i))))

theorem cyclicFiberMap_X {ι κ K : Type*} [CommRing K] [Algebra ℂ K] (c : K)
    (q : MvPolynomial (Option ι) ℂ →ₐ[ℂ] MvPolynomial (Option κ) ℂ) (i : ι) :
    cyclicFiberMap c q (X i) = cyclicSpecialize c (q (X (some i))) := aeval_X _ _

theorem cyclicFiberMap_natural {ι κ K : Type*} [CommRing K] [Algebra ℂ K] (c : K)
    (q : MvPolynomial (Option ι) ℂ →ₐ[ℂ] MvPolynomial (Option κ) ℂ)
    (hz : q (X none) = X none) (f : MvPolynomial (Option ι) ℂ) :
    cyclicFiberMap c q (cyclicSpecialize c f) = cyclicSpecialize c (q f) := by
  have h : ((cyclicFiberMap c q).restrictScalars ℂ).comp (cyclicSpecialize c) =
      (cyclicSpecialize c).comp q := by
    apply MvPolynomial.algHom_ext
    intro i
    change cyclicFiberMap c q (cyclicSpecialize c (X i)) = cyclicSpecialize c (q (X i))
    cases i with
    | none =>
      rw [hz, cyclicSpecialize_none, cyclicSpecialize_none]
      exact (cyclicFiberMap c q).commutes c
    | some i => rw [cyclicSpecialize_some, cyclicFiberMap_X]
  exact DFunLike.congr_fun h f

theorem cyclic_all_base_fibers {ι κ K : Type*} [CommRing K] [Algebra ℂ K] (c : K)
    (F : MvPolynomial (Option ι) ℂ)
    (q : MvPolynomial (Option ι) ℂ →ₐ[ℂ] MvPolynomial (Option κ) ℂ)
    (hq : Function.Surjective q) (hker : RingHom.ker q = Ideal.span {F})
    (hz : q (X none) = X none) :
    Nonempty ((MvPolynomial ι K ⧸ Ideal.span {cyclicSpecialize c F}) ≃ₐ[K]
      MvPolynomial κ K) := by
  classical
  choose g hg using fun j : κ => hq (X (some j))
  let b : MvPolynomial (Option κ) ℂ →ₐ[ℂ] MvPolynomial (Option ι) ℂ :=
    aeval (fun | none => X none | some j => g j)
  have hb0 : b (X none) = X none := aeval_X _ _
  have hb1 (j : κ) : b (X (some j)) = g j := aeval_X _ _
  have hsect : q.comp b = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro j
    change q (b (X j)) = X j
    cases j with
    | none => rw [hb0, hz]
    | some j => rw [hb1, hg]
  have hqb (f) : q (b f) = f := DFunLike.congr_fun hsect f
  let I := Ideal.span {cyclicSpecialize c F}
  let p := Ideal.Quotient.mkₐ K I
  let Q := cyclicFiberMap c q
  let B := cyclicFiberMap c b
  have hQ (f) : Q (cyclicSpecialize c f) = cyclicSpecialize c (q f) :=
    cyclicFiberMap_natural c q hz f
  have hB (f) : B (cyclicSpecialize c f) = cyclicSpecialize c (b f) :=
    cyclicFiberMap_natural c b hb0 f
  have hQX (i) : Q (X i) = cyclicSpecialize c (q (X (some i))) := cyclicFiberMap_X c q i
  have hBX (j) : B (X j) = cyclicSpecialize c (b (X (some j))) := cyclicFiberMap_X c b j
  have hf : F ∈ RingHom.ker q := hker ▸ Ideal.subset_span (Set.mem_singleton F)
  change q F = 0 at hf
  have h0 : Q (cyclicSpecialize c F) = 0 := by rw [hQ, hf, map_zero]
  have hI (a) (ha : a ∈ I) : Q a = 0 := by
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp ha
    rw [hd, map_mul, h0, zero_mul]
  let l := Ideal.Quotient.liftₐ I Q hI
  have hl (a) : l (p a) = Q a :=
    DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp I Q hI) a
  have hbq (a) : p (cyclicSpecialize c (b (q a))) = p (cyclicSpecialize c a) := by
    have hm : b (q a) - a ∈ RingHom.ker q := by
      change q (b (q a) - a) = 0
      rw [map_sub, hqb, sub_self]
    rw [hker] at hm
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hm
    have hd' := congrArg (cyclicSpecialize c) hd
    rw [map_sub, map_mul] at hd'
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨_, hd'⟩)
  refine ⟨AlgEquiv.ofAlgHom l (p.comp B) ?_ ?_⟩
  · apply MvPolynomial.algHom_ext
    intro j
    change l (p (B (X j))) = X j
    rw [hl, hBX, hQ, hqb, cyclicSpecialize_some]
  · have hinv : (p.comp B).comp Q = p := by
      apply MvPolynomial.algHom_ext
      intro i
      change p (B (Q (X i))) = p (X i)
      rw [hQX, hB, hbq, cyclicSpecialize_some]
    apply AlgHom.ext
    intro a
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective K I a
    change p (B (l (p f))) = p f
    rw [hl]
    exact DFunLike.congr_fun hinv f



end Problem

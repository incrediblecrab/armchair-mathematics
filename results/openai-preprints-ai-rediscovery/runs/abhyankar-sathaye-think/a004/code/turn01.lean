import Mathlib

namespace Problem

def IsCoordinate (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ (φ : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) (i : Fin n), φ (MvPolynomial.X i) = F

def QuotientIsPolynomialRing (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  Nonempty ((MvPolynomial (Fin n) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin (n - 1)) ℂ)

def P : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ F : MvPolynomial (Fin n) ℂ, QuotientIsPolynomialRing n F → IsCoordinate n F

-- library carried over from abhyankar-sathaye-v3-r1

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

/-- Fix lifts of the quotient coordinates. Either `x` has an expansion of degree
at most `d` in `F` over those lifts, or one nonzero polynomial on the base
vanishes at every point admitting a transverse polynomial curve with
`deg (c x) < (d + 1) * deg (c F)`. The obstruction is independent of the curve. -/
theorem quotientChart_bounded_curve_locus {n : ℕ} (hn : 1 ≤ n)
    {F : MvPolynomial (Fin n) ℂ}
    (e : (MvPolynomial (Fin n) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ]
      MvPolynomial (Fin (n - 1)) ℂ)
    (s : MvPolynomial (Fin (n - 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ)
    (hs : ∀ b, e (Ideal.Quotient.mk (Ideal.span {F}) (s b)) = b)
    (x : MvPolynomial (Fin n) ℂ) (d : ℕ) :
    (∃ a : ℕ → MvPolynomial (Fin (n - 1)) ℂ,
      x = (Finset.range (d + 1)).sum (fun i => s (a i) * F ^ i)) ∨
    ∃ b : MvPolynomial (Fin (n - 1)) ℂ, b ≠ 0 ∧
      ∀ (v : MvPolynomial (Fin (n - 1)) ℂ →ₐ[ℂ] ℂ)
        (c : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Polynomial ℂ),
        (∀ a, c (s a) = Polynomial.C (v a)) →
        0 < (c F).natDegree →
        (c x).natDegree < (d + 1) * (c F).natDegree →
        v b = 0 := by
  classical
  let q := e.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ (Ideal.span {F}))
  have rem_exists (a : MvPolynomial (Fin n) ℂ) :
      ∃ r, a = s (q a) + F * r := by
    have he : Ideal.Quotient.mk (Ideal.span {F}) a =
        Ideal.Quotient.mk (Ideal.span {F}) (s (q a)) :=
      e.injective (hs (q a)).symm
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he)
    exact ⟨r, by linear_combination hr⟩
  choose r hr using rem_exists
  let u : ℕ → MvPolynomial (Fin n) ℂ := Nat.rec x (fun _ z => r z)
  have u0 : u 0 = x := rfl
  have hu (k : ℕ) : u k = s (q (u k)) + F * u (k + 1) := hr (u k)
  by_cases hlast : u (d + 1) = 0
  · left
    refine ⟨fun i => q (u i), ?_⟩
    have expansion (k : ℕ) : x =
        (Finset.range k).sum (fun i => s (q (u i)) * F ^ i) + u k * F ^ k := by
      induction k with
      | zero => simp [u0]
      | succ k ih =>
        rw [Finset.sum_range_succ, pow_succ]
        linear_combination ih + F ^ k * (hu k)
    simpa only [hlast, zero_mul, add_zero] using expansion (d + 1)
  · right
    have hpos := quotientPolynomial_totalDegree_pos hn (F := F) ⟨e⟩
    have hF : F ≠ 0 := by
      intro h
      simp [h] at hpos
    have later : ∀ t k : ℕ, (u k).totalDegree = t → u k ≠ 0 →
        ∃ j : ℕ, k ≤ j ∧ q (u j) ≠ 0 := by
      intro t
      induction t using Nat.strong_induction_on
      rename_i t ih
      intro k ht hk
      by_cases h : q (u k) = 0
      · have hfac : u k = F * u (k + 1) := by
          simpa only [h, map_zero, zero_add] using hu k
        have hk' : u (k + 1) ≠ 0 := by
          intro hz
          exact hk (by rw [hfac, hz, mul_zero])
        have hd := congrArg MvPolynomial.totalDegree hfac
        rw [MvPolynomial.totalDegree_mul_of_isDomain hF hk'] at hd
        have hlt : (u (k + 1)).totalDegree < t := by omega
        obtain ⟨j, hj, hb⟩ := ih _ hlt (k + 1) rfl hk'
        exact ⟨j, by omega, hb⟩
      · exact ⟨k, le_rfl, h⟩
    obtain ⟨j, hj, hb⟩ := later _ (d + 1) rfl hlast
    refine ⟨q (u j), hb, ?_⟩
    intro v c hc hdeg hbound
    have hcf : c F ≠ 0 := by
      intro h
      simp [h] at hdeg
    have curve_rec (k : ℕ) : c (u k) =
        Polynomial.C (v (q (u k))) + c F * c (u (k + 1)) := by
      simpa only [map_add, map_mul, hc] using congrArg c (hu k)
    have step (k : ℕ) (hz : c (u (k + 1)) ≠ 0) :
        (c F).natDegree + (c (u (k + 1))).natDegree ≤ (c (u k)).natDegree := by
      have he : c (u k) - Polynomial.C (v (q (u k))) =
          c F * c (u (k + 1)) := by linear_combination (curve_rec k)
      have hle := Polynomial.natDegree_sub_le (c (u k)) (Polynomial.C (v (q (u k))))
      rw [he, Polynomial.natDegree_mul hcf hz, Polynomial.natDegree_C, Nat.max_zero] at hle
      exact hle
    have length_bound : ∀ k : ℕ, c (u k) ≠ 0 →
        k * (c F).natDegree + (c (u k)).natDegree ≤ (c x).natDegree := by
      intro k
      induction k with
      | zero => simp [u0]
      | succ k ih =>
        intro hz
        have hle := step k hz
        have hp : c (u k) ≠ 0 := by
          intro h
          rw [h, Polynomial.natDegree_zero] at hle
          omega
        have hi := ih hp
        rw [Nat.succ_mul]
        omega
    have vanishes (k : ℕ) (hk : d + 1 ≤ k) : c (u k) = 0 := by
      by_contra h
      have h₁ := length_bound k h
      have h₂ := Nat.mul_le_mul_right (c F).natDegree hk
      omega
    have he := curve_rec j
    rw [vanishes j hj, vanishes (j + 1) (by omega), mul_zero, add_zero] at he
    simpa using he.symm



end Problem

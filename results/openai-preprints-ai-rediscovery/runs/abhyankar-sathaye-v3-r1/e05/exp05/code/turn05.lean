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

theorem axis_adjoin_of_linear_residue {σ : Type*}
    (x w g : MvPolynomial σ ℂ) (c : ℂ) (hw : 0 < w.totalDegree)
    (hg : g ∈ Algebra.adjoin ℂ ({x, w} : Set _)) (hx : x = C c + w * g) :
    x ∈ Algebra.adjoin ℂ ({w} : Set _) := by
  let S := Algebra.adjoin ℂ ({x, w} : Set (MvPolynomial σ ℂ))
  let W := Algebra.adjoin ℂ ({w} : Set (MvPolynomial σ ℂ))
  have hcS (a : ℂ) : C a ∈ S := S.algebraMap_mem a
  have hcW (a : ℂ) : C a ∈ W := W.algebraMap_mem a
  have hwW : w ∈ W := Algebra.subset_adjoin (Set.mem_singleton w)
  have expand (z : MvPolynomial σ ℂ) (hz : z ∈ S) :
      ∃ d : ℂ, ∃ b ∈ S, z = C d + w * b := by
    change z ∈ Algebra.adjoin ℂ ({x, w} : Set _) at hz
    induction hz using Algebra.adjoin_induction with
    | mem a ha =>
      rcases Set.mem_insert_iff.mp ha with h | h
      · subst a
        exact ⟨c, g, hg, hx⟩
      · have he : a = w := Set.mem_singleton_iff.mp h
        exact ⟨0, 1, S.one_mem, by simp [he]⟩
    | algebraMap a =>
      exact ⟨a, 0, S.zero_mem, by simp [MvPolynomial.algebraMap_eq]⟩
    | add a b ha hb ia ib =>
      obtain ⟨s, u, hu, ea⟩ := ia
      obtain ⟨t, v, hv, eb⟩ := ib
      exact ⟨s + t, u + v, S.add_mem hu hv, by rw [ea, eb, map_add]; ring⟩
    | mul a b ha hb ia ib =>
      obtain ⟨s, u, hu, ea⟩ := ia
      obtain ⟨t, v, hv, eb⟩ := ib
      refine ⟨s * t, u * b + C s * v, S.add_mem (S.mul_mem hu hb) (S.mul_mem (hcS s) hv), ?_⟩
      rw [ea, eb, map_mul]
      ring
  have hw0 : w ≠ 0 := by
    intro h
    simp [h] at hw
  have finish (d : ℕ) : ∀ z ∈ S, z.totalDegree = d → z ∈ W := by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro z hz hdz
      obtain ⟨s, u, hu, e⟩ := expand z hz
      by_cases h0 : u = 0
      · rw [e, h0, mul_zero, add_zero]
        exact hcW s
      have he : z - C s = w * u := by rw [e]; ring
      have hle := totalDegree_sub z (C s)
      rw [he, totalDegree_mul_of_isDomain hw0 h0, totalDegree_C, Nat.max_zero] at hle
      have huW := ih u.totalDegree (by omega) u hu rfl
      rw [e]
      exact W.add_mem (hcW s) (W.mul_mem hwW huW)
  exact finish _ x (Algebra.subset_adjoin (by simp)) rfl

theorem axis_graph_dvd {n : ℕ} (F x w g : MvPolynomial (Fin n) ℂ) (c : ℂ)
    (hF : QuotientIsPolynomialRing n F)
    (hg : g ∈ Algebra.adjoin ℂ ({x, w} : Set _))
    (hx : F ∣ x - (C c + w * g))
    (hpoint : ∃ z : Fin n → ℂ, eval z F = 0 ∧ eval z w = 0) :
    ∃ p : Polynomial ℂ, F ∣ x - Polynomial.aeval w p := by
  obtain ⟨e⟩ := hF
  let ψ := e.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ (Ideal.span {F}))
  have ker (a b : MvPolynomial (Fin n) ℂ) : ψ a = ψ b ↔ F ∣ a - b := by
    change e (Ideal.Quotient.mk _ a) = e (Ideal.Quotient.mk _ b) ↔ _
    rw [e.injective.eq_iff, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  have hC (a : ℂ) : ψ (C a) = C a := ψ.commutes a
  have hres := (ker _ _).mpr hx
  rw [map_add, map_mul, hC] at hres
  let S := Algebra.adjoin ℂ ({ψ x, ψ w} : Set _)
  have incl : Algebra.adjoin ℂ ({x, w} : Set _) ≤ S.comap ψ := by
    apply Algebra.adjoin_le
    intro z hz
    change ψ z ∈ S
    rcases Set.mem_insert_iff.mp hz with h | h
    · subst z
      exact Algebra.subset_adjoin (by simp)
    · obtain rfl := Set.mem_singleton_iff.mp h
      exact Algebra.subset_adjoin (by simp)
  have hxW : ψ x ∈ Algebra.adjoin ℂ ({ψ w} : Set _) := by
    by_cases hw : 0 < (ψ w).totalDegree
    · exact axis_adjoin_of_linear_residue _ _ _ c hw (incl hg) hres
    · let a := constantCoeff (ψ w)
      have he : ψ w = C a :=
        totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_not_pos hw)
      obtain ⟨Q, hQ⟩ := (ker w (C a)).mp (he.trans (hC a).symm)
      obtain ⟨z, hz, hwz⟩ := hpoint
      have hh := congrArg (eval z) hQ
      simp only [map_sub, map_mul, eval_C, hwz, hz, zero_mul, zero_sub, neg_eq_zero] at hh
      rw [hres, he, hh, map_zero, zero_mul, add_zero]
      exact Subalgebra.algebraMap_mem _ c
  let W := Algebra.adjoin ℂ ({w} : Set _)
  have le : Algebra.adjoin ℂ ({ψ w} : Set _) ≤ W.map ψ := by
    apply Algebra.adjoin_le
    intro z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact ⟨w, Algebra.subset_adjoin (Set.mem_singleton w), rfl⟩
  obtain ⟨b, hb, eb⟩ := le hxW
  change b ∈ Algebra.adjoin ℂ ({w} : Set _) at hb
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hb
  obtain ⟨p, rfl⟩ := hb
  exact ⟨p, (ker _ _).mp eb.symm⟩



end Problem

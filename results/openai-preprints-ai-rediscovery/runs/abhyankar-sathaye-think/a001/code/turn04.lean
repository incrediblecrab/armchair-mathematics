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

open MvPolynomial
open scoped Pointwise

set_option maxHeartbeats 1200000 in
theorem isCoordinate_iff_finite_residue_chart {n : ℕ} (hn : 1 ≤ n)
    {F : MvPolynomial (Fin n) ℂ} (hF : QuotientIsPolynomialRing n F) :
    IsCoordinate n F ↔
      ∃ (φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ) (i : Fin n),
        φ (X i) = F ∧ Function.Injective φ ∧
        (∀ a : MvPolynomial (Fin n) ℂ, ∃ b, F ∣ a - φ b) ∧
        Module.Finite φ.range (MvPolynomial (Fin n) ℂ) := by
  classical
  let A := MvPolynomial (Fin n) ℂ
  constructor
  · rintro ⟨e, i, hi⟩
    refine ⟨e.toAlgHom, i, hi, e.injective, ?_, ?_⟩
    · intro a
      exact ⟨e.symm a, by simp⟩
    · let S : Subalgebra ℂ A := e.toAlgHom.range
      change Module.Finite S A
      constructor
      refine ⟨{1}, top_unique ?_⟩
      intro a _
      let s : S := ⟨a, ⟨e.symm a, e.apply_symm_apply a⟩⟩
      have h1 : (1 : A) ∈ Submodule.span S (↑({1} : Finset A) : Set A) :=
        Submodule.subset_span (by simp)
      have hs := (Submodule.span S (↑({1} : Finset A) : Set A)).smul_mem s h1
      change a * 1 ∈ Submodule.span S (↑({1} : Finset A) : Set A) at hs
      simpa only [mul_one] using hs
  · rintro ⟨φ, i, hi, hinj, hres, hfin⟩
    let S : Subalgebra ℂ A := φ.range
    let u : S := ⟨F, ⟨X i, hi⟩⟩
    let I : Ideal S := Ideal.span {u}
    let N : Submodule S A :=
      { carrier := (S : Set A)
        zero_mem' := S.zero_mem
        add_mem' := by
          intro x y hx hy
          exact S.add_mem hx hy
        smul_mem' := by
          intro s x hx
          exact S.mul_mem s.property hx }
    have hcov : (⊤ : Submodule S A) ≤ I • (⊤ : Submodule S A) ⊔ N := by
      intro a _
      obtain ⟨b, v, hv⟩ := hres a
      have hu : u ∈ I := Ideal.subset_span (by simp)
      have hv' : u • v ∈ I • (⊤ : Submodule S A) :=
        Submodule.smul_mem_smul hu (show v ∈ (⊤ : Submodule S A) from trivial)
      have hb : φ b ∈ N := ⟨b, rfl⟩
      rw [sub_eq_iff_eq_add.mp hv]
      exact Submodule.mem_sup.mpr ⟨u • v, hv', φ b, hb, rfl⟩
    have hcov' : (⊤ : Submodule S A) ≤ N ⊔ I • (⊤ : Submodule S A) := by
      rw [sup_comm]
      exact hcov
    have hfg : (⊤ : Submodule S A).FG := hfin.fg_top
    obtain ⟨r, hr, h⟩ :
        ∃ r : S, r - 1 ∈ I ∧ r • (⊤ : Submodule S A) ≤ N :=
      Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup hfg le_top hcov'
    have hra (a : A) : r • a ∈ N := h ⟨a, trivial, rfl⟩
    have hr0 : r ≠ 0 := by
      intro he
      have hFu : IsUnit F := by
        first
        | have hone : (1 : S) ∈ I := by
            simpa [he] using I.neg_mem hr
          have hd : u ∣ (1 : S) := Ideal.mem_span_singleton.mp hone
          have hu : IsUnit u := by
            first
            | exact isUnit_of_dvd_one hd
            | exact isUnit_iff_dvd_one.mpr hd
          exact hu.map (algebraMap S A)
        | have hd : u ∣ r - 1 := Ideal.mem_span_singleton.mp hr
          obtain ⟨z, hz⟩ := hd
          rw [he] at hz
          have hA := congrArg (fun v : S => (v : A)) hz
          change (0 : A) - 1 = F * (z : A) at hA
          have hprod : IsUnit (F * (z : A)) := by
            rw [← hA, zero_sub]
            first
            | exact (isUnit_one : IsUnit (1 : A)).neg
            | simp
          exact isUnit_of_mul_isUnit_left hprod
      have hpos : 0 < F.totalDegree := Problem.quotientPolynomial_totalDegree_pos hn hF
      exact (Nat.ne_of_gt hpos) (isUnit_iff_totalDegree_of_isReduced.mp hFu).2
    let good (c : A) : Prop := ∀ a : A, ∃ b : A, φ b = φ c * a
    obtain ⟨c, hc⟩ := r.property
    change φ c = (r : A) at hc
    have hc0 : c ≠ 0 := by
      intro he
      apply hr0
      apply Subtype.ext
      simpa [he] using hc.symm
    have hgood : good c := by
      intro a
      rw [hc]
      exact hra a
    let D (d : ℕ) : Prop := ∃ c : A, c ≠ 0 ∧ good c ∧ totalDegree c = d
    have hex : ∃ d, D d := ⟨_, c, hc0, hgood, rfl⟩
    obtain ⟨k, hk0, hk, hkd⟩ := Nat.find_spec hex
    have hku : IsUnit k := by
      by_contra hnu
      obtain ⟨p, hp, t, ht⟩ : ∃ p : A, Irreducible p ∧ p ∣ k := by
        first
        | exact WfDvdMonoid.exists_irreducible_factor hnu hk0
        | exact WfDvdMonoid.exists_irreducible_factor hk0 hnu
        | exact?
      have ht0 : t ≠ 0 := fun h => hk0 (by rw [ht, h, mul_zero])
      have hpd : 0 < totalDegree p := by
        by_contra h
        obtain ⟨a, hpa⟩ : ∃ a : ℂ, p = C a :=
          ⟨_, totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_not_pos h)⟩
        have ha : a ≠ 0 := fun hz => hp.ne_zero (by rw [hpa, hz, map_zero])
        apply (irreducible_iff.mp hp).1
        rw [hpa]
        exact (isUnit_iff_ne_zero.mpr ha).map C
      have htgood : good t := by
        intro a
        obtain ⟨b, hb⟩ := hk a
        obtain ⟨e, he⟩ := hk (a * a)
        have hrel : b * b = k * e := by
          apply hinj
          simp only [map_mul, hb, he]
          ring
        have hpb : p ∣ b * b := ⟨t * e, by rw [hrel, ht, mul_assoc]⟩
        have hor : p ∣ b ∨ p ∣ b := by
          first
          | exact hp.prime.dvd_mul.mp hpb
          | exact hp.prime.dvd_or_dvd hpb
          | exact hp.prime.2.2 _ _ hpb
        obtain ⟨v, hv⟩ := hor.elim id id
        have hp0 : φ p ≠ 0 := fun h => hp.ne_zero (hinj (h.trans (map_zero φ).symm))
        refine ⟨v, mul_left_cancel₀ hp0 ?_⟩
        simpa only [hv, ht, map_mul, mul_assoc] using hb
      have hmin := Nat.find_min' hex (show D (totalDegree t) from ⟨t, ht0, htgood, rfl⟩)
      rw [ht, totalDegree_mul_of_isDomain hp.ne_zero ht0] at hkd
      omega
    obtain ⟨w, hw⟩ := hku
    have hsurj : Function.Surjective φ := by
      intro a
      obtain ⟨b, hb⟩ := hk a
      refine ⟨(↑(w⁻¹) : A) * b, ?_⟩
      calc
        φ ((↑(w⁻¹) : A) * b) = φ (↑(w⁻¹) : A) * (φ (↑w : A) * a) := by
          rw [map_mul, hb, hw]
        _ = φ ((↑(w⁻¹) : A) * (↑w : A)) * a := by rw [map_mul, mul_assoc]
        _ = a := by simp
    exact ⟨AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩, i, hi⟩



end Problem

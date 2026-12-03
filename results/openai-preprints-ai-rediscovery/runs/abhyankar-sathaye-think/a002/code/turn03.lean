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
open scoped BigOperators

set_option maxHeartbeats 1600000 in
theorem quotientChart_transverse_derivation_mod_pow {n : ℕ} (hn : 1 ≤ n)
    {F : MvPolynomial (Fin n) ℂ}
    (e : (MvPolynomial (Fin n) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ]
      MvPolynomial (Fin (n - 1)) ℂ)
    (Y : Fin (n - 1) → MvPolynomial (Fin n) ℂ)
    (hY : ∀ i, e (Ideal.Quotient.mk (Ideal.span {F}) (Y i)) = X i)
    (m : ℕ) :
    ∃ D : Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ),
      (∀ i, D (Y i) = 0) ∧ F ^ m ∣ D F - 1 := by
  classical
  let A := MvPolynomial (Fin n) ℂ
  let B := MvPolynomial (Fin (n - 1)) ℂ
  let q : A →ₐ[ℂ] (A ⧸ Ideal.span {F}) := Ideal.Quotient.mkₐ ℂ _
  let π : A →ₐ[ℂ] B := e.toAlgHom.comp q
  have hπY (i) : π (Y i) = X i := hY i
  have hker (p : A) : π p = 0 ↔ F ∣ p := by
    constructor
    · intro h
      have hq : q p = 0 := e.injective (h.trans (map_zero e).symm)
      exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq)
    · intro h
      have hq : q p = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h)
      change e (q p) = 0
      rw [hq, map_zero]
  have hπF : π F = 0 := (hker F).mpr (dvd_refl _)
  have hne : F ≠ 0 := by
    have hp := _root_.Problem.Problem.quotientPolynomial_totalDegree_pos hn (F := F) ⟨e⟩
    intro h
    simp [h] at hp
  let s : B →ₐ[ℂ] A := aeval Y
  have hs : π.comp s = AlgHom.id ℂ B := by
    apply MvPolynomial.algHom_ext
    intro i
    change π (s (X i)) = X i
    refine (congrArg π ?_).trans (hπY i)
    change MvPolynomial.aeval Y (X i) = Y i
    first
    | apply MvPolynomial.aeval_X
    | simp [MvPolynomial.aeval_def]
  have hs' (b : B) : π (s b) = b := DFunLike.congr_fun hs b
  let r : A →ₐ[ℂ] A := s.comp π
  have hrF : r F = 0 := by
    change s (π F) = 0
    rw [hπF, map_zero]
  have hdiv (p : A) : F ∣ p - r p := by
    apply (hker _).mp
    rw [map_sub]
    exact sub_eq_zero.mpr (hs' (π p)).symm
  have freeD (k : ℕ) (v : Fin k → MvPolynomial (Fin k) ℂ) :
      ∃ d : Derivation ℂ (MvPolynomial (Fin k) ℂ) (MvPolynomial (Fin k) ℂ),
        ∀ i, d (X i) = v i := by
    first
    | exact ⟨MvPolynomial.mkDerivation ℂ v, fun i => by simp⟩
    | exact ⟨MvPolynomial.mkDerivation v, fun i => by simp⟩
    | exact ⟨∑ i, v i • MvPolynomial.pderiv i, fun j => by
        simp [MvPolynomial.pderiv_X, Pi.single_apply, Finset.mul_ite]⟩
  have dconst (k : ℕ)
      (d : Derivation ℂ (MvPolynomial (Fin k) ℂ) (MvPolynomial (Fin k) ℂ))
      (c : ℂ) : d (algebraMap ℂ (MvPolynomial (Fin k) ℂ) c) = 0 := by
    first
    | exact d.map_algebraMap c
    | exact d.map_algebraMap_eq_zero c
    | simp [Algebra.algebraMap_eq_smul_one] <;> done
    | rw [Algebra.algebraMap_eq_smul_one]
      change d.toLinearMap (c • 1) = 0
      rw [d.toLinearMap.map_smul]
      change c • d 1 = 0
      have h := d.leibniz 1 1
      simp only [one_mul, one_smul] at h
      have h1 : d 1 = 0 := by linear_combination -h
      rw [h1, smul_zero]
    | exact?

  choose g hg using fun i : Fin n => hdiv (X i)
  obtain ⟨N, hN⟩ := freeD n g
  have taylor (p : A) : F ^ 2 ∣ p - r p - F * N p := by
    induction p using MvPolynomial.induction_on
    next c =>
      change F ^ 2 ∣ algebraMap ℂ A c - r (algebraMap ℂ A c) -
        F * N (algebraMap ℂ A c)
      have hc : N (algebraMap ℂ A c) = 0 := dconst n N c
      simp only [r.commutes, hc, mul_zero, sub_self, sub_zero, dvd_zero]
    next p z hp hz =>
      obtain ⟨u, hu⟩ := hp
      obtain ⟨v, hv⟩ := hz
      refine ⟨u + v, ?_⟩
      simp only [map_add]
      linear_combination hu + hv
    next p i hp =>
      obtain ⟨v, hv⟩ := hp
      obtain ⟨w, hw⟩ := hdiv p
      refine ⟨v * X i - w * g i, ?_⟩
      simp only [map_mul, N.leibniz, smul_eq_mul, hN]
      linear_combination (X i) * hv + (r p) * hg i - (F * g i) * hw
  have hNF : π (N F) = 1 := by
    obtain ⟨u, hu⟩ := taylor F
    rw [hrF, sub_zero] at hu
    have h : F ∣ N F - 1 := by
      refine ⟨-u, mul_left_cancel₀ hne ?_⟩
      linear_combination -hu
    simpa only [map_sub, map_one, sub_eq_zero] using (hker _).mpr h

  have tangent (j : Fin (n - 1)) :
      ∃ t : Derivation ℂ A A, π (t F) = 0 ∧
        ∀ i, π (t (Y i)) = if i = j then 1 else 0 := by
    obtain ⟨b, hb⟩ := freeD (n - 1) (fun i => if i = j then 1 else 0)
    obtain ⟨t, ht⟩ := freeD n (fun i => s (b (π (X i))))
    have comp_t (p : A) : π (t p) = b (π p) := by
      induction p using MvPolynomial.induction_on
      next c =>
        change π (t (algebraMap ℂ A c)) = b (π (algebraMap ℂ A c))
        have ht0 : t (algebraMap ℂ A c) = 0 := dconst n t c
        have hb0 : b (algebraMap ℂ B c) = 0 := dconst (n - 1) b c
        rw [π.commutes c, ht0, hb0, map_zero]
      next p z hp hz =>
        simp only [map_add, hp, hz]
      next p i hp =>
        simp only [map_mul, t.leibniz, b.leibniz, smul_eq_mul, map_add, ht, hs', hp]
    refine ⟨t, (comp_t F).trans (by rw [hπF, map_zero]), fun i => ?_⟩
    rw [comp_t, hπY, hb]

  have clearDirs (S : Finset (Fin (n - 1))) :
      ∀ d : Derivation ℂ A A, ∃ d' : Derivation ℂ A A,
        π (d' F) = π (d F) ∧ (∀ i ∈ S, d' (Y i) = 0) ∧
        ∀ i ∉ S, π (d' (Y i)) = π (d (Y i)) := by
    refine Finset.induction_on S ?_ ?_
    · intro d
      exact ⟨d, rfl, by simp, fun _ _ => rfl⟩
    · intro j S hj ih d
      obtain ⟨v, hvF, hvz, hvr⟩ := ih d
      obtain ⟨t, htF, htY⟩ := tangent j
      obtain ⟨u, huF, huz, hur⟩ := ih t
      have hu0 : π (u F) = 0 := huF.trans htF
      have hu1 : π (u (Y j)) = 1 := (hur j hj).trans (by simpa using htY j)
      refine ⟨u (Y j) • v - v (Y j) • u, ?_, ?_, ?_⟩
      · change π (u (Y j) * v F - v (Y j) * u F) = π (d F)
        simpa only [map_sub, map_mul, hu1, hu0, one_mul, mul_zero, sub_zero] using hvF
      · intro i hi
        change u (Y j) * v (Y i) - v (Y j) * u (Y i) = 0
        rcases Finset.mem_insert.mp hi with he | he
        · subst i
          ring
        · rw [hvz i he, huz i he] <;> ring
      · intro i hi
        have his : i ∉ S := fun h => hi (Finset.mem_insert_of_mem h)
        have hij : i ≠ j := fun h => hi (Finset.mem_insert.mpr (Or.inl h))
        have hui : π (u (Y i)) = 0 := (hur i his).trans (by simpa [hij] using htY i)
        change π (u (Y j) * v (Y i) - v (Y j) * u (Y i)) = π (d (Y i))
        simpa only [map_sub, map_mul, hu1, hui, one_mul, mul_zero, sub_zero] using hvr i his

  obtain ⟨d, hdF, hdz, _⟩ := clearDirs Finset.univ N
  have hbase : F ∣ d F - 1 := (hker _).mp (by rw [map_sub, map_one, hdF, hNF, sub_self])
  obtain ⟨c, hc⟩ := hbase
  have approx (k : ℕ) : ∃ a : A, F ^ k ∣ a * d F - 1 := by
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨a, v, hv⟩ := ih
      refine ⟨a - F ^ k * v, -(v * c), ?_⟩
      rw [pow_succ]
      linear_combination hv - (F ^ k * v) * hc
  obtain ⟨a, ha⟩ := approx m
  refine ⟨a • d, ?_, ha⟩
  intro i
  change a * d (Y i) = 0
  rw [hdz i (Finset.mem_univ _), mul_zero]



end Problem

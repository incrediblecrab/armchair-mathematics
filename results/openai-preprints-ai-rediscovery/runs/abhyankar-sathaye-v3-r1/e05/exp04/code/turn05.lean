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

def cyclicDiff {A : Type*} [CommRing A] [Algebra ℂ A] (s : A →ₐ[ℂ] A) : Ideal A :=
  Ideal.span (Set.range fun a => s a - a)

theorem cyclicDiff_presentation {A ι : Type*} [CommRing A] [Algebra ℂ A]
    (s : A →ₐ[ℂ] A) (q : MvPolynomial ι ℂ →ₐ[ℂ] A) (hq : Function.Surjective q) :
    cyclicDiff s = Ideal.span (Set.range fun i => s (q (X i)) - q (X i)) := by
  let J : Ideal A := Ideal.span (Set.range fun i => s (q (X i)) - q (X i))
  let p := Ideal.Quotient.mkₐ ℂ J
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨a, rfl⟩
    obtain ⟨f, rfl⟩ := hq a
    have h : (p.comp s).comp q = p.comp q := by
      apply MvPolynomial.algHom_ext
      intro i
      exact Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨i, rfl⟩)
    exact Ideal.Quotient.eq.mp (DFunLike.congr_fun h f : p (s (q f)) = p (q f))
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Ideal.subset_span ⟨q (X i), rfl⟩

theorem cyclicDiff_diagonal {A ι : Type*} [CommRing A] [Algebra ℂ A]
    (s : A →ₐ[ℂ] A) (q : MvPolynomial ι ℂ →ₐ[ℂ] A) (hq : Function.Surjective q)
    (w : ι → ℂ) (he : ∀ i, s (q (X i)) = algebraMap ℂ A (w i) * q (X i)) :
    cyclicDiff s = Ideal.span ((fun i => q (X i)) '' {i | w i ≠ 1}) := by
  rw [cyclicDiff_presentation s q hq]
  have hd i : s (q (X i)) - q (X i) = algebraMap ℂ A (w i - 1) * q (X i) := by
    rw [he, map_sub, map_one, sub_mul, one_mul]
  apply le_antisymm <;> apply Ideal.span_le.mpr
  · rintro _ ⟨i, rfl⟩
    change s (q (X i)) - q (X i) ∈ Ideal.span _
    rw [hd i]
    by_cases hi : w i = 1
    · simp [hi]
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, hi, rfl⟩)
  · rintro _ ⟨i, hi, rfl⟩
    change w i ≠ 1 at hi
    have hm : s (q (X i)) - q (X i) ∈
        Ideal.span (Set.range fun j => s (q (X j)) - q (X j)) :=
      Ideal.subset_span ⟨i, rfl⟩
    rw [hd] at hm
    have H := Ideal.mul_mem_left _ (algebraMap ℂ A ((w i - 1)⁻¹)) hm
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hi), map_one, one_mul] at H

theorem movedIdeal_prime {ι : Type*} (S : Set ι) :
    (Ideal.span ((X (R := ℂ)) '' S)).IsPrime := by
  classical
  let J := Ideal.span ((X (R := ℂ)) '' S)
  let r : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial ι ℂ :=
    aeval (fun i => if i ∈ S then 0 else X i)
  let p := Ideal.Quotient.mkₐ ℂ J
  have hr i : r (X i) = if i ∈ S then 0 else X i := aeval_X _ _
  have hpr : p.comp r = p := by
    apply MvPolynomial.algHom_ext
    intro i
    change p (r (X i)) = p (X i)
    rw [hr]
    by_cases hi : i ∈ S
    · rw [if_pos hi, map_zero]
      have hm : X i ∈ J := Ideal.subset_span ⟨i, hi, rfl⟩
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr hm).symm
    · rw [if_neg hi]
  have hJ : J = RingHom.ker r := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      change r (X i) = 0
      rw [hr, if_pos hi]
    · intro a ha
      change r a = 0 at ha
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change p a = 0
      have hh : p (r a) = p a := DFunLike.congr_fun hpr a
      rw [← hh, ha, map_zero]
  change J.IsPrime
  rw [hJ]
  exact RingHom.ker_isPrime r

theorem scalar_X_of_principal_moved {ι : Type*} (S : Set ι) (u : MvPolynomial ι ℂ)
    (hp : Ideal.span {u} = Ideal.span (X '' S)) (hne : u ≠ 0) (hnu : ¬ IsUnit u) :
    ∃ i ∈ S, ∃ c : ℂ, c ≠ 0 ∧ C c * X i = u := by
  classical
  by_cases hs : S.Nonempty
  · obtain ⟨i, hi⟩ := hs
    have hm : X i ∈ Ideal.span {u} := hp ▸ Ideal.subset_span ⟨i, hi, rfl⟩
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hm
    have hbu := ((prime_X (R := ℂ) (i := i)).irreducible.isUnit_or_isUnit hb).resolve_left hnu
    obtain ⟨hc, hd⟩ := isUnit_iff_totalDegree_of_isReduced.mp hbu
    let c := b.coeff 0
    have hbc : b = C c := totalDegree_eq_zero_iff_eq_C.mp hd
    have hc' : c ≠ 0 := isUnit_iff_ne_zero.mp hc
    refine ⟨i, hi, c⁻¹, inv_ne_zero hc', ?_⟩
    rw [hb, hbc, mul_left_comm, ← map_mul, inv_mul_cancel₀ hc', map_one, mul_one]
  · have hm : u ∈ Ideal.span {u} := Ideal.subset_span (Set.mem_singleton u)
    rw [hp, Set.not_nonempty_iff_eq_empty.mp hs, Set.image_empty, Ideal.span_empty,
      Ideal.mem_bot] at hm
    exact (hne hm).elim

theorem scaled_X_coordinate {m : ℕ} (i : Fin m) {c : ℂ} (hc : c ≠ 0) :
    IsCoordinate m (C c * X i) := by
  let d (a : ℂ) : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ :=
    aeval (fun j => C a * X j)
  have hX (a : ℂ) (j : Fin m) : d a (X j) = C a * X j := aeval_X _ _
  have hC (a b : ℂ) : d a (C b) = C b := (d a).commutes b
  have hd a b (hab : b * a = 1) : (d a).comp (d b) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro j
    change d a (d b (X j)) = X j
    rw [hX b j, map_mul, hC, hX, ← mul_assoc, ← map_mul, hab, map_one, one_mul]
  exact ⟨AlgEquiv.ofAlgHom (d c) (d c⁻¹) (hd _ _ (inv_mul_cancel₀ hc))
    (hd _ _ (mul_inv_cancel₀ hc)), i, hX c i⟩

theorem one_moved_coordinate_in_eigenchart {ι : Type*} {m : ℕ}
    (k : ι) (F : MvPolynomial ι ℂ) (hdeg : 1 < F.totalDegree)
    (q : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ) (hq : Function.Surjective q)
    (hker : RingHom.ker q = Ideal.span {F})
    (s : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ)
    {ζ : ℂ} (hζ : ζ ≠ 1) (hz : s (q (X k)) = C ζ * q (X k))
    (hfix : ∀ i, i ≠ k → s (q (X i)) = q (X i))
    (w : Fin m → ℂ) (hw : ∀ j, s (X j) = C (w j) * X j) :
    IsCoordinate m (q (X k)) := by
  classical
  have hnC (a : ℂ) : q (X k) ≠ C a := by
    intro ha
    have hC : q (C a) = C a := q.commutes a
    have hm : X k - C a ∈ RingHom.ker q := by
      change q (X k - C a) = 0
      rw [map_sub, ha, hC, sub_self]
    rw [hker] at hm
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hm
    have hx : (X k - C a : MvPolynomial ι ℂ) ≠ 0 := by
      intro hh
      have hh' := congrArg MvPolynomial.totalDegree (sub_eq_zero.mp hh)
      rw [totalDegree_X, totalDegree_C] at hh'
      omega
    have hF : F ≠ 0 := by intro hf; simp [hf] at hdeg
    have hb' : b ≠ 0 := fun h => hx (by rw [hb, h, mul_zero])
    have hle := totalDegree_sub (X (R := ℂ) k) (C a)
    rw [hb, totalDegree_mul_of_isDomain hF hb', totalDegree_X, totalDegree_C] at hle
    omega
  have hne : q (X k) ≠ 0 := by simpa only [map_zero] using hnC 0
  have hnu : ¬ IsUnit (q (X k)) := by
    intro hu
    exact hnC _ (totalDegree_eq_zero_iff_eq_C.mp (isUnit_iff_totalDegree_of_isReduced.mp hu).2)
  let v (i : ι) : ℂ := if i = k then ζ else 1
  have he i : s (q (X i)) = algebraMap ℂ _ (v i) * q (X i) := by
    change s (q (X i)) = C (v i) * q (X i)
    by_cases hi : i = k
    · subst i
      simpa only [v, if_pos rfl] using hz
    · rw [hfix i hi]
      simp [v, hi]
  have hv : {i | v i ≠ 1} = {k} := by
    ext i
    by_cases hi : i = k <;> simp [v, hi, hζ]
  have h1 : cyclicDiff s = Ideal.span {q (X k)} := by
    rw [cyclicDiff_diagonal s q hq v he, hv, Set.image_singleton]
  have h2 := cyclicDiff_diagonal s (AlgHom.id ℂ (MvPolynomial (Fin m) ℂ))
    (fun a => ⟨a, rfl⟩) w hw
  change cyclicDiff s = Ideal.span (X '' {j | w j ≠ 1}) at h2
  obtain ⟨i, _, c, hc, hi⟩ :=
    scalar_X_of_principal_moved _ _ (h1.symm.trans h2) hne hnu
  rw [← hi]
  exact scaled_X_coordinate i hc

noncomputable def axisRestriction {ι : Type*} [DecidableEq ι] (k : ι) :
    MvPolynomial ι ℂ →ₐ[ℂ] Polynomial ℂ :=
  aeval (fun i => if i = k then Polynomial.X else 0)

theorem axisRestriction_presentation {ι : Type*} [DecidableEq ι] (k : ι) :
    Function.Surjective (axisRestriction k) ∧ RingHom.ker (axisRestriction k) =
      Ideal.span ((X (R := ℂ)) '' {i | i ≠ k}) := by
  let r := axisRestriction k
  let J := Ideal.span ((X (R := ℂ)) '' {i | i ≠ k})
  let p := Ideal.Quotient.mkₐ ℂ J
  have hr i : r (X i) = if i = k then Polynomial.X else 0 := aeval_X _ _
  have hsec : r.comp (Polynomial.aeval (X k)) = AlgHom.id ℂ _ := by
    apply Polynomial.algHom_ext
    change r ((Polynomial.aeval (X k)) Polynomial.X) = Polynomial.X
    rw [Polynomial.aeval_X, hr, if_pos rfl]
  refine ⟨fun a => ⟨_, DFunLike.congr_fun hsec a⟩, le_antisymm ?_ ?_⟩
  · have hfac : (Polynomial.aeval (p (X k))).comp r = p := by
      apply MvPolynomial.algHom_ext
      intro i
      change (Polynomial.aeval (p (X k))) (r (X i)) = p (X i)
      rw [hr]
      by_cases hi : i = k
      · subst i
        rw [if_pos rfl, Polynomial.aeval_X]
      · rw [if_neg hi, map_zero]
        have hm : X i ∈ J := Ideal.subset_span ⟨i, hi, rfl⟩
        exact (Ideal.Quotient.eq_zero_iff_mem.mpr hm).symm
    intro a ha
    change r a = 0 at ha
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change p a = 0
    have h : (Polynomial.aeval (p (X k))) (r a) = p a := DFunLike.congr_fun hfac a
    rw [← h, ha, map_zero]
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    change r (X i) = 0
    rw [hr, if_neg hi]

theorem axis_degree_in_eigenchart {ι : Type*} [DecidableEq ι] {m : ℕ}
    (k : ι) (F : MvPolynomial ι ℂ)
    (q : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ) (hq : Function.Surjective q)
    (hker : RingHom.ker q = Ideal.span {F})
    (s : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ)
    (v : ι → ℂ) (hv : ∀ i, v i = 1 ↔ i = k)
    (he : ∀ i, s (q (X i)) = C (v i) * q (X i))
    (w : Fin m → ℂ) (hw : ∀ j, s (X j) = C (w j) * X j) :
    axisRestriction k F = 0 ∨ (axisRestriction k F).degree = 1 := by
  let r := axisRestriction k
  obtain ⟨hr, hrker⟩ := axisRestriction_presentation k
  have hS : {i | v i ≠ 1} = {i | i ≠ k} := Set.ext (fun i => not_congr (hv i))
  have hJ : cyclicDiff s = Ideal.map q (Ideal.span ((X (R := ℂ)) '' {i | i ≠ k})) := by
    rw [cyclicDiff_diagonal s q hq v he, hS, Ideal.map_span, Set.image_image]
  have hE := cyclicDiff_diagonal s (AlgHom.id ℂ (MvPolynomial (Fin m) ℂ))
    (fun a => ⟨a, rfl⟩) w hw
  change cyclicDiff s = Ideal.span (X '' {j | w j ≠ 1}) at hE
  haveI : (cyclicDiff s).IsPrime := hE ▸ movedIdeal_prime _
  have hcom : Ideal.comap r (Ideal.span {r F}) = Ideal.comap q (cyclicDiff s) := by
    have h := Ideal.comap_map_of_surjective r hr (Ideal.span {F})
    rw [Ideal.map_span, Set.image_singleton] at h
    rw [h, hJ, Ideal.comap_map_of_surjective q hq]
    change Ideal.span {F} ⊔ RingHom.ker r =
      Ideal.span ((X (R := ℂ)) '' {i | i ≠ k}) ⊔ RingHom.ker q
    rw [hker, hrker, sup_comm]
  have hp : (Ideal.comap r (Ideal.span {r F})).IsPrime := hcom ▸ Ideal.comap_isPrime q _
  have hp' : (Ideal.span {r F}).IsPrime := by
    refine ⟨?_, ?_⟩
    · intro h
      exact hp.ne_top (by rw [h, Ideal.comap_top])
    · intro a b hab
      obtain ⟨x, rfl⟩ := hr a
      obtain ⟨y, rfl⟩ := hr b
      apply hp.mem_or_mem
      change r (x * y) ∈ Ideal.span {r F}
      rwa [map_mul]
  by_cases h : r F = 0
  · exact Or.inl h
  · exact Or.inr (IsAlgClosed.degree_eq_one_of_irreducible ℂ
      (((Ideal.span_singleton_prime h).mp hp').irreducible))



end Problem

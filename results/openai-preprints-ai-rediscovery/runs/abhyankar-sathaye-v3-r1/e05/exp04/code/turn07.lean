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

noncomputable def fixedProj (ι κ : Type*) :
    MvPolynomial (Sum ι κ) ℂ →ₐ[ℂ] MvPolynomial ι ℂ :=
  aeval (Sum.elim X (fun _ => 0))

noncomputable def fixedIncl (ι κ : Type*) :
    MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial (Sum ι κ) ℂ :=
  aeval (fun i => X (Sum.inl i))

theorem fixedProj_left (ι κ : Type*) (i : ι) :
    fixedProj ι κ (X (Sum.inl i)) = X i := aeval_X _ _

theorem fixedProj_right (ι κ : Type*) (j : κ) :
    fixedProj ι κ (X (Sum.inr j)) = 0 := aeval_X _ _

theorem fixedIncl_X (ι κ : Type*) (i : ι) :
    fixedIncl ι κ (X i) = X (Sum.inl i) := aeval_X _ _

theorem fixedProj_section (ι κ : Type*) (f : MvPolynomial ι ℂ) :
    fixedProj ι κ (fixedIncl ι κ f) = f := by
  have h : (fixedProj ι κ).comp (fixedIncl ι κ) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    change fixedProj ι κ (fixedIncl ι κ (X i)) = X i
    rw [fixedIncl_X, fixedProj_left]
  exact DFunLike.congr_fun h f

theorem fixedProj_kernel (ι κ : Type*) :
    RingHom.ker (fixedProj ι κ) =
      Ideal.span ((X (R := ℂ)) '' Set.range (Sum.inr : κ → Sum ι κ)) := by
  let J := Ideal.span ((X (R := ℂ)) '' Set.range (Sum.inr : κ → Sum ι κ))
  let p := Ideal.Quotient.mkₐ ℂ J
  have h : (p.comp (fixedIncl ι κ)).comp (fixedProj ι κ) = p := by
    apply MvPolynomial.algHom_ext
    intro i
    change p (fixedIncl ι κ (fixedProj ι κ (X i))) = p (X i)
    cases i with
    | inl i => rw [fixedProj_left, fixedIncl_X]
    | inr j =>
      rw [fixedProj_right, map_zero, map_zero]
      have hm : X (Sum.inr j) ∈ J :=
        Ideal.subset_span ⟨Sum.inr j, ⟨j, rfl⟩, rfl⟩
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr hm).symm
  apply le_antisymm
  · intro f hf
    change fixedProj ι κ f = 0 at hf
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change p f = 0
    have he : p (fixedIncl ι κ (fixedProj ι κ f)) = p f := DFunLike.congr_fun h f
    rw [← he, hf, map_zero, map_zero]
  · apply Ideal.span_le.mpr
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact fixedProj_right ι κ j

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

theorem split_diff_map {A ι κ : Type*} [CommRing A] [Algebra ℂ A]
    (s : A →ₐ[ℂ] A) (q : MvPolynomial (Sum ι κ) ℂ →ₐ[ℂ] A)
    (hq : Function.Surjective q) (w : κ → ℂ) (hw : ∀ j, w j ≠ 1)
    (hfix : ∀ i, s (q (X (Sum.inl i))) = q (X (Sum.inl i)))
    (hmove : ∀ j, s (q (X (Sum.inr j))) =
      algebraMap ℂ A (w j) * q (X (Sum.inr j))) :
    cyclicDiff s = Ideal.map q (RingHom.ker (fixedProj ι κ)) := by
  rw [cyclicDiff_presentation s q hq, fixedProj_kernel, Ideal.map_span, Set.image_image]
  have hd j : s (q (X (Sum.inr j))) - q (X (Sum.inr j)) =
      algebraMap ℂ A (w j - 1) * q (X (Sum.inr j)) := by
    rw [hmove, map_sub, map_one, sub_mul, one_mul]
  apply le_antisymm <;> apply Ideal.span_le.mpr
  · rintro _ ⟨i, rfl⟩
    change s (q (X i)) - q (X i) ∈ Ideal.span _
    cases i with
    | inl i => rw [hfix, sub_self]; exact Ideal.zero_mem _
    | inr j =>
      rw [hd]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨Sum.inr j, ⟨j, rfl⟩, rfl⟩)
  · rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    have hm : s (q (X (Sum.inr j))) - q (X (Sum.inr j)) ∈
        Ideal.span (Set.range fun i => s (q (X i)) - q (X i)) :=
      Ideal.subset_span ⟨Sum.inr j, rfl⟩
    rw [hd] at hm
    have H := Ideal.mul_mem_left _ (algebraMap ℂ A ((w j - 1)⁻¹)) hm
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr (hw j)),
      map_one, one_mul] at H

theorem fixedSquare_quotient {A B U V : Type*}
    [CommRing A] [CommRing B] [CommRing U] [CommRing V]
    [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ U] [Algebra ℂ V]
    (F : A) (q : A →ₐ[ℂ] B) (r : A →ₐ[ℂ] U) (b : U →ₐ[ℂ] A) (t : B →ₐ[ℂ] V)
    (hq : Function.Surjective q) (ht : Function.Surjective t) (hb : ∀ x, r (b x) = x)
    (hker : RingHom.ker q = Ideal.span {F})
    (hmatch : Ideal.map q (RingHom.ker r) = RingHom.ker t) :
    Nonempty ((U ⧸ Ideal.span {r F}) ≃ₐ[ℂ] V) := by
  let u := (t.comp q).comp b
  have hr : Function.Surjective r := fun x => ⟨b x, hb x⟩
  have hcom : Ideal.comap r (Ideal.span {r F}) = Ideal.comap q (RingHom.ker t) := by
    have h := Ideal.comap_map_of_surjective r hr (Ideal.span {F})
    rw [Ideal.map_span, Set.image_singleton] at h
    rw [h, ← hmatch, Ideal.comap_map_of_surjective q hq]
    change Ideal.span {F} ⊔ RingHom.ker r = RingHom.ker r ⊔ RingHom.ker q
    rw [hker, sup_comm]
  have hiff (x : U) : x ∈ Ideal.span {r F} ↔ u x = 0 := by
    have h : b x ∈ Ideal.comap r (Ideal.span {r F}) ↔ b x ∈ Ideal.comap q (RingHom.ker t) := by
      rw [hcom]
    change r (b x) ∈ Ideal.span {r F} ↔ u x = 0 at h
    simpa only [hb] using h
  have hcomp (a : A) : u (r a) = t (q a) := by
    have hm : b (r a) - a ∈ RingHom.ker r := by
      change r (b (r a) - a) = 0
      rw [map_sub, hb, sub_self]
    have ht' : q (b (r a) - a) ∈ RingHom.ker t := by
      rw [← hmatch]
      exact Ideal.mem_map_of_mem q hm
    change t (q (b (r a) - a)) = 0 at ht'
    rw [map_sub, map_sub] at ht'
    exact sub_eq_zero.mp ht'
  let I := Ideal.span {r F}
  let p := Ideal.Quotient.mkₐ ℂ I
  let l := Ideal.Quotient.liftₐ I u (fun a ha => (hiff a).mp ha)
  have hl (a) : l (p a) = u a :=
    DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp I u (fun x hx => (hiff x).mp hx)) a
  refine ⟨AlgEquiv.ofBijective l ⟨?_, ?_⟩⟩
  · intro x y heq
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ I x
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ I y
    change l (p a) = l (p d) at heq
    rw [hl, hl] at heq
    apply Ideal.Quotient.eq.mpr
    apply (hiff _).mpr
    rw [map_sub, heq, sub_self]
  · intro y
    obtain ⟨v, rfl⟩ := ht y
    obtain ⟨a, rfl⟩ := hq v
    exact ⟨p (r a), (hl (r a)).trans (hcomp a)⟩

theorem fixedScheme_polynomial_in_eigenchart {ι κ μ ν : Type*}
    (F : MvPolynomial (Sum ι κ) ℂ)
    (q : MvPolynomial (Sum ι κ) ℂ →ₐ[ℂ] MvPolynomial (Sum μ ν) ℂ)
    (hq : Function.Surjective q) (hker : RingHom.ker q = Ideal.span {F})
    (s : MvPolynomial (Sum μ ν) ℂ →ₐ[ℂ] MvPolynomial (Sum μ ν) ℂ)
    (v : κ → ℂ) (hv : ∀ j, v j ≠ 1)
    (hqfix : ∀ i, s (q (X (Sum.inl i))) = q (X (Sum.inl i)))
    (hqmove : ∀ j, s (q (X (Sum.inr j))) = C (v j) * q (X (Sum.inr j)))
    (w : ν → ℂ) (hw : ∀ j, w j ≠ 1)
    (hsfix : ∀ i, s (X (Sum.inl i)) = X (Sum.inl i))
    (hsmove : ∀ j, s (X (Sum.inr j)) = C (w j) * X (Sum.inr j)) :
    Nonempty ((MvPolynomial ι ℂ ⧸ Ideal.span {fixedProj ι κ F}) ≃ₐ[ℂ]
      MvPolynomial μ ℂ) := by
  have h₁ := split_diff_map s q hq v hv hqfix hqmove
  have h₂ := split_diff_map s (AlgHom.id ℂ (MvPolynomial (Sum μ ν) ℂ))
    (fun a => ⟨a, rfl⟩) w hw hsfix hsmove
  change cyclicDiff s = Ideal.map (RingHom.id _) (RingHom.ker (fixedProj μ ν)) at h₂
  have hmatch : Ideal.map q (RingHom.ker (fixedProj ι κ)) = RingHom.ker (fixedProj μ ν) := by
    simpa using h₁.symm.trans h₂
  exact fixedSquare_quotient F q (fixedProj ι κ) (fixedIncl ι κ) (fixedProj μ ν)
    hq (fun f => ⟨_, fixedProj_section μ ν f⟩) (fixedProj_section ι κ) hker hmatch



end Problem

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

theorem pencil_hopfian {R : Type*} [CommRing R] [IsNoetherianRing R]
    (f : R →+* R) (hf : Function.Surjective f) : Function.Injective f := by
  classical
  let j : ℕ → R →+* R := Nat.rec (RingHom.id R) (fun _ g => f.comp g)
  let I (k : ℕ) := RingHom.ker (j k)
  have hs (k : ℕ) : Function.Surjective (j k) := by
    induction k with
    | zero => exact Function.surjective_id
    | succ k ih => exact hf.comp ih
  obtain ⟨J, ⟨k, rfl⟩, hmax⟩ :=
    (wellFounded_gt : WellFounded ((· > ·) : Ideal R → Ideal R → Prop)).has_min
      (Set.range I) ⟨I 0, 0, rfl⟩
  have hle : I k ≤ I (k + 1) := by
    intro x hx
    change f (j k x) = 0
    change j k x = 0 at hx
    rw [hx, map_zero]
  have hback : I (k + 1) ≤ I k := by
    by_contra hn
    exact hmax (I (k + 1)) ⟨k + 1, rfl⟩ (lt_of_le_not_ge hle hn)
  intro a b hab
  obtain ⟨x, hx⟩ := hs k (a - b)
  have hm : x ∈ I (k + 1) := by
    change f (j k x) = 0
    rw [hx, map_sub, hab, sub_self]
  exact sub_eq_zero.mp (hx.symm.trans (show j k x = 0 from hback hm))

theorem pencil_generic_aut {n k : ℕ}
    (b : Fin k → MvPolynomial (Fin n) ℂ)
    (hb : Algebra.adjoin ℂ (Set.range b) = ⊤)
    (f : ℂ → MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ)
    (M : Matrix (Fin k) (Fin k) (Polynomial ℂ))
    (h0 : (Polynomial.evalRingHom (0 : ℂ)).mapMatrix M = 1)
    (hM : ∀ c i, f c (b i) = ∑ j, ((M i j).eval c) • b j) :
    M.det ≠ 0 ∧ ∀ c : ℂ, M.det.eval c ≠ 0 →
      ∃ e : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ,
        e.toAlgHom = f c := by
  classical
  constructor
  · intro h
    have hh := (Polynomial.evalRingHom (0 : ℂ)).map_det M
    rw [h, map_zero, h0, Matrix.det_one] at hh
    exact zero_ne_one hh
  intro c hc
  let A := (Polynomial.evalRingHom c).mapMatrix M
  have ha : IsUnit A.det := by
    apply isUnit_iff_ne_zero.mpr
    change ((Polynomial.evalRingHom c).mapMatrix M).det ≠ 0
    rwa [← RingHom.map_det]
  have hinv := Matrix.nonsing_inv_mul A ha
  have hlin (i : Fin k) : ∑ j, A⁻¹ i j • f c (b j) = b i := by
    simp_rw [hM, Finset.smul_sum, smul_smul]
    change (∑ j, ∑ l, (A⁻¹ i j * A j l) • b l) = b i
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, ← Matrix.mul_apply, hinv]
    rw [Finset.sum_eq_single i]
    · simp
    · intro l _ hl
      simp [Ne.symm hl]
    · simp
  have hs : Function.Surjective (f c) := by
    apply (AlgHom.range_eq_top _).mp
    apply top_unique
    rw [← hb]
    apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    rw [← hlin i]
    exact (f c).range.toSubmodule.sum_mem fun j _ =>
      (f c).range.toSubmodule.smul_mem _ ⟨b j, rfl⟩
  exact ⟨AlgEquiv.ofBijective (f c) ⟨pencil_hopfian (f c).toRingHom hs, hs⟩, rfl⟩

theorem pencil_scalar_cofactor {n : ℕ} (hn : 1 ≤ n)
    {F : MvPolynomial (Fin n) ℂ} (hF : QuotientIsPolynomialRing n F)
    (G : MvPolynomial (Fin n) (Polynomial ℂ)) (δ : Polynomial ℂ) (hδ : δ ≠ 0)
    (hgen : ∀ c : ℂ, δ.eval c ≠ 0 →
      ∃ e : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ,
        e F = (F - C c) * MvPolynomial.map (Polynomial.evalRingHom c) G) :
    ∃ g : Polynomial ℂ, G = C g := by
  classical
  have hI : Irreducible F := by
    simpa using Problem.allFibers_irreducible hn hF 0
  have hs (c : ℂ) (hc : δ.eval c ≠ 0) :
      ∃ a : ℂ, MvPolynomial.map (Polynomial.evalRingHom c) G = C a := by
    obtain ⟨e, he⟩ := hgen c hc
    have hu := (((MulEquiv.irreducible_iff e).2 hI).isUnit_or_isUnit he).resolve_left
      (Problem.allFibers_irreducible hn hF c).not_isUnit
    exact ⟨_, totalDegree_eq_zero_iff_eq_C.mp (isUnit_iff_totalDegree_of_isReduced.mp hu).2⟩
  refine ⟨G.coeff 0, ?_⟩
  apply MvPolynomial.ext
  intro m
  by_cases hm : 0 = m
  · subst m
    simp
  rw [MvPolynomial.coeff_C, if_neg hm]
  have hz : G.coeff m * δ = 0 := by
    apply Polynomial.funext
    intro c
    by_cases hc : δ.eval c = 0
    · simp [hc]
    obtain ⟨a, ha⟩ := hs c hc
    have h := congrArg (fun p : MvPolynomial (Fin n) ℂ => p.coeff m) ha
    change (MvPolynomial.map (Polynomial.evalRingHom c) G).coeff m = (C a).coeff m at h
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C, if_neg hm] at h
    have hc' : (G.coeff m).eval c = 0 := h
    simp [hc']
  exact (mul_eq_zero.mp hz).resolve_right hδ

open Polynomial in
theorem pencil_two_lines_obstruction (a b d e : ℂ) (g : Polynomial ℂ)
    (hg : g.eval 0 = 1)
    (hzero : -X * C a + (-X * C b + (-X * C a)^3)^2 = -X * g)
    (hone : -X * C d + (1 - X * C e + (-X * C d)^3)^2 = (1 - X) * g) :
    False := by
  have he : g = C a - X * (C b + X^2 * C a ^ 3)^2 := by
    apply mul_left_cancel₀ (neg_ne_zero.mpr (Polynomial.X_ne_zero (R := ℂ)))
    rw [← hzero]
    ring
  have ha : a = 1 := by simpa [he] using hg
  subst a
  have ht (t : ℂ) : -t * d + (1 - t * e + (-t * d)^3)^2 =
      (1 - t) * (1 - t * (b + t^2)^2) := by
    have hh := congrArg (Polynomial.eval t) hone
    simp [he] at hh
    linear_combination hh
  apply (one_ne_zero : (1 : ℂ) ≠ 0)
  linear_combination (1 / 240 : ℂ) *
    (ht 3 - ht (-3) - 4 * (ht 2 - ht (-2)) + 5 * (ht 1 - ht (-1)))

theorem pencil_no_scalar_example (A B : ℂ → ℂ → ℂ) (g : Polynomial ℂ)
    (hg : g.eval 0 = 1)
    (h : ∀ x y t : ℂ,
      (x - t * A x y) + (y - t * B x y + (x - t * A x y)^3)^2 =
      (x + (y + x^3)^2 - t) * g.eval t) : False := by
  apply pencil_two_lines_obstruction (A 0 0) (B 0 0) (A 0 1) (B 0 1) g hg
  · apply Polynomial.funext
    intro t
    have hh := h 0 0 t
    simp at hh ⊢ <;> linear_combination hh
  · apply Polynomial.funext
    intro t
    have hh := h 0 1 t
    simp at hh ⊢ <;> linear_combination hh

theorem pencil_obstructed_coordinate :
    IsCoordinate 2 ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) +
      (X (1 : Fin 2) + X (0 : Fin 2)^3)^2) := by
  classical
  let R := MvPolynomial (Fin 2) ℂ
  let x : R := X 0
  let y : R := X 1
  let f : R →ₐ[ℂ] R := aeval ![x + (y+x^3)^2, y+x^3]
  let g : R →ₐ[ℂ] R := aeval ![x - y^2, y - (x-y^2)^3]
  have hf0 : f x = x + (y+x^3)^2 :=
    aeval_X (R := ℂ) ![x + (y+x^3)^2, y+x^3] (0 : Fin 2)
  have hf1 : f y = y+x^3 :=
    aeval_X (R := ℂ) ![x + (y+x^3)^2, y+x^3] (1 : Fin 2)
  have hg0 : g x = x-y^2 :=
    aeval_X (R := ℂ) ![x-y^2, y-(x-y^2)^3] (0 : Fin 2)
  have hg1 : g y = y-(x-y^2)^3 :=
    aeval_X (R := ℂ) ![x-y^2, y-(x-y^2)^3] (1 : Fin 2)
  have hfg : f.comp g = AlgHom.id ℂ R := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change f (g x) = x
      simp only [hg0, map_sub, map_pow, hf0, hf1] <;> ring
    · change f (g y) = y
      simp only [hg1, map_sub, map_pow, hf0, hf1] <;> ring
  have hgf : g.comp f = AlgHom.id ℂ R := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change g (f x) = x
      simp only [hf0, map_add, map_pow, hg0, hg1] <;> ring
    · change g (f y) = y
      simp only [hf1, map_add, map_pow, hg0, hg1] <;> ring
  exact ⟨AlgEquiv.ofAlgHom f g hfg hgf, 0, hf0⟩



end Problem

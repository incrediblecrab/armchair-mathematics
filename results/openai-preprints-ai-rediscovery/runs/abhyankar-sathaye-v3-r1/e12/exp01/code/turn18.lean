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

-- from e05/library/l00
namespace Problem

open scoped Polynomial

theorem poleDescent_surjective
    {k B R : Type*} [Field k] [CommRing B] [Algebra k B] [CommRing R] [Algebra k R]
    (b : B →ₐ[k] R) (F : R) (pole : R → ℕ)
    (hconst : ∀ (r : R) (s : B), pole (r - b s) ≤ pole r)
    (hgrow : ∀ q : R, q ≠ 0 → pole q < pole (F * q))
    (hres : ∀ r : R, ∃ s : B, r - b s ∈ Ideal.span {F}) :
    Function.Surjective (Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _)) := by
  let E := Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _)
  have lift : ∀ d : ℕ, ∀ r : R, pole r = d → ∃ p, E p = r := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro r hd
      obtain ⟨s, hs⟩ := hres r
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hs
      have hEC : E (Polynomial.C s) = b s := by simp [E, Polynomial.eval₂AlgHom_apply]
      by_cases hz : q = 0
      · rw [hz, mul_zero, sub_eq_zero] at hq
        exact ⟨_, hEC.trans hq.symm⟩
      have hlt : pole q < d := calc
        pole q < pole (F * q) := hgrow _ hz
        _ = pole (r - b s) := congrArg pole hq.symm
        _ ≤ pole r := hconst _ _
        _ = d := hd
      obtain ⟨p, hp⟩ := ih _ hlt q rfl
      have hEX : E Polynomial.X = F := by simp [E, Polynomial.eval₂AlgHom_apply]
      refine ⟨Polynomial.C s + Polynomial.X * p, ?_⟩
      rw [map_add, map_mul, hEC, hEX, hp, ← hq]
      abel
  exact fun r => lift _ r rfl

theorem isCoordinate_of_poleDescent {m : ℕ}
    (F : MvPolynomial (Fin (m + 1)) ℂ)
    (e : (MvPolynomial (Fin (m + 1)) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin m) ℂ)
    (b : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin (m + 1)) ℂ)
    (hsec : ∀ s, e (Ideal.Quotient.mk (Ideal.span {F}) (b s)) = s)
    (pole : MvPolynomial (Fin (m + 1)) ℂ → ℕ)
    (hconst : ∀ r s, pole (r - b s) ≤ pole r)
    (hgrow : ∀ q, q ≠ 0 → pole q < pole (F * q)) :
    IsCoordinate (m + 1) F := by
  let E := Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _)
  let ρ := e.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ (Ideal.span {F}))
  have hρb (s) : ρ (b s) = s := hsec s
  have hqF : Ideal.Quotient.mk (Ideal.span {F}) F = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hρF : ρ F = 0 := by
    change e (Ideal.Quotient.mk (Ideal.span {F}) F) = 0
    rw [hqF, map_zero]
  have hF : F ≠ 0 := by
    have hd := Problem.quotientPolynomial_totalDegree_pos (n := m + 1) (by omega) (F := F) ⟨e⟩
    intro hz
    simp [hz] at hd
  have hEC (s) : E (Polynomial.C s) = b s := by simp [E, Polynomial.eval₂AlgHom_apply]
  have hEX : E Polynomial.X = F := by simp [E, Polynomial.eval₂AlgHom_apply]
  have red (p : (MvPolynomial (Fin m) ℂ)[X]) : ρ (E p) = p.coeff 0 := calc
    ρ (E p) = ρ (E (Polynomial.X * p.divX + Polynomial.C (p.coeff 0))) :=
      congrArg (fun t => ρ (E t)) (Polynomial.X_mul_divX_add p).symm
    _ = _ := by simp only [map_add, map_mul, hEX, hEC, hρF, hρb, zero_mul, zero_add]
  have hinj : Function.Injective E := by
    apply (injective_iff_map_eq_zero E).2
    intro p
    refine Polynomial.recOnHorner (M := fun t => E t = 0 → t = 0) p (fun _ => rfl) ?_ ?_
    · intro t a ht ha _ hz
      have h := red (t + Polynomial.C a)
      rw [hz, map_zero] at h
      exact (ha (by simpa [ht] using h.symm)).elim
    · intro t _ ih hz
      rw [map_mul, hEX] at hz
      rw [ih ((mul_eq_zero.mp hz).resolve_right hF), zero_mul]
  have hsurj : Function.Surjective E := by
    apply poleDescent_surjective b F pole hconst hgrow
    intro r
    refine ⟨ρ r, Ideal.Quotient.eq.mp (e.injective ?_)⟩
    exact (hsec _).symm
  have hbij : Function.Bijective E := ⟨hinj, hsurj⟩
  refine ⟨(MvPolynomial.finSuccEquiv ℂ m).trans (AlgEquiv.ofBijective E hbij), 0, ?_⟩
  rw [AlgEquiv.trans_apply, MvPolynomial.finSuccEquiv_X_zero]
  exact hEX

end Problem

-- from e05/library/l01
namespace Problem

open MvPolynomial

section PencilDescent

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]

abbrev pencilIdeal (F : R) : Ideal R := Ideal.span {F}

noncomputable abbrev pencilReduce (F : R) :
    Polynomial R →ₐ[k] Polynomial (R ⧸ pencilIdeal F) :=
  Polynomial.mapAlgHom (Ideal.Quotient.mkₐ k (pencilIdeal F))

theorem pencil_reduce_zero (F : R) (p : Polynomial R) :
    pencilReduce (k := k) F p = 0 ↔ Polynomial.C F ∣ p := by
  change Polynomial.map (Ideal.Quotient.mk (pencilIdeal F)) p = 0 ↔ _
  rw [Polynomial.ext_iff, Polynomial.C_dvd_iff_dvd_coeff]
  simp only [Polynomial.coeff_map, Polynomial.coeff_zero, Ideal.Quotient.eq_zero_iff_mem,
    pencilIdeal, Ideal.mem_span_singleton]

theorem pencil_reduce_eq_eval {F : R} (σ : Polynomial R ≃ₐ[k] Polynomial R)
    (ht : σ (Polynomial.C F) = Polynomial.C F - Polynomial.X) (p q : Polynomial R) :
    pencilReduce (k := k) F p = pencilReduce (k := k) F q ↔
      Polynomial.eval F (σ p) = Polynomial.eval F (σ q) := by
  have hz (s : Polynomial R) :
      pencilReduce (k := k) F s = 0 ↔ Polynomial.eval F (σ s) = 0 := by
    rw [pencil_reduce_zero]
    change _ ↔ (σ s).IsRoot F
    rw [← Polynomial.dvd_iff_isRoot]
    have hs : Polynomial.X - Polynomial.C F = -(σ (Polynomial.C F)) := by rw [ht]; abel
    rw [hs, neg_dvd]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨σ a, map_mul σ _ _⟩
    · rintro ⟨a, ha⟩
      refine ⟨σ.symm a, σ.injective ?_⟩
      rwa [map_mul, AlgEquiv.apply_symm_apply]
  simpa only [map_sub, Polynomial.eval_sub, sub_eq_zero] using hz (p - q)

noncomputable def pencilForward (F : R) (σ : Polynomial R ≃ₐ[k] Polynomial R) :
    R →ₐ[k] Polynomial (R ⧸ pencilIdeal F) :=
  ((pencilReduce (k := k) F).comp σ.symm.toAlgHom).comp Polynomial.CAlgHom

theorem pencilForward_bijective {F : R} (σ : Polynomial R ≃ₐ[k] Polynomial R)
    (ht : σ (Polynomial.C F) = Polynomial.C F - Polynomial.X) :
    Function.Bijective (pencilForward F σ) := by
  constructor
  · intro x y h
    change pencilReduce (k := k) F (σ.symm (Polynomial.C x)) =
      pencilReduce (k := k) F (σ.symm (Polynomial.C y)) at h
    simpa only [AlgEquiv.apply_symm_apply, Polynomial.eval_C] using
      (pencil_reduce_eq_eval σ ht _ _).mp h
  · intro y
    obtain ⟨p, hp⟩ := Polynomial.map_surjective (Ideal.Quotient.mk (pencilIdeal F))
      Ideal.Quotient.mk_surjective y
    refine ⟨Polynomial.eval F (σ p), ?_⟩
    rw [← hp]
    change pencilReduce (k := k) F (σ.symm (Polynomial.C _)) = pencilReduce (k := k) F p
    apply (pencil_reduce_eq_eval σ ht _ _).mpr
    rw [AlgEquiv.apply_symm_apply, Polynomial.eval_C]

theorem pencilForward_F {F : R} (σ : Polynomial R ≃ₐ[k] Polynomial R)
    (ht : σ (Polynomial.C F) = Polynomial.C F - Polynomial.X)
    (hx : σ Polynomial.X = Polynomial.X) :
    pencilForward F σ F = Polynomial.X := by
  have h : pencilReduce (k := k) F Polynomial.X = Polynomial.X := Polynomial.map_X _
  rw [← h]
  apply (pencil_reduce_eq_eval σ ht (σ.symm (Polynomial.C F)) _).mpr
  rw [AlgEquiv.apply_symm_apply, hx, Polynomial.eval_C, Polynomial.eval_X]

end PencilDescent

theorem pencil_irred_const {R : Type*} [CommRing R] [IsDomain R]
    {F : R} (hF : Irreducible F) : Irreducible (Polynomial.C F) := by
  refine irreducible_iff.mpr ⟨?_, ?_⟩
  · intro hu
    exact hF.not_isUnit (by simpa using hu.map (Polynomial.evalRingHom (0 : R)))
  · intro p q hpq
    have hn : Polynomial.C F ≠ 0 := by simpa using hF.ne_zero
    have hp : p ≠ 0 := fun h => hn (by rw [hpq, h, zero_mul])
    have hq : q ≠ 0 := fun h => hn (by rw [hpq, h, mul_zero])
    have hd := congrArg Polynomial.natDegree hpq
    rw [Polynomial.natDegree_C, Polynomial.natDegree_mul hp hq] at hd
    have ep := Polynomial.eq_C_of_natDegree_eq_zero (p := p) (by omega)
    have eq := Polynomial.eq_C_of_natDegree_eq_zero (p := q) (by omega)
    rw [ep, eq, ← map_mul] at hpq
    rcases hF.isUnit_or_isUnit (Polynomial.C_injective hpq) with h | h
    · exact Or.inl (ep ▸ h.map Polynomial.C)
    · exact Or.inr (eq ▸ h.map Polynomial.C)

theorem pencil_graph_forces_translation {R : Type*} [CommRing R] [IsDomain R]
    {F : R} (hF : Irreducible F) (σ : Polynomial R ≃+* Polynomial R)
    (hzero : Polynomial.eval 0 (σ (Polynomial.C F)) = F)
    (hgraph : Polynomial.eval F (σ (Polynomial.C F)) = 0) :
    σ (Polynomial.C F) = Polynomial.C F - Polynomial.X := by
  have hi := (MulEquiv.irreducible_iff σ).mpr (pencil_irred_const hF)
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hgraph
  have hu := (hi.isUnit_or_isUnit hq).resolve_left (Polynomial.not_isUnit_X_sub_C F)
  obtain ⟨a, _, rfl⟩ := Polynomial.isUnit_iff.mp hu
  have he := congrArg (Polynomial.eval 0) hq
  simp only [hzero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, zero_sub] at he
  have hc : F * (1 + a) = 0 := by linear_combination he
  have ha : a = -1 := by
    have h := (mul_eq_zero.mp hc).resolve_left hF.ne_zero
    linear_combination h
  rw [hq, ha, map_neg, map_one]
  ring

theorem isCoordinate_of_repaired_pencil {n : ℕ} {F : MvPolynomial (Fin (n+1)) ℂ}
    (hF : QuotientIsPolynomialRing (n+1) F)
    (σ : Polynomial (MvPolynomial (Fin (n+1)) ℂ) ≃ₐ[ℂ]
         Polynomial (MvPolynomial (Fin (n+1)) ℂ))
    (hx : σ Polynomial.X = Polynomial.X)
    (hzero : Polynomial.eval 0 (σ (Polynomial.C F)) = F)
    (hgraph : Polynomial.eval F (σ (Polynomial.C F)) = 0) : IsCoordinate (n+1) F := by
  have hir : Irreducible F := by
    simpa using Problem.allFibers_irreducible (by omega) hF 0
  have ht := pencil_graph_forces_translation hir σ.toRingEquiv hzero hgraph
  obtain ⟨e⟩ := hF
  let d := AlgEquiv.ofBijective (pencilForward F σ) (pencilForward_bijective σ ht)
  let m := Polynomial.mapAlgEquiv e.symm
  refine ⟨((finSuccEquiv ℂ n).trans m).trans d.symm, 0, ?_⟩
  change d.symm (m ((finSuccEquiv ℂ n) (X 0))) = F
  apply d.symm_apply_eq.mpr
  rw [finSuccEquiv_X_zero]
  change Polynomial.map e.symm.toAlgHom.toRingHom Polynomial.X = pencilForward F σ F
  rw [Polynomial.map_X, pencilForward_F σ ht hx]

end Problem

-- from e05/library/l02
namespace Problem

open scoped Polynomial

private abbrev LinePlane := (ℂ[X])[X]

private theorem degree_zero_of_dvd_base {g : LinePlane} {r : ℂ[X]}
    (hr : r ≠ 0) (hd : g ∣ Polynomial.C r) : g.natDegree = 0 := by
  have hr' : Polynomial.C r ≠ (0 : LinePlane) := by simpa using hr
  simpa using Polynomial.natDegree_le_of_dvd hd hr'

private theorem parallel_factor_degree (g : LinePlane)
    (h : g ∣ Polynomial.C (Polynomial.X : ℂ[X]) ∨
      IsCoprime (Polynomial.C (Polynomial.X : ℂ[X])) g ∧
        Nonempty ((LinePlane ⧸ Ideal.span {g}) ≃ₐ[ℂ] ℂ[X])) :
    g.natDegree = 0 := by
  rcases h with hd | ⟨⟨a, b, hab⟩, ⟨e⟩⟩
  · exact degree_zero_of_dvd_base Polynomial.X_ne_zero hd
  let u : LinePlane := Polynomial.C Polynomial.X
  let q := Ideal.Quotient.mkₐ ℂ (Ideal.span {g})
  let ψ := e.toAlgHom.comp q
  have hq : q g = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hg : ψ g = 0 := by
    change e (q g) = 0
    rw [hq, map_zero]
  change a * u + b * g = 1 at hab
  have he := congrArg ψ hab
  rw [map_add, map_mul, map_mul, hg, mul_zero, add_zero, map_one] at he
  have hu : IsUnit (ψ a * ψ u) := he.symm ▸ isUnit_one
  obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp (isUnit_of_mul_isUnit_right hu)
  have hconst : ψ (Polynomial.C (Polynomial.C c)) = Polynomial.C c := ψ.commutes c
  have hres : q u = q (Polynomial.C (Polynomial.C c)) :=
    e.injective (hc.symm.trans hconst.symm)
  have hd := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hres)
  change g ∣ Polynomial.C (Polynomial.X : ℂ[X]) - Polynomial.C (Polynomial.C c) at hd
  rw [← map_sub] at hd
  exact degree_zero_of_dvd_base (Polynomial.X_sub_C_ne_zero c) hd

set_option maxHeartbeats 800000 in
theorem straighten_disjoint_line_factors (A : (ℂ[X])[X])
    (h : ∀ g : (ℂ[X])[X], Irreducible g → g ∣ A →
      g ∣ Polynomial.C (Polynomial.X : ℂ[X]) ∨
        IsCoprime (Polynomial.C (Polynomial.X : ℂ[X])) g ∧
          Nonempty ((((ℂ[X])[X]) ⧸ Ideal.span {g}) ≃ₐ[ℂ] ℂ[X])) :
    ∃ k : ℂ[X], A = Polynomial.C k := by
  suffices H : ∀ s : LinePlane, s ∣ A → s.natDegree = 0 from
    ⟨_, Polynomial.eq_C_of_natDegree_eq_zero (H A dvd_rfl)⟩
  intro s
  induction s using WfDvdMonoid.induction_on_irreducible with
  | zero => simp
  | unit s hs =>
    obtain ⟨r, _, hr⟩ := Polynomial.isUnit_iff.mp hs
    rw [← hr]
    simp
  | mul s i hs hi ih =>
    intro hd
    have hiA : i ∣ A := (dvd_mul_right i s).trans hd
    have hsA : s ∣ A := (dvd_mul_left s i).trans hd
    have hi0 := parallel_factor_degree i (h i hi hiA)
    have hs0 := ih hsA
    exact Nat.eq_zero_of_le_zero (calc
      (i * s).natDegree ≤ i.natDegree + s.natDegree := Polynomial.natDegree_mul_le
      _ = 0 := by rw [hi0, hs0])

end Problem

-- from e05/library/l03
namespace Problem

open scoped Polynomial

private def SubstMod {R : Type*} [CommRing R] (p : R[X]) (k : R) : Prop :=
  (∀ q : R[X], ∃ d : R[X], Polynomial.C k ∣ q - d.comp p) ∧
  (∀ q : R[X], Polynomial.C k ∣ q.comp p → Polynomial.C k ∣ q)

private theorem substMod_mul {R : Type*} [CommRing R] [IsDomain R]
    (p : R[X]) {l m : R} (hl : l ≠ 0)
    (sl : SubstMod p l) (sm : SubstMod p m) : SubstMod p (l * m) := by
  constructor
  · intro q
    obtain ⟨d, t, ht⟩ := sl.1 q
    obtain ⟨b, u, hu⟩ := sm.1 t
    refine ⟨d + Polynomial.C l * b, u, ?_⟩
    rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, map_mul]
    linear_combination ht + Polynomial.C l * hu
  · intro q h
    rw [map_mul] at h
    obtain ⟨t, ht⟩ := sl.2 q ((dvd_mul_right _ _).trans h)
    obtain ⟨u, hu⟩ := h
    rw [ht, Polynomial.mul_comp, Polynomial.C_comp, mul_assoc] at hu
    have hc : Polynomial.C l ≠ 0 := by simpa using hl
    obtain ⟨b, hb⟩ := sm.2 t ⟨u, mul_left_cancel₀ hc hu⟩
    exact ⟨b, by rw [ht, hb, map_mul, mul_assoc]⟩

private theorem substMod_unit {R : Type*} [CommRing R] (p : R[X]) {k : R}
    (hk : IsUnit k) : SubstMod p k := by
  have hu : IsUnit (Polynomial.C k) := hk.map Polynomial.C
  exact ⟨fun q => ⟨0, hu.dvd⟩, fun q _ => hu.dvd⟩

private theorem coeffKernel {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (k : R) (hf : ∀ t, k ∣ t ↔ f t = 0) (q : R[X]) :
    Polynomial.C k ∣ q ↔ q.map f = 0 := by
  rw [Polynomial.C_dvd_iff_dvd_coeff]
  constructor
  · intro h
    ext i
    simpa only [Polynomial.coeff_map, Polynomial.coeff_zero] using (hf _).mp (h i)
  · intro h i
    apply (hf _).mpr
    simpa only [Polynomial.coeff_map, Polynomial.coeff_zero] using
      congrArg (fun t : S[X] => t.coeff i) h

private theorem substMod_root (p : (ℂ[X])[X]) (a b c : ℂ) (hb : b ≠ 0)
    (hp : p.map (Polynomial.evalRingHom a) = Polynomial.C b * Polynomial.X + Polynomial.C c) :
    SubstMod p (Polynomial.X - Polynomial.C a) := by
  let f := Polynomial.evalRingHom a
  let v : ℂ[X] := Polynomial.C b⁻¹ * (Polynomial.X - Polynomial.C c)
  have hl : Polynomial.C b⁻¹ * Polynomial.C b = (1 : ℂ[X]) := by
    rw [← map_mul, inv_mul_cancel₀ hb, map_one]
  have hr : Polynomial.C b * Polynomial.C b⁻¹ = (1 : ℂ[X]) := by
    rw [mul_comm, hl]
  change p.map f = _ at hp
  have hvp : v.comp (p.map f) = Polynomial.X := by
    rw [hp]
    simp only [v, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.sub_comp,
      Polynomial.X_comp, add_sub_cancel_right, ← mul_assoc, hl, one_mul]
  have hpv : (p.map f).comp v = Polynomial.X := by
    rw [hp]
    simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
      v, ← mul_assoc, hr, one_mul, sub_add_cancel]
  have hm := coeffKernel f (Polynomial.X - Polynomial.C a)
    (fun t => Polynomial.dvd_iff_isRoot.trans Polynomial.IsRoot.def)
  constructor
  · intro q
    have hs : Function.Surjective f := fun t => ⟨Polynomial.C t, by simp [f]⟩
    obtain ⟨d, hd⟩ := Polynomial.map_surjective f hs ((q.map f).comp v)
    refine ⟨d, (hm _).mpr ?_⟩
    rw [Polynomial.map_sub, Polynomial.map_comp, hd, Polynomial.comp_assoc, hvp,
      Polynomial.comp_X, sub_self]
  · intro q h
    apply (hm _).mpr
    have e := congrArg (fun t : ℂ[X] => t.comp v) ((hm _).mp h)
    simpa only [Polynomial.map_comp, Polynomial.comp_assoc, hpv,
      Polynomial.comp_X, Polynomial.zero_comp] using e

private theorem substMod_inverse {R : Type*} [CommRing R] (p : R[X]) (k : R)
    (s : SubstMod p k) : ∃ d : R[X], Polynomial.C k ∣ d.comp p - Polynomial.X ∧
      Polynomial.C k ∣ p.comp d - Polynomial.X := by
  obtain ⟨d, hd⟩ := s.1 Polynomial.X
  let f := Ideal.Quotient.mk (Ideal.span {k})
  have hm := coeffKernel f k (fun t =>
    Ideal.mem_span_singleton.symm.trans Ideal.Quotient.eq_zero_iff_mem.symm)
  refine ⟨d, dvd_sub_comm.mp hd, s.2 _ ((hm _).mpr ?_)⟩
  have e := (hm _).mp (dvd_sub_comm.mp hd)
  rw [Polynomial.map_sub, Polynomial.map_comp, Polynomial.map_X, sub_eq_zero] at e
  rw [Polynomial.map_comp, Polynomial.map_sub, Polynomial.map_comp, Polynomial.map_X,
    Polynomial.sub_comp, Polynomial.X_comp, Polynomial.comp_assoc, e, Polynomial.comp_X, sub_self]

theorem inverse_mod_of_linear_fibers (k : ℂ[X]) (hk : k ≠ 0) (p : (ℂ[X])[X])
    (h : ∀ a : ℂ, k.IsRoot a → ∃ b c : ℂ, b ≠ 0 ∧
      p.map (Polynomial.evalRingHom a) = Polynomial.C b * Polynomial.X + Polynomial.C c) :
    ∃ d : (ℂ[X])[X], Polynomial.C k ∣ d.comp p - Polynomial.X ∧
      Polynomial.C k ∣ p.comp d - Polynomial.X := by
  apply substMod_inverse
  have prod (s : Multiset ℂ) (hs : ∀ a ∈ s, k.IsRoot a) :
      SubstMod p (s.map (fun a => Polynomial.X - Polynomial.C a)).prod := by
    induction s using Multiset.induction_on with
    | empty => simpa using substMod_unit p (isUnit_one : IsUnit (1 : ℂ[X]))
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      obtain ⟨b, c, hb, hp⟩ := h a (hs a (by simp))
      exact substMod_mul p (Polynomial.X_sub_C_ne_zero a) (substMod_root p a b c hb hp)
        (ih (fun t ht => hs t (by simp [ht])))
  have hp := prod k.roots (fun a ha => (Polynomial.mem_roots hk).mp ha)
  have hu : IsUnit (Polynomial.C k.leadingCoeff) :=
    (isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hk)).map Polynomial.C
  rw [(IsAlgClosed.splits k).eq_prod_roots]
  exact substMod_mul p hu.ne_zero (substMod_unit p hu) hp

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

-- from e05/library/l04
namespace Problem

theorem axis_count_modEq {k : Type*} [Field k] [Fintype k]
    {p r : ℕ} [Fact p.Prime] (u : Fin r → k)
    (hu : ∀ i, u i ^ p = 1) (hne : ∀ i, u i ≠ 1)
    (f : k → (Fin r → k) → k)
    (hinv : ∀ x y, f x (fun i => u i * y i) = f x y) :
    Nat.card {z : k × (Fin r → k) // f z.1 z.2 = 0} ≡
      Nat.card {x : k // f x 0 = 0} [MOD p] := by
  classical
  let S := {z : k × (Fin r → k) // f z.1 z.2 = 0}
  let T : S → S := fun z =>
    ⟨(z.1.1, fun i => u i * z.1.2 i), (hinv _ _).trans z.2⟩
  have iter (m : ℕ) (z : S) :
      (T^[m] z).1 = (z.1.1, fun i => u i ^ m * z.1.2 i) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      change ((T^[m] z).1.1, fun i => u i * (T^[m] z).1.2 i) = _
      rw [ih]
      simp only [pow_succ', mul_assoc]
  have hper : T^[p ^ 1] = id := by
    funext z
    apply Subtype.ext
    simpa [hu] using iter p z
  have hzero (z : Function.fixedPoints T) : z.1.1.2 = 0 := by
    funext i
    have h := congrArg (fun t : S => t.1.2 i) z.2
    change u i * z.1.1.2 i = z.1.1.2 i at h
    have hz : (u i - 1) * z.1.1.2 i = 0 := by rw [sub_mul, one_mul, h, sub_self]
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (hne i))
  let e : Function.fixedPoints T ≃ {x : k // f x 0 = 0} :=
    { toFun := fun z => ⟨z.1.1.1, hzero z ▸ z.1.2⟩
      invFun := fun x => ⟨⟨(x.1, 0), x.2⟩, by
        apply Subtype.ext
        exact Prod.ext rfl (funext fun i => mul_zero (u i))⟩
      left_inv := fun z => by
        apply Subtype.ext
        apply Subtype.ext
        exact Prod.ext rfl (hzero z).symm
      right_inv := fun x => rfl }
  have hc := Equiv.Perm.card_fixedPoints_modEq (p := p) (n := 1) hper
  change Nat.card S ≡ _ [MOD p]
  rw [← Nat.card_congr e]
  simpa only [Nat.card_eq_fintype_card] using hc

theorem axis_count_one {k : Type*} [Field k] [Fintype k]
    {p r : ℕ} [hp : Fact p.Prime] (u : Fin r → k)
    (hu : ∀ i, u i ^ p = 1) (hne : ∀ i, u i ≠ 1)
    (f : k → (Fin r → k) → k)
    (hinv : ∀ x y, f x (fun i => u i * y i) = f x y)
    (hq : Fintype.card k ≡ 1 [MOD p])
    (hcount : Nat.card {z : k × (Fin r → k) // f z.1 z.2 = 0} = Fintype.card k ^ r)
    (hsmall : Nat.card {x : k // f x 0 = 0} < p) :
    Nat.card {x : k // f x 0 = 0} = 1 := by
  have h := axis_count_modEq u hu hne f hinv
  rw [hcount] at h
  have hq' := hq.pow r
  rw [one_pow] at hq'
  exact (h.symm.trans hq').eq_of_lt_of_lt hsmall hp.out.one_lt

end Problem

-- from e05/library/l05
namespace Problem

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

theorem axis_affine_equiv {n : ℕ} (a : ℂ) (ha : a ≠ 0)
    (v : MvPolynomial (Fin n) ℂ) :
    ∃ φ : MvPolynomial (Fin (n+1)) ℂ ≃ₐ[ℂ] MvPolynomial (Fin (n+1)) ℂ,
      φ (X 0) = C a * (X 0 - rename Fin.succ v) := by
  let R := MvPolynomial (Fin (n+1)) ℂ
  let V : R := rename Fin.succ v
  let sub (z : R) : R →ₐ[ℂ] R := aeval (Fin.cases z (fun j => X j.succ))
  have sX (z : R) (i : Fin (n+1)) :
      sub z (X i) = (Fin.cases z (fun j => X j.succ) : Fin (n+1) → R) i := by
    dsimp only [sub, R]
    first | apply MvPolynomial.aeval_X | simp [MvPolynomial.aeval_def]
  have s0 (z : R) : sub z (X 0) = z := by simpa using sX z 0
  have ss (z : R) (j : Fin n) : sub z (X j.succ) = X j.succ := by
    simpa using sX z j.succ
  have sc (z : R) (b : ℂ) : sub z (C b) = C b := (sub z).commutes b
  have fixed (z : R) : sub z V = V := by
    have he : (sub z).comp (rename (R := ℂ) (Fin.succ : Fin n → Fin (n+1))) =
        rename Fin.succ := by
      ext1 i
      change sub z (rename Fin.succ (X i)) = rename Fin.succ (X i)
      simpa only [rename_X] using ss z i
    exact DFunLike.congr_fun he v
  let f := sub (C a * (X 0 - V))
  let g := sub (C a⁻¹ * X 0 + V)
  have hl : (C a⁻¹ : R) * C a = 1 := by rw [← map_mul, inv_mul_cancel₀ ha, map_one]
  have hr : (C a : R) * C a⁻¹ = 1 := by rw [mul_comm, hl]
  have fg : f.comp g = AlgHom.id ℂ R := by
    ext1 i
    refine Fin.cases ?_ (fun j => ?_) i
    · change f (g (X 0)) = X 0
      simp only [f, g, s0, map_add, map_mul, sc, fixed, ← mul_assoc, hl, one_mul,
        sub_add_cancel]
    · change f (g (X j.succ)) = X j.succ
      simp only [f, g, ss]
  have gf : g.comp f = AlgHom.id ℂ R := by
    ext1 i
    refine Fin.cases ?_ (fun j => ?_) i
    · change g (f (X 0)) = X 0
      simp only [f, g, s0, map_sub, map_mul, sc, fixed, add_sub_cancel_right,
        ← mul_assoc, hr, one_mul]
    · change g (f (X j.succ)) = X j.succ
      simp only [f, g, ss]
  exact ⟨AlgEquiv.ofAlgHom f g fg gf, s0 _⟩

theorem axis_coordinate_of_dvd_graph {n : ℕ} (F : MvPolynomial (Fin (n+1)) ℂ)
    (v : MvPolynomial (Fin n) ℂ) (hnon : ¬ IsUnit F)
    (hdvd : F ∣ X 0 - rename Fin.succ v) :
    IsCoordinate (n+1) F := by
  obtain ⟨e, he⟩ := axis_affine_equiv (1 : ℂ) one_ne_zero v
  have hX : Irreducible (X (0 : Fin (n+1)) : MvPolynomial (Fin (n+1)) ℂ) :=
    prime_X.irreducible
  have hirr : Irreducible ((X 0 : MvPolynomial (Fin (n+1)) ℂ) - rename Fin.succ v) := by
    simpa only [he, map_one, one_mul] using (MulEquiv.irreducible_iff e).mpr hX
  obtain ⟨b, hb⟩ := hdvd
  have hub := (hirr.isUnit_or_isUnit hb).resolve_left hnon
  obtain ⟨hu, hdeg⟩ := isUnit_iff_totalDegree_of_isReduced.mp hub
  let d : ℂ := b.coeff 0
  have hb' : b = C d := totalDegree_eq_zero_iff_eq_C.mp hdeg
  have hd : d ≠ 0 := isUnit_iff_ne_zero.mp hu
  obtain ⟨φ, hφ⟩ := axis_affine_equiv d⁻¹ (inv_ne_zero hd) v
  refine ⟨φ, 0, ?_⟩
  rw [hφ, hb, hb']
  calc
    C d⁻¹ * (F * C d) = (C d⁻¹ * C d) * F := by ring
    _ = F := by rw [← map_mul, inv_mul_cancel₀ hd, map_one, one_mul]

theorem axis_coordinate_of_graph_relation {n : ℕ} (F : MvPolynomial (Fin (n+1)) ℂ)
    (w : MvPolynomial (Fin n) ℂ)
    (hpoint : ∃ z : Fin (n+1) → ℂ, eval z F = 0)
    (hp : ∃ p : Polynomial ℂ, F ∣ X 0 - Polynomial.aeval (rename Fin.succ w) p) :
    IsCoordinate (n+1) F := by
  obtain ⟨p, hp⟩ := hp
  obtain ⟨z, hz⟩ := hpoint
  have hn : ¬ IsUnit F := by
    intro hu
    have h := hu.map (eval z)
    rw [hz] at h
    exact not_isUnit_zero h
  apply axis_coordinate_of_dvd_graph F (Polynomial.aeval w p) hn
  rwa [← Polynomial.aeval_algHom_apply (rename (R := ℂ) (Fin.succ : Fin n → Fin (n+1))) w p]

end Problem

-- from e05/library/l06
namespace Problem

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
    rw [hd i] at hm
    have H := Ideal.mul_mem_left _ (algebraMap ℂ A ((w i - 1)⁻¹)) hm
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hi), map_one, one_mul] at H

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

-- from e05/library/l07
namespace Problem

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

-- from e05/library/l08
namespace Problem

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

end Problem

-- from e07/library/l00
namespace Problem

open scoped Polynomial

theorem chart_linear_dvd_iff
    {k A R : Type*} [CommRing k] [CommRing A] [CommRing R]
    [Algebra k A] [Algebra k R]
    (b : A →ₐ[k] R) (F : R) (a : A)
    (hind : Function.Injective ((Ideal.Quotient.mkₐ k (Ideal.span {F - b a})).comp b))
    (p : A[X]) :
    F - b a ∣ Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _) p ↔
      Polynomial.X - Polynomial.C a ∣ p := by
  let E := Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _)
  have hC (s : A) : E (Polynomial.C s) = b s := by
    simp [E, Polynomial.eval₂AlgHom_apply]
  have hL : E (Polynomial.X - Polynomial.C a) = F - b a := by
    simp [E, Polynomial.eval₂AlgHom_apply]
  have forward {u : A[X]} (hu : Polynomial.X - Polynomial.C a ∣ u) :
      F - b a ∣ E u := by
    obtain ⟨v, hv⟩ := hu
    exact ⟨E v, by rw [hv, map_mul, hL]⟩
  change F - b a ∣ E p ↔ _
  refine ⟨fun hp => ?_, forward⟩
  have hs : Polynomial.X - Polynomial.C a ∣ p - Polynomial.C (p.eval a) := by
    apply Polynomial.dvd_iff_isRoot.mpr
    change (p - Polynomial.C (p.eval a)).eval a = 0
    simp
  have hc : F - b a ∣ b (p.eval a) := by
    simpa only [map_sub, hC, sub_sub_cancel] using dvd_sub hp (forward hs)
  let q := Ideal.Quotient.mkₐ k (Ideal.span {F - b a})
  have hz : (q.comp b) (p.eval a) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hc)
  apply Polynomial.dvd_iff_isRoot.mpr
  change p.eval a = 0
  apply hind
  change (q.comp b) (p.eval a) = (q.comp b) 0
  rwa [map_zero]

theorem chart_cancel_linear_power
    {k A R : Type*} [CommRing k] [CommRing A] [CommRing R] [IsDomain R]
    [Algebra k A] [Algebra k R]
    (b : A →ₐ[k] R) (F : R) (a : A) (hn : F - b a ≠ 0)
    (hind : Function.Injective ((Ideal.Quotient.mkₐ k (Ideal.span {F - b a})).comp b))
    (m : ℕ) (r : R) (p : A[X])
    (hp : (F - b a)^m * r = Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _) p) :
    ∃ v : A[X], p = (Polynomial.X - Polynomial.C a)^m * v ∧
      r = Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _) v := by
  let E := Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _)
  have hL : E (Polynomial.X - Polynomial.C a) = F - b a := by
    simp [E, Polynomial.eval₂AlgHom_apply]
  change (F - b a)^m * r = E p at hp
  change ∃ v : A[X], p = _ * v ∧ r = E v
  induction m generalizing p with
  | zero =>
    rw [pow_zero, one_mul] at hp
    exact ⟨p, by rw [pow_zero, one_mul], hp⟩
  | succ m ih =>
    have hm : (F - b a) * ((F - b a)^m * r) = E p := by
      rwa [← mul_assoc, ← pow_succ']
    obtain ⟨u, hu⟩ := (chart_linear_dvd_iff b F a hind p).mp ⟨_, hm.symm⟩
    rw [hu, map_mul, hL] at hm
    obtain ⟨v, hv, hr⟩ := ih u (mul_left_cancel₀ hn hm)
    exact ⟨v, by rw [hu, hv, ← mul_assoc, ← pow_succ'], hr⟩

theorem chart_cancel_roots
    {k A R : Type*} [CommRing k] [CommRing A] [CommRing R] [IsDomain R]
    [Algebra k A] [Algebra k R]
    (b : A →ₐ[k] R) (F : R) (l : List A) :
    (∀ a ∈ l, F - b a ≠ 0 ∧
      Function.Injective ((Ideal.Quotient.mkₐ k (Ideal.span {F - b a})).comp b)) →
    ∀ r : R, (l.map (fun a => F - b a)).prod * r ∈
        (Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _)).range →
      r ∈ (Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _)).range := by
  induction l with
  | nil =>
    intro _ r hr
    simpa only [List.map_nil, List.prod_nil, one_mul] using hr
  | cons a l ih =>
    intro hall r hr
    apply ih (fun d hd => hall d (List.mem_cons_of_mem _ hd)) r
    obtain ⟨hn, hind⟩ := hall a (by simp)
    obtain ⟨p, hp⟩ := hr
    let E := Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _)
    change E p = ((a :: l).map (fun d => F - b d)).prod * r at hp
    rw [List.map_cons, List.prod_cons, mul_assoc] at hp
    have he : (F - b a)^1 * ((l.map (fun d => F - b d)).prod * r) = E p := by
      rw [pow_one]
      exact hp.symm
    obtain ⟨v, _, hv⟩ := chart_cancel_linear_power b F a hn hind 1 _ p he
    exact ⟨v, hv.symm⟩

open MvPolynomial

theorem isCoordinate_of_single_chart {m : ℕ}
    (F : MvPolynomial (Fin (m + 1)) ℂ)
    (b : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin (m + 1)) ℂ)
    (l : List (MvPolynomial (Fin m) ℂ))
    (hres : ∀ a ∈ l, F - b a ≠ 0 ∧
      Function.Injective ((Ideal.Quotient.mkₐ ℂ (Ideal.span {F - b a})).comp b))
    (hinv : ∀ i : Fin (m + 1), (l.map (fun a => F - b a)).prod * X i ∈
      (Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _)).range) :
    IsCoordinate (m + 1) F := by
  classical
  let E := Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _)
  have hX (i : Fin (m + 1)) : ∃ p, E p = X i :=
    chart_cancel_roots b F l hres (X i) (hinv i)
  choose v hv using hX
  let s : MvPolynomial (Fin (m+1)) ℂ →ₐ[ℂ] (MvPolynomial (Fin m) ℂ)[X] :=
    MvPolynomial.aeval v
  have hes : E.comp s = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    change E (s (X i)) = X i
    have h : s (X i) = v i := MvPolynomial.aeval_X _ _
    exact (congrArg E h).trans (hv i)
  let e := MvPolynomial.finSuccEquiv ℂ m
  let θ := E.comp e.toAlgHom
  have hs : Function.Surjective θ := by
    intro y
    refine ⟨e.symm (s y), ?_⟩
    change E (e (e.symm (s y))) = y
    rw [AlgEquiv.apply_symm_apply]
    exact DFunLike.congr_fun hes y
  refine ⟨AlgEquiv.ofBijective θ ⟨Problem.pencil_hopfian θ.toRingHom hs, hs⟩, 0, ?_⟩
  change E ((MvPolynomial.finSuccEquiv ℂ m) (X 0)) = F
  rw [MvPolynomial.finSuccEquiv_X_zero]
  simp [E, Polynomial.eval₂AlgHom_apply]

end Problem

-- from e07/library/l01
namespace Problem

open scoped Polynomial

theorem chart_graph_division
    {k A R : Type*} [CommRing k] [CommRing A] [CommRing R] [IsDomain R]
    [Algebra k A] [Algebra k R]
    (b : A →ₐ[k] R) (π f : A) (u y : R)
    (hn : b π ≠ 0) (hu : u - b f = b π * y)
    (hres : ∀ s : A, b π ∣ b s → π ∣ s) (r : R) :
    (∃ p : A[X], Polynomial.eval₂AlgHom b u (fun _ => Commute.all _ _) p = b π * r) ↔
    ∃ (s : A) (q : A[X]),
      r = b s + y * Polynomial.eval₂AlgHom b u (fun _ => Commute.all _ _) q := by
  let E := Polynomial.eval₂AlgHom b u (fun _ => Commute.all _ _)
  let L : A[X] := Polynomial.X - Polynomial.C f
  have hC (s : A) : E (Polynomial.C s) = b s := by
    simp [E, Polynomial.eval₂AlgHom_apply]
  have hL : E L = b π * y := by
    simpa [E, L, Polynomial.eval₂AlgHom_apply] using hu
  change (∃ p : A[X], E p = b π * r) ↔ ∃ (s : A) (q : A[X]), r = b s + y * E q
  constructor
  · rintro ⟨p, hp⟩
    have hd : L ∣ p - Polynomial.C (p.eval f) := by
      apply Polynomial.dvd_iff_isRoot.mpr
      change (p - Polynomial.C (p.eval f)).eval f = 0
      simp
    obtain ⟨q, hq⟩ := hd
    have he := congrArg E hq
    rw [map_sub, hC, map_mul, hL, hp] at he
    have hb : b (p.eval f) = b π * (r - y * E q) := by
      linear_combination -he
    obtain ⟨s, hs⟩ := hres _ ⟨_, hb⟩
    rw [hs, map_mul b] at he
    refine ⟨s, q, mul_left_cancel₀ hn ?_⟩
    linear_combination he
  · rintro ⟨s, q, hr⟩
    refine ⟨Polynomial.C (π * s) + L * q, ?_⟩
    rw [map_add, hC, map_mul b, map_mul E, hL, hr]
    ring

end Problem

-- from e07/library/l02
namespace Problem

open scoped Polynomial

theorem exchange_fixedPoint_quotients {R : Type*} [CommRing R] (p q : R[X]) :
    Nonempty ((R[X] ⧸ Ideal.span {Polynomial.X - Polynomial.aeval q p}) ≃ₐ[R]
      (R[X] ⧸ Ideal.span {Polynomial.X - Polynomial.aeval p q})) := by
  let S (v : R[X]) : R[X] →ₐ[R] R[X] := Polynomial.aeval v
  have sX (v : R[X]) : S v Polynomial.X = v := Polynomial.aeval_X v
  let I (u v : R[X]) : Ideal R[X] := Ideal.span {Polynomial.X - S v u}
  let π (u v : R[X]) := Ideal.Quotient.mkₐ R (I u v)
  let m (u v : R[X]) := (π v u).comp (S u)
  have cycle (u v : R[X]) : (m v u).comp (S u) = π u v := by
    apply Polynomial.algHom_ext
    change π u v (S v (S u Polynomial.X)) = π u v Polynomial.X
    rw [sX]
    exact (Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_singleton _))).symm
  have kills (u v r : R[X]) (hr : r ∈ I u v) : m u v r = 0 := by
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hr
    rw [ht, map_mul, map_sub]
    change (π v u (S u Polynomial.X) - m u v (S v u)) * m u v t = 0
    rw [sX, show m u v (S v u) = π v u u from DFunLike.congr_fun (cycle v u) u,
      sub_self, zero_mul]
  let L (u v : R[X]) := Ideal.Quotient.liftₐ (I u v) (m u v) (kills u v)
  have lift_mk (u v r : R[X]) : L u v (π u v r) = m u v r :=
    DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp (I u v) (m u v) (kills u v)) r
  have inv (u v : R[X]) : (L v u).comp (L u v) = AlgHom.id R _ := by
    apply AlgHom.ext
    intro z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mkₐ_surjective R (I u v) z
    change L v u (L u v (π u v r)) = π u v r
    rw [lift_mk]
    change L v u (π v u (S u r)) = π u v r
    rw [lift_mk]
    exact DFunLike.congr_fun (cycle u v) r
  exact ⟨AlgEquiv.ofAlgHom (L p q) (L q p) (inv q p) (inv p q)⟩

end Problem

-- from e07/library/l03
namespace Problem

open scoped Polynomial

theorem exchange_lift_fixing_divisor {k R : Type*} [CommRing k] [CommRing R]
    [IsDomain R] [Algebra k R] (a : R) (ha : a ≠ 0) (q : R[X])
    (σ : R[X] ≃ₐ[k] R[X]) (haσ : σ (Polynomial.C a) = Polynomial.C a)
    (hXσ : σ Polynomial.X = Polynomial.X - Polynomial.C a * q) :
    ∃ τ : R[X] ≃ₐ[k] R[X], τ Polynomial.X =
      Polynomial.X - Polynomial.aeval (Polynomial.C a * Polynomial.X : R[X]) q := by
  let ρ : R[X] →ₐ[k] R[X] :=
    (Polynomial.aeval (Polynomial.C a * Polynomial.X : R[X]) :
      R[X] →ₐ[R] R[X]).restrictScalars k
  have rC (r : R) : ρ (Polynomial.C r) = Polynomial.C r :=
    (Polynomial.aeval (Polynomial.C a * Polynomial.X : R[X])).commutes r
  have rX : ρ Polynomial.X = Polynomial.C a * Polynomial.X := Polynomial.aeval_X _
  have ext' (f g : R[X] →ₐ[k] R[X])
      (hc : ∀ r : R, f (Polynomial.C r) = g (Polynomial.C r))
      (hx : f Polynomial.X = g Polynomial.X) : f = g := by
    apply AlgHom.ext
    intro p
    induction p using Polynomial.induction_on' with
    | add p t hp ht => simp only [map_add, hp, ht]
    | monomial n r =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow, hc, hx]
  let L (f : R[X] →ₐ[k] R[X]) (v : R[X]) :=
    Polynomial.eval₂AlgHom ((ρ.comp f).comp Polynomial.CAlgHom) v
      (fun _ => Commute.all _ _)
  have lC (f : R[X] →ₐ[k] R[X]) (v : R[X]) (r : R) :
      L f v (Polynomial.C r) = ρ (f (Polynomial.C r)) := by
    simp [L, Polynomial.eval₂AlgHom_apply]
  have lX (f : R[X] →ₐ[k] R[X]) (v : R[X]) : L f v Polynomial.X = v := by
    simp [L, Polynomial.eval₂AlgHom_apply]
  have natural (f : R[X] →ₐ[k] R[X]) (v : R[X])
      (hf : f (Polynomial.C a) = Polynomial.C a)
      (hv : Polynomial.C a * v = ρ (f Polynomial.X)) (p : R[X]) :
      L f v (ρ p) = ρ (f p) := by
    have e : (L f v).comp ρ = ρ.comp f := by
      apply ext'
      · intro r
        change L f v (ρ (Polynomial.C r)) = ρ (f (Polynomial.C r))
        rw [rC, lC]
      · change L f v (ρ Polynomial.X) = ρ (f Polynomial.X)
        rw [rX, map_mul, lC, hf, rC, lX, hv]
    exact DFunLike.congr_fun e p
  have unique' (f : R[X] →ₐ[k] R[X]) (h : ∀ p : R[X], f (ρ p) = ρ p) :
      f = AlgHom.id k _ := by
    have hc (r : R) : f (Polynomial.C r) = Polynomial.C r := by
      simpa only [rC] using h (Polynomial.C r)
    apply ext' _ _ hc
    change f Polynomial.X = Polynomial.X
    apply mul_left_cancel₀ (show (Polynomial.C a : R[X]) ≠ 0 by simpa using ha)
    simpa only [rX, map_mul, hc] using h Polynomial.X
  have hai : σ.symm (Polynomial.C a) = Polynomial.C a := by
    apply σ.injective
    rw [AlgEquiv.apply_symm_apply, haσ]
  have hXi : σ.symm Polynomial.X = Polynomial.X + Polynomial.C a * σ.symm q := by
    have e := congrArg σ.symm hXσ
    rw [AlgEquiv.symm_apply_apply, map_sub, map_mul, hai] at e
    linear_combination -e
  let G := Polynomial.X - ρ q
  let H := Polynomial.X + ρ (σ.symm q)
  have nf := natural σ.toAlgHom G haσ (by
    change Polynomial.C a * (Polynomial.X - ρ q) = ρ (σ Polynomial.X)
    rw [hXσ, map_sub, rX, map_mul, rC, mul_sub])
  have ni := natural σ.symm.toAlgHom H hai (by
    change Polynomial.C a * (Polynomial.X + ρ (σ.symm q)) = ρ (σ.symm Polynomial.X)
    rw [hXi, map_add, rX, map_mul, rC, mul_add])
  refine ⟨AlgEquiv.ofAlgHom (L σ.toAlgHom G) (L σ.symm.toAlgHom H)
    (unique' _ ?_) (unique' _ ?_), lX _ _⟩
  · intro p
    change L σ.toAlgHom G (L σ.symm.toAlgHom H (ρ p)) = ρ p
    rw [ni, nf]
    exact congrArg ρ (σ.apply_symm_apply p)
  · intro p
    change L σ.symm.toAlgHom H (L σ.toAlgHom G (ρ p)) = ρ p
    rw [nf, ni]
    exact congrArg ρ (σ.symm_apply_apply p)

end Problem

-- from e07/library/l04
namespace Problem

open scoped Polynomial

noncomputable def infinityAtProduct (r : ℂ[X]) : (ℂ[X])[X] :=
  (r.map (Polynomial.C : ℂ →+* ℂ[X])).comp
    (Polynomial.C (Polynomial.X : ℂ[X]) * Polynomial.X)

private theorem infinityAtProduct_specializes (r : ℂ[X]) :
    (infinityAtProduct r).map (Polynomial.evalRingHom (0 : ℂ)) =
      Polynomial.C (r.eval 0) := by
  have hi : (Polynomial.evalRingHom (0 : ℂ)).comp
      (Polynomial.C : ℂ →+* ℂ[X]) = RingHom.id ℂ := by
    apply RingHom.ext
    intro a
    exact Polynomial.eval_C
  have hz : (Polynomial.C (Polynomial.X : ℂ[X]) * Polynomial.X).map
      (Polynomial.evalRingHom (0 : ℂ)) = Polynomial.C 0 := by simp
  rw [infinityAtProduct, Polynomial.map_comp, Polynomial.map_map, hi,
    Polynomial.map_id, hz, Polynomial.comp_C]

noncomputable def infinityTail (r h : ℂ[X]) : (ℂ[X])[X] :=
  Polynomial.X * infinityAtProduct r ^ 2 + infinityAtProduct h

theorem infinityFamily_coordinate (m : ℕ) (r h : ℂ[X]) (hr : r.eval 0 ≠ 0) :
    IsCoordinate 3
      (planeCoeffHom ((Polynomial.X : ℂ[X]) ^ m) * MvPolynomial.X 2 +
        (infinityTail r h).eval₂ planeCoeffHom (MvPolynomial.X 1)) := by
  let k := (Polynomial.X : ℂ[X]) ^ m
  have hk : k ≠ 0 := pow_ne_zero m Polynomial.X_ne_zero
  have hf (a : ℂ) (ha : k.IsRoot a) :
      ∃ b c : ℂ, b ≠ 0 ∧ (infinityTail r h).map (Polynomial.evalRingHom a) =
        Polynomial.C b * Polynomial.X + Polynomial.C c := by
    have H : a ^ m = 0 := by simpa [k, Polynomial.IsRoot.def] using ha
    have e : a = 0 := by
      by_contra hn
      exact pow_ne_zero m hn H
    subst a
    refine ⟨r.eval 0 ^ 2, h.eval 0, pow_ne_zero _ hr, ?_⟩
    simp only [infinityTail, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X,
      Polynomial.map_pow, infinityAtProduct_specializes, map_pow, mul_comm]
  obtain ⟨d, hl, hr'⟩ := inverse_mod_of_linear_fibers k hk (infinityTail r h) hf
  exact coordinate_of_inverse_mod k hk _ d hl hr'

end Problem

-- from e08/library/l00
namespace Problem

open scoped Polynomial

theorem chart_reflect_of_residue_kernel
    {k A R : Type*} [CommRing k] [CommRing A] [CommRing R] [Algebra k A] [Algebra k R]
    (b : A →ₐ[k] R) (u : R) (d f : A)
    (hker : RingHom.ker ((Ideal.Quotient.mkₐ k (Ideal.span {b d})).comp
      (Polynomial.eval₂AlgHom b u (fun _ => Commute.all _ _))) ≤
      Ideal.span ({Polynomial.C d, Polynomial.X - Polynomial.C f} : Set A[X])) :
    ∀ a : A, b d ∣ b a → d ∣ a := by
  let I : Ideal A := Ideal.span {d}
  have hle : Ideal.span ({Polynomial.C d, Polynomial.X - Polynomial.C f} : Set A[X]) ≤
      Ideal.comap (Polynomial.evalRingHom f) I := by
    apply Ideal.span_le.mpr
    intro g hg
    change g.eval f ∈ I
    rcases Set.mem_insert_iff.mp hg with h | h
    · subst g
      rw [Polynomial.eval_C]
      exact Ideal.subset_span (Set.mem_singleton d)
    · obtain rfl := Set.mem_singleton_iff.mp h
      simp
  intro a ha
  have hm : Polynomial.C a ∈ RingHom.ker ((Ideal.Quotient.mkₐ k (Ideal.span {b d})).comp
      (Polynomial.eval₂AlgHom b u (fun _ => Commute.all _ _))) := by
    change Ideal.Quotient.mk _ (Polynomial.eval₂ b.toRingHom u (Polynomial.C a)) = 0
    rw [Polynomial.eval₂_C]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ha)
  have he := hle (hker hm)
  change (Polynomial.C a).eval f ∈ I at he
  rw [Polynomial.eval_C] at he
  exact Ideal.mem_span_singleton.mp he

theorem chart_repair_graph
    {k A R : Type*} [CommRing k] [CommRing A] [CommRing R] [IsDomain R]
    [Algebra k A] [Algebra k R]
    (b : A →ₐ[k] R) (d f : A) (u y : R)
    (hn : b d ≠ 0) (hu : u - b f = b d * y)
    (hres : ∀ s : A, b d ∣ b s → d ∣ s) (r : R)
    (hr : b d * r ∈ (Polynomial.eval₂AlgHom b u (fun _ => Commute.all _ _)).range) :
    r ∈ (Polynomial.eval₂AlgHom b y (fun _ => Commute.all _ _)).range := by
  let E (v : R) := Polynomial.eval₂AlgHom b v (fun _ => Commute.all _ _)
  let S := (E y).range
  have eC (v : R) (a : A) : E v (Polynomial.C a) = b a := by
    simp [E, Polynomial.eval₂AlgHom_apply]
  have eX (v : R) : E v Polynomial.X = v := by
    simp [E, Polynomial.eval₂AlgHom_apply]
  have hc (a : A) : b a ∈ S := ⟨Polynomial.C a, eC y a⟩
  have hy : y ∈ S := ⟨Polynomial.X, eX y⟩
  have hU : u ∈ S := by
    rw [show u = b f + b d * y by linear_combination hu]
    exact S.add_mem (hc f) (S.mul_mem (hc d) hy)
  have old (p : A[X]) : E u p ∈ S := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, eC, eX]
      exact S.mul_mem (hc a) (S.pow_mem hU n)
  obtain ⟨s, q, h⟩ := (Problem.chart_graph_division b d f u y hn hu hres r).mp hr
  rw [h]
  exact S.add_mem (hc s) (S.mul_mem hy (old q))

theorem chart_repair_from_exact_kernel
    {k A R : Type*} [CommRing k] [CommRing A] [CommRing R] [IsDomain R]
    [Algebra k A] [Algebra k R]
    (b : A →ₐ[k] R) (u : R) (d f : A) (hn : b d ≠ 0)
    (hker : RingHom.ker ((Ideal.Quotient.mkₐ k (Ideal.span {b d})).comp
      (Polynomial.eval₂AlgHom b u (fun _ => Commute.all _ _))) =
      Ideal.span ({Polynomial.C d, Polynomial.X - Polynomial.C f} : Set A[X])) :
    ∃ y : R, u - b f = b d * y ∧
      ∀ r : R, b d * r ∈ (Polynomial.eval₂AlgHom b u (fun _ => Commute.all _ _)).range →
        r ∈ (Polynomial.eval₂AlgHom b y (fun _ => Commute.all _ _)).range := by
  let E := Polynomial.eval₂AlgHom b u (fun _ => Commute.all _ _)
  have hm : Polynomial.X - Polynomial.C f ∈
      RingHom.ker ((Ideal.Quotient.mkₐ k (Ideal.span {b d})).comp E) :=
    hker ▸ Ideal.subset_span (by simp)
  change Ideal.Quotient.mk (Ideal.span {b d}) (E (Polynomial.X - Polynomial.C f)) = 0 at hm
  have he : E (Polynomial.X - Polynomial.C f) = u - b f := by
    simp [E, Polynomial.eval₂AlgHom_apply]
  rw [he] at hm
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hm)
  exact ⟨y, hy, chart_repair_graph b d f u y hn hy
    (chart_reflect_of_residue_kernel b u d f hker.le)⟩

theorem triangular_repair_kernel {A : Type*} [CommRing A] (d f : A) :
    RingHom.ker ((Ideal.Quotient.mkₐ A (Ideal.span {Polynomial.C d})).comp
      (Polynomial.aeval (Polynomial.C f + Polynomial.C d * Polynomial.X : A[X]))) =
      Ideal.span ({Polynomial.C d, Polynomial.X - Polynomial.C f} : Set A[X]) := by
  let v : A[X] := Polynomial.C f + Polynomial.C d * Polynomial.X
  let S : A[X] →ₐ[A] A[X] := Polynomial.aeval v
  let Q := Ideal.Quotient.mkₐ A (Ideal.span {Polynomial.C d})
  let I := Ideal.span ({Polynomial.C d, Polynomial.X - Polynomial.C f} : Set A[X])
  have sC (a : A) : S (Polynomial.C a) = Polynomial.C a := S.commutes a
  have sX : S Polynomial.X = v := Polynomial.aeval_X _
  have diviff (p : A[X]) : p ∈ RingHom.ker (Q.comp S) ↔ Polynomial.C d ∣ S p :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have hin : I ≤ RingHom.ker (Q.comp S) := by
    apply Ideal.span_le.mpr
    intro g hg
    apply (diviff g).mpr
    rcases Set.mem_insert_iff.mp hg with h | h
    · subst g
      rw [sC]
    · obtain rfl := Set.mem_singleton_iff.mp h
      rw [map_sub, sX, sC]
      exact ⟨Polynomial.X, by dsimp [v]; ring⟩
  refine le_antisymm ?_ hin
  intro p hp
  obtain ⟨q, hq⟩ : Polynomial.X - Polynomial.C f ∣ p - Polynomial.C (p.eval f) := by
    apply Polynomial.dvd_iff_isRoot.mpr
    change (p - Polynomial.C (p.eval f)).eval f = 0
    simp
  have hL : Polynomial.X - Polynomial.C f ∈ I := Ideal.subset_span (by simp)
  have hc : Polynomial.C d ∈ I := Ideal.subset_span (by simp)
  have hrem : p - Polynomial.C (p.eval f) ∈ I := by
    rw [hq]
    exact I.mul_mem_right q hL
  have hconst : Polynomial.C (p.eval f) ∈ RingHom.ker (Q.comp S) := by
    simpa only [sub_sub_cancel] using (RingHom.ker (Q.comp S)).sub_mem hp (hin hrem)
  obtain ⟨w, hw⟩ := (diviff _).mp hconst
  rw [sC] at hw
  have hd := congrArg (Polynomial.eval (0 : A)) hw
  simp only [Polynomial.eval_C, Polynomial.eval_mul] at hd
  have hmem : Polynomial.C (p.eval f) ∈ I := by
    rw [hd, map_mul]
    exact I.mul_mem_right _ hc
  simpa only [sub_add_cancel] using I.add_mem hrem hmem

end Problem

-- from e08/library/l01
namespace Problem

open MvPolynomial

abbrev RepairPlane := MvPolynomial (Fin 2) ℂ

theorem scalar_repair_chart {R : Type*} [CommRing R] [Algebra ℂ R]
    (b : RepairPlane →ₐ[ℂ] R) (σ : RepairPlane ≃ₐ[ℂ] RepairPlane)
    (F d y : R) (hd : Ideal.Quotient.mk (Ideal.span {F}) d = 1)
    (hy : b (σ (X 1)) = d * y) :
    ∃ b' : RepairPlane →ₐ[ℂ] R,
      b' (σ (X 0)) = b (σ (X 0)) ∧ b' (σ (X 1)) = y ∧
      ∀ p : RepairPlane, F ∣ b' p - b p := by
  let t : RepairPlane →ₐ[ℂ] R := aeval ![b (σ (X 0)), y]
  let b' := t.comp σ.symm.toAlgHom
  have ht (p : RepairPlane) : b' (σ p) = t p := by
    change t (σ.symm (σ p)) = t p
    rw [AlgEquiv.symm_apply_apply]
  have h0 : b' (σ (X 0)) = b (σ (X 0)) :=
    (ht _).trans (show t (X 0) = _ from aeval_X _ _)
  have h1 : b' (σ (X 1)) = y :=
    (ht _).trans (show t (X 1) = _ from aeval_X _ _)
  let q := Ideal.Quotient.mkₐ ℂ (Ideal.span {F})
  have he : (q.comp b').comp σ.toAlgHom = (q.comp b).comp σ.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    change q (b' (σ (X i))) = q (b (σ (X i)))
    fin_cases i
    · exact congrArg q h0
    · change q (b' (σ (X 1))) = q (b (σ (X 1)))
      rw [h1, hy, map_mul, show q d = 1 from hd, one_mul]
  refine ⟨b', h0, h1, fun p => Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp ?_)⟩
  change q (b' p) = q (b p)
  have h := DFunLike.congr_fun he (σ.symm p)
  change q (b' (σ (σ.symm p))) = q (b (σ (σ.symm p))) at h
  rwa [AlgEquiv.apply_symm_apply] at h

theorem repair_plane_chain {R : Type*} [CommRing R] [Algebra ℂ R]
    (D : Derivation ℂ R R) (b : RepairPlane →ₐ[ℂ] R) (p : RepairPlane) :
    D (b p) = b (pderiv 0 p) * D (b (X 0)) + b (pderiv 1 p) * D (b (X 1)) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    ring
  | mul_X p i hp =>
    fin_cases i <;>
      simp [map_mul, Derivation.leibniz, smul_eq_mul, hp, MvPolynomial.pderiv_X] <;> ring

noncomputable def repairMinor (p q : RepairPlane) : RepairPlane :=
  pderiv 0 p * pderiv 1 q - pderiv 1 p * pderiv 0 q

theorem repair_minor_change {R : Type*} [CommRing R] [Algebra ℂ R]
    (D E : Derivation ℂ R R) (b : RepairPlane →ₐ[ℂ] R) (p q : RepairPlane) :
    D (b p) * E (b q) - E (b p) * D (b q) =
      b (repairMinor p q) *
        (D (b (X 0)) * E (b (X 1)) - E (b (X 0)) * D (b (X 1))) := by
  rw [repair_plane_chain D b p, repair_plane_chain E b q,
    repair_plane_chain E b p, repair_plane_chain D b q]
  simp only [repairMinor, map_sub, map_mul]
  ring

theorem repair_automorphism_minor (σ : RepairPlane ≃ₐ[ℂ] RepairPlane) :
    ∃ a : ℂ, a ≠ 0 ∧ repairMinor (σ (X 0)) (σ (X 1)) = C a := by
  have h := repair_minor_change (pderiv 0) (pderiv 1) σ.toAlgHom
    (σ.symm (X 0)) (σ.symm (X 1))
  change pderiv 0 (σ (σ.symm (X 0))) * pderiv 1 (σ (σ.symm (X 1))) -
    pderiv 1 (σ (σ.symm (X 0))) * pderiv 0 (σ (σ.symm (X 1))) =
    σ (repairMinor (σ.symm (X 0)) (σ.symm (X 1))) *
      repairMinor (σ (X 0)) (σ (X 1)) at h
  simp only [AlgEquiv.apply_symm_apply] at h
  have hone : (pderiv 0 (X 0) * pderiv 1 (X 1) -
      pderiv 1 (X 0) * pderiv 0 (X 1) : RepairPlane) = 1 := by
    simp [MvPolynomial.pderiv_X]
  rw [hone] at h
  have hu := isUnit_of_mul_isUnit_right (h ▸ isUnit_one)
  obtain ⟨ha, hd⟩ := isUnit_iff_totalDegree_of_isReduced.mp hu
  exact ⟨_, isUnit_iff_ne_zero.mp ha, totalDegree_eq_zero_iff_eq_C.mp hd⟩

def repairJac {R : Type*} [CommRing R] [Algebra ℂ R]
    (D E G : Derivation ℂ R R) (F u v : R) : R :=
  D F * (E u * G v - G u * E v) +
  E F * (G u * D v - D u * G v) +
  G F * (D u * E v - E u * D v)

theorem repairJac_change {R : Type*} [CommRing R] [Algebra ℂ R]
    (D E G : Derivation ℂ R R) (F : R) (b : RepairPlane →ₐ[ℂ] R) (p q : RepairPlane) :
    repairJac D E G F (b p) (b q) =
      b (repairMinor p q) * repairJac D E G F (b (X 0)) (b (X 1)) := by
  unfold repairJac
  rw [repair_minor_change E G b p q, repair_minor_change G D b p q,
    repair_minor_change D E b p q]
  ring

theorem repairJac_scale {R : Type*} [CommRing R] [Algebra ℂ R]
    (D E G : Derivation ℂ R R) (F u v : R) (s : ℂ) :
    repairJac D E G F u ((1 - algebraMap ℂ R s * F) * v) =
      (1 - algebraMap ℂ R s * F) * repairJac D E G F u v := by
  simp [repairJac, Derivation.leibniz, smul_eq_mul] <;> ring

theorem scalar_repair_jacobian {R : Type*} [CommRing R] [IsDomain R] [Algebra ℂ R]
    (D E G : Derivation ℂ R R) (F : R) (s : ℂ)
    (b b' : RepairPlane →ₐ[ℂ] R) (σ : RepairPlane ≃ₐ[ℂ] RepairPlane)
    (h0 : b' (σ (X 0)) = b (σ (X 0)))
    (h1 : b (σ (X 1)) = (1 - algebraMap ℂ R s * F) * b' (σ (X 1))) :
    (1 - algebraMap ℂ R s * F) * repairJac D E G F (b' (X 0)) (b' (X 1)) =
      repairJac D E G F (b (X 0)) (b (X 1)) := by
  obtain ⟨a, ha, hm⟩ := repair_automorphism_minor σ
  have ch (t : RepairPlane →ₐ[ℂ] R) :
      repairJac D E G F (t (σ (X 0))) (t (σ (X 1))) =
        algebraMap ℂ R a * repairJac D E G F (t (X 0)) (t (X 1)) := by
    rw [repairJac_change, hm]
    exact congrArg (fun z : R => z * repairJac D E G F (t (X 0)) (t (X 1))) (t.commutes a)
  have hn := ((isUnit_iff_ne_zero.mpr ha).map (algebraMap ℂ R)).ne_zero
  apply mul_left_cancel₀ hn
  calc
    _ = (1 - algebraMap ℂ R s * F) * repairJac D E G F (b' (σ (X 0))) (b' (σ (X 1))) := by
      rw [ch b']
      ring
    _ = repairJac D E G F (b (σ (X 0))) (b (σ (X 1))) := by rw [h0, h1, repairJac_scale]
    _ = _ := ch b

theorem repair_factor_degree {ι : Type*} (F : MvPolynomial ι ℂ)
    (hF : 0 < F.totalDegree) {s : ℂ} (hs : s ≠ 0) :
    (1 - C s * F).totalDegree = F.totalDegree := by
  have hn : F ≠ 0 := by intro h; simp [h] at hF
  have hc : (C s : MvPolynomial ι ℂ) ≠ 0 := by simpa using hs
  have hm : (C s * F).totalDegree = F.totalDegree := by
    rw [totalDegree_mul_of_isDomain hc hn, totalDegree_C, zero_add]
  have upper := totalDegree_sub (1 : MvPolynomial ι ℂ) (C s * F)
  have lower := totalDegree_sub (1 : MvPolynomial ι ℂ) (1 - C s * F)
  rw [sub_sub_cancel] at lower
  have h1 : (1 : MvPolynomial ι ℂ).totalDegree = 0 := by simp
  exact Nat.le_antisymm (by simpa only [hm, h1, Nat.zero_max] using upper)
    (by simpa only [hm, h1, Nat.zero_max] using lower)

theorem scalar_repair_degree_budget {ι : Type*} (F : MvPolynomial ι ℂ)
    (hF : 0 < F.totalDegree) (J : ℕ → MvPolynomial ι ℂ) (s : ℕ → ℂ) (N : ℕ)
    (hJ : J 0 ≠ 0)
    (step : ∀ i < N, s i ≠ 0 ∧ J i = (1 - C (s i) * F) * J (i + 1)) :
    N * F.totalDegree + (J N).totalDegree = (J 0).totalDegree := by
  have aux : ∀ i ≤ N, J i ≠ 0 ∧
      i * F.totalDegree + (J i).totalDegree = (J 0).totalDegree := by
    intro i
    induction i with
    | zero => intro _; exact ⟨hJ, by simp⟩
    | succ i ih =>
      intro hi
      obtain ⟨hn, he⟩ := ih (by omega)
      obtain ⟨hs, hstep⟩ := step i (by omega)
      have hd : 1 - C (s i) * F ≠ 0 := fun h => hn (by rw [hstep, h, zero_mul])
      have hn' : J (i + 1) ≠ 0 := fun h => hn (by rw [hstep, h, mul_zero])
      have hdeg := congrArg MvPolynomial.totalDegree hstep
      rw [totalDegree_mul_of_isDomain hd hn', repair_factor_degree F hF hs] at hdeg
      refine ⟨hn', ?_⟩
      rw [Nat.succ_mul]
      omega
  exact (aux N le_rfl).2

end Problem

-- from e08/library/l02
namespace Problem

open scoped Polynomial

noncomputable abbrev exchangeGraphRelation {R : Type*} [CommRing R] (p q : R[X]) :
    (R[X])[X] :=
  Polynomial.C (Polynomial.X : R[X]) -
    Polynomial.aeval (Polynomial.X + Polynomial.C q : (R[X])[X]) p

theorem exchange_graph_parameter {R : Type*} [CommRing R] (p q : R[X]) :
    ∃ e : (((R[X])[X]) ⧸ Ideal.span {exchangeGraphRelation p q}) ≃ₐ[R] R[X],
      e (Ideal.Quotient.mk _ Polynomial.X) = Polynomial.X - Polynomial.aeval p q := by
  let S := (R[X])[X]
  let t : S := Polynomial.X + Polynomial.C q
  let g : R[X] := Polynomial.X - Polynomial.aeval p q
  let m : S →ₐ[R] R[X] :=
    Polynomial.eval₂AlgHom (Polynomial.aeval p) g (fun _ => Commute.all _ _)
  have mC (v : R[X]) : m (Polynomial.C v) = Polynomial.aeval p v := by
    first
    | change Polynomial.eval₂ (Polynomial.aeval p : R[X] →ₐ[R] R[X]).toRingHom
        g (Polynomial.C v) = _
      rw [Polynomial.eval₂_C] <;> rfl
    | simpa [S, m, Polynomial.eval₂AlgHom_apply]
  have mX : m Polynomial.X = g := by
    first
    | change Polynomial.eval₂ (Polynomial.aeval p : R[X] →ₐ[R] R[X]).toRingHom
        g Polynomial.X = g
      rw [Polynomial.eval₂_X]
    | simpa [S, m, Polynomial.eval₂AlgHom_apply]
  have mt : m t = Polynomial.X := by
    change m (Polynomial.X + Polynomial.C q) = _
    rw [map_add, mX, mC]
    exact sub_add_cancel _ _
  have mid : m.comp (Polynomial.aeval t) = AlgHom.id R (R[X]) := by
    apply Polynomial.algHom_ext
    change m (Polynomial.aeval t Polynomial.X) = Polynomial.X
    rw [Polynomial.aeval_X, mt]
  have mh : m (exchangeGraphRelation p q) = 0 := by
    change m (Polynomial.C Polynomial.X - Polynomial.aeval t p) = 0
    rw [map_sub, mC, Polynomial.aeval_X,
      show m (Polynomial.aeval t p) = p from DFunLike.congr_fun mid p, sub_self]
  let I : Ideal S := Ideal.span {exchangeGraphRelation p q}
  let π := Ideal.Quotient.mkₐ R I
  have kills (v : S) (hv : v ∈ I) : m v = 0 := by
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hv
    rw [hd, map_mul, mh, zero_mul]
  let l := Ideal.Quotient.liftₐ I m kills
  have hl (v : S) : l (π v) = m v :=
    DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp I m kills) v
  let b : R[X] →ₐ[R] S ⧸ I := Polynomial.aeval (π t)
  have bX : b Polynomial.X = π t := Polynomial.aeval_X _
  have bn : b = π.comp (Polynomial.aeval t) := by
    apply Polynomial.algHom_ext
    change b Polynomial.X = π (Polynomial.aeval t Polynomial.X)
    rw [bX, Polynomial.aeval_X]
  have rel : π (Polynomial.C (Polynomial.X : R[X])) = π (Polynomial.aeval t p) :=
    Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_singleton (exchangeGraphRelation p q)))
  have bc : b.comp (Polynomial.aeval p) =
      π.comp (Polynomial.CAlgHom : R[X] →ₐ[R] S) := by
    apply Polynomial.algHom_ext
    change b (Polynomial.aeval p Polynomial.X) = π (Polynomial.C Polynomial.X)
    rw [Polynomial.aeval_X]
    exact (DFunLike.congr_fun bn p).trans rel.symm
  have bC (v : R[X]) : b (Polynomial.aeval p v) = π (Polynomial.C v) :=
    DFunLike.congr_fun bc v
  have bg : b g = π Polynomial.X := by
    change b (Polynomial.X - Polynomial.aeval p q) = _
    rw [map_sub, bX, bC]
    change π (Polynomial.X + Polynomial.C q) - π (Polynomial.C q) = _
    rw [map_add, add_sub_cancel_right]
  have bm (v : S) : b (m v) = π v := by
    induction v using Polynomial.induction_on' with
    | add f h hf hh => simp only [map_add, hf, hh]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow, mC, mX, bg, bC]
  have lb : l.comp b = AlgHom.id R _ := by
    apply Polynomial.algHom_ext
    change l (b Polynomial.X) = Polynomial.X
    rw [bX, hl, mt]
  have bl : b.comp l = AlgHom.id R _ := by
    apply AlgHom.ext
    intro v
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective R I v
    change b (l (π f)) = π f
    rw [hl, bm]
  exact ⟨AlgEquiv.ofAlgHom l b lb bl, (hl Polynomial.X).trans mX⟩

end Problem

-- from e08/library/l03
namespace Problem

open MvPolynomial
open scoped Polynomial

theorem coordinate_has_polynomial_motion {n : ℕ} [Nontrivial (Fin n)]
    {F : MvPolynomial (Fin n) ℂ} (h : IsCoordinate n F) :
    ∃ D : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Polynomial (MvPolynomial (Fin n) ℂ),
      (∀ p, Polynomial.aeval (0 : MvPolynomial (Fin n) ℂ) (D p) = p) ∧
      D F = Polynomial.C F ∧ D ≠ Polynomial.CAlgHom := by
  classical
  obtain ⟨φ, i, rfl⟩ := h
  obtain ⟨k, hk⟩ := exists_ne i
  let R := MvPolynomial (Fin n) ℂ
  let U : R →ₐ[ℂ] R[X] := aeval (fun j =>
    Polynomial.C (φ (MvPolynomial.X j)) + if j = k then Polynomial.X else 0)
  have hU (j : Fin n) : U (MvPolynomial.X j) =
      Polynomial.C (φ (MvPolynomial.X j)) + if j = k then Polynomial.X else 0 :=
    MvPolynomial.aeval_X _ _
  let V := (Polynomial.aeval (0 : R) : R[X] →ₐ[R] R).restrictScalars ℂ
  have hVC (r : R) : V (Polynomial.C r) = r := (Polynomial.aeval (0 : R)).commutes r
  have hVX : V Polynomial.X = 0 := Polynomial.aeval_X _
  have hVU : V.comp U = φ.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro j
    change V (U (MvPolynomial.X j)) = φ (MvPolynomial.X j)
    rw [hU, map_add, hVC]
    split <;> simp [hVX]
  refine ⟨U.comp φ.symm.toAlgHom, ?_, ?_, ?_⟩
  · intro p
    exact (DFunLike.congr_fun hVU (φ.symm p)).trans (φ.apply_symm_apply p)
  · change U (φ.symm (φ (MvPolynomial.X i))) = _
    rw [AlgEquiv.symm_apply_apply, hU, if_neg (Ne.symm hk), add_zero]
  · intro he
    have hh := DFunLike.congr_fun he (φ (MvPolynomial.X k))
    change U (φ.symm (φ (MvPolynomial.X k))) = Polynomial.C (φ (MvPolynomial.X k)) at hh
    rw [AlgEquiv.symm_apply_apply, hU, if_pos rfl] at hh
    exact (Polynomial.X_ne_zero (R := R)) (by simpa using hh)

theorem exposed_control_noncoordinate :
    ¬ IsCoordinate 3
      (X 0 + X 1 + (X 0)^2 * X 1 * X 2 : MvPolynomial (Fin 3) ℂ) := by
  classical
  let R := MvPolynomial (Fin 3) ℂ
  let x : R := X 0
  let y : R := X 1
  let z : R := X 2
  let F := x + y + x^2 * y * z
  intro hc
  obtain ⟨D, h0, hF, hmove⟩ := coordinate_has_polynomial_motion (F := F) hc
  have hn (r : R) (hr : r ≠ 0) : D r ≠ 0 := by
    intro he
    exact hr (by rw [← h0 r, he, map_zero])
  have hx : D x ≠ 0 := hn x (MvPolynomial.X_ne_zero 0)
  have hy : D y ≠ 0 := hn y (MvPolynomial.X_ne_zero 1)
  have hz : D z ≠ 0 := hn z (MvPolynomial.X_ne_zero 2)
  have he : D x ^ 2 * D y * D z = Polynomial.C F - (D x + D y) := by
    change D (x + y + x^2 * y * z) = Polynomial.C F at hF
    rw [map_add, map_add, map_mul, map_mul, map_pow] at hF
    linear_combination hF
  have hd := Polynomial.natDegree_sub_le (Polynomial.C F) (D x + D y)
  rw [← he, Polynomial.natDegree_mul (mul_ne_zero (pow_ne_zero 2 hx) hy) hz,
    Polynomial.natDegree_mul (pow_ne_zero 2 hx) hy, Polynomial.natDegree_pow,
    Polynomial.natDegree_C, Nat.zero_max] at hd
  have hab := Polynomial.natDegree_add_le (D x) (D y)
  have fixed (r : R) (hr : (D r).natDegree = 0) : D r = Polynomial.C r := by
    obtain ⟨a, ha⟩ : ∃ a : R, D r = Polynomial.C a :=
      ⟨_, Polynomial.eq_C_of_natDegree_eq_zero hr⟩
    have h := h0 r
    rw [ha] at h
    have har : a = r := (show Polynomial.aeval (0 : R) (Polynomial.C a) = a from
      (Polynomial.aeval (0 : R)).commutes a).symm.trans h
    exact ha.trans (congrArg Polynomial.C har)
  have ex := fixed x (by omega)
  have ez := fixed z (by omega)
  have hprod :
      (D y - Polynomial.C y) * Polynomial.C (1 + x^2*z) = 0 := by
    rw [ex, ez] at he
    dsimp only [F] at he
    simp only [map_add, map_mul, map_pow, map_one] at he ⊢
    linear_combination he
  have hnfac : (1 + x^2*z : R) ≠ 0 := by
    intro h
    have hh := congrArg (MvPolynomial.eval (fun _ : Fin 3 => (0 : ℂ))) h
    simpa [x, z] using hh
  have ey := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right
    (Polynomial.C_ne_zero.mpr hnfac))
  apply hmove
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · exact ex
  · exact ey
  · exact ez

theorem motion_trivial_of_full_support_divisor {n : ℕ}
    (D : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Polynomial (MvPolynomial (Fin n) ℂ))
    (h0 : ∀ p, Polynomial.aeval (0 : MvPolynomial (Fin n) ℂ) (D p) = p)
    {M : MvPolynomial (Fin n) ℂ} (hM : M ≠ 0)
    (hdiv : ∀ i, X i ∣ M) (hfix : D M = Polynomial.C M) :
    D = Polynomial.CAlgHom := by
  apply MvPolynomial.algHom_ext
  intro i
  have hd : D (X i) ∣ Polynomial.C M := hfix ▸ map_dvd D (hdiv i)
  have hc : (Polynomial.C M : Polynomial (MvPolynomial (Fin n) ℂ)) ≠ 0 :=
    Polynomial.C_ne_zero.mpr hM
  have hz : (D (X i)).natDegree = 0 := by
    simpa using Polynomial.natDegree_le_of_dvd hd hc
  obtain ⟨a, ha⟩ : ∃ a, D (X i) = Polynomial.C a :=
    ⟨_, Polynomial.eq_C_of_natDegree_eq_zero hz⟩
  have he := h0 (X i)
  rw [ha] at he
  have hca : Polynomial.aeval (0 : MvPolynomial (Fin n) ℂ) (Polynomial.C a) = a :=
    (Polynomial.aeval (0 : MvPolynomial (Fin n) ℂ)).commutes a
  exact ha.trans (congrArg Polynomial.C (hca.symm.trans he))

theorem exposed_control_not_polynomial_quotient :
    ¬ QuotientIsPolynomialRing 3
      (X 0 + X 1 + (X 0)^2 * X 1 * X 2 : MvPolynomial (Fin 3) ℂ) := by
  classical
  let R := MvPolynomial (Fin 3) ℂ
  let x : R := X 0
  let y : R := X 1
  let z : R := X 2
  let F := x + y + x^2 * y * z
  let p := 1 + x^2 * z
  let s := 1 + x * y * z
  change ¬ QuotientIsPolynomialRing 3 F
  rintro ⟨e⟩
  let q := Ideal.Quotient.mkₐ ℂ (Ideal.span {F})
  let ψ := e.toAlgHom.comp q
  have hqF : q F = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton F))
  have hF : ψ F = 0 := by
    change e (q F) = 0
    rw [hqF, map_zero]
  have hid : p * s = 1 + x*z*F := by dsimp [p,s,F]; ring
  have hps : ψ p * ψ s = 1 := by rw [← map_mul, hid, map_add, map_mul, hF]; simp
  have hu : IsUnit (ψ p) := isUnit_of_mul_isUnit_left (hps.symm ▸ isUnit_one)
  have hc := totalDegree_eq_zero_iff_eq_C.mp
    (isUnit_iff_totalDegree_of_isReduced.mp hu).2
  let a := (ψ p).coeff 0
  have he : q p = q (C a) := e.injective (hc.trans (ψ.commutes a).symm)
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he)
  have point (u v w : ℂ) (h : u + v + u^2*v*w = 0) : 1 + u^2*w = a := by
    let ev := MvPolynomial.eval (![u,v,w] : Fin 3 → ℂ)
    have hx : ev x = u := MvPolynomial.eval_X 0
    have hy : ev y = v := MvPolynomial.eval_X 1
    have hz : ev z = w := MvPolynomial.eval_X 2
    have h₁ : ev F = 0 := by simpa only [F,map_add,map_mul,map_pow,hx,hy,hz] using h
    have h₂ := congrArg ev hg
    change ev (p - C a) = ev (F*g) at h₂
    rw [map_sub,map_mul,h₁,zero_mul,sub_eq_zero] at h₂
    simpa only [p,map_add,map_one,map_mul,map_pow,hx,hz,ev,MvPolynomial.eval_C] using h₂
  have h₀ := point 0 0 0 (by norm_num)
  have h₁ := point 1 1 (-2) (by norm_num)
  norm_num at h₀ h₁
  exact (by norm_num : (1 : ℂ) ≠ -1) (h₀.trans h₁.symm)

end Problem

-- from e08/library/l04
namespace Problem

open MvPolynomial

private inductive FaceTail {ι K : Type*} [CommSemiring K]
    (w : (ι →₀ ℕ) →+ ℤ) (u : ι →₀ ℕ) : MvPolynomial ι K → Prop
  | zero : FaceTail w u 0
  | term (d : ι →₀ ℕ) (a : K) (hd : w d < w u) : FaceTail w u (monomial d a)
  | add {f g} : FaceTail w u f → FaceTail w u g → FaceTail w u (f + g)

private theorem faceTail_coeff {ι K : Type*} [CommSemiring K]
    {w : (ι →₀ ℕ) →+ ℤ} {u : ι →₀ ℕ} {f : MvPolynomial ι K}
    (h : FaceTail w u f) : f.coeff u = 0 := by
  classical
  induction h with
  | zero => simp
  | term d a hd =>
    have hn : d ≠ u := fun he => (ne_of_lt hd) (congrArg w he)
    simp [MvPolynomial.coeff_monomial, hn, Ne.symm hn]
  | add ha hb ia ib => simp [ia, ib]

private theorem faceTail_mul_mono {ι K : Type*} [CommSemiring K]
    {w : (ι →₀ ℕ) →+ ℤ} {u v d : ι →₀ ℕ} {f : MvPolynomial ι K}
    (hf : FaceTail w u f) (a : K) (hd : w d ≤ w v) :
    FaceTail w (u + v) (f * monomial d a) := by
  induction hf with
  | zero => rw [zero_mul]; exact .zero
  | term e b he =>
    rw [MvPolynomial.monomial_mul]
    exact .term _ _ (by simpa only [map_add] using add_lt_add_of_lt_of_le he hd)
  | add ha hb ia ib =>
    rw [add_mul]
    exact .add ia ib

private theorem faceTail_mul_tail {ι K : Type*} [CommSemiring K]
    {w : (ι →₀ ℕ) →+ ℤ} {u v : ι →₀ ℕ} {f g : MvPolynomial ι K}
    (hf : FaceTail w u f) (hg : FaceTail w v g) : FaceTail w (u + v) (f * g) := by
  induction hg with
  | zero => rw [mul_zero]; exact .zero
  | term e b he => exact faceTail_mul_mono hf b he.le
  | add ha hb ia ib => rw [mul_add]; exact .add ia ib

theorem exposed_power_coeff {ι K : Type*} [CommSemiring K]
    (F : MvPolynomial ι K) (w : (ι →₀ ℕ) →+ ℤ) (m : ι →₀ ℕ)
    (hm : m ∈ F.support) (hexp : ∀ d ∈ F.support, d ≠ m → w d < w m) (k : ℕ) :
    (F^k).coeff (k • m) = (F.coeff m)^k := by
  classical
  let T := ∑ d ∈ F.support.erase m, monomial d (F.coeff d)
  have build (s : Finset (ι →₀ ℕ)) (hs : ∀ d ∈ s, w d < w m) :
      FaceTail w m (∑ d ∈ s, monomial d (F.coeff d)) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact .zero
    | @insert d s hd ih =>
      rw [Finset.sum_insert hd]
      exact .add (.term _ _ (hs d (Finset.mem_insert_self _ _)))
        (ih fun e he => hs e (Finset.mem_insert_of_mem he))
  have hT : FaceTail w m T := build _ fun d hd =>
    hexp d (Finset.mem_erase.mp hd).2 (Finset.mem_erase.mp hd).1
  let M := monomial m (F.coeff m)
  have hsplit : F = M + T := F.as_sum.trans
    (Finset.add_sum_erase F.support (fun d => monomial d (F.coeff d)) hm).symm
  have data (s : ℕ) : ∃ L : MvPolynomial ι K, FaceTail w (s • m) L ∧
      F^s = monomial (s • m) ((F.coeff m)^s) + L := by
    induction s with
    | zero => exact ⟨0, .zero, by simp⟩
    | succ s ih =>
      obtain ⟨L, hL, hE⟩ := ih
      let N := monomial (s • m) ((F.coeff m)^s)
      have h₁ : FaceTail w (s • m + m) (L*M) :=
        faceTail_mul_mono hL _ le_rfl
      have h₂ : FaceTail w (s • m + m) (T*N) := by
        simpa only [add_comm m (s • m)] using
          (faceTail_mul_mono (d := s • m) (v := s • m) hT ((F.coeff m)^s) le_rfl)
      refine ⟨L*M + T*N + L*T, ?_, ?_⟩
      · rw [succ_nsmul]
        exact .add (.add h₁ h₂) (faceTail_mul_tail hL hT)
      · have hprod : N*M = monomial ((s+1) • m) ((F.coeff m)^(s+1)) := by
          simp only [N, M, MvPolynomial.monomial_mul, succ_nsmul, pow_succ]
        rw [pow_succ F, ← hprod]
        calc
          F^s * F = (N+L)*(M+T) := congrArg₂ (· * ·) hE hsplit
          _ = _ := by ring
  obtain ⟨L, hL, hE⟩ := data k
  rw [hE, MvPolynomial.coeff_add, faceTail_coeff hL, add_zero]
  simp [MvPolynomial.coeff_monomial]

theorem exposed_coeff_not_divergence {ι K : Type*} [Fintype ι] [Field K]
    (k : ℕ) [CharP K (k + 1)] (F : MvPolynomial ι K) (m u : ι →₀ ℕ)
    (hu : ∀ i, u i + 1 = m i) (hc : (F^k).coeff (k • m) ≠ 0) :
    ¬ ∃ G : ι → MvPolynomial ι K,
      monomial u 1 * F^k = ∑ i, pderiv i (G i) := by
  classical
  let v := u + k • m
  have hv (i : ι) : v i + 1 = (k + 1) * m i := by
    simp only [v, Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul]
    calc
      u i + k * m i + 1 = k * m i + (u i + 1) := by omega
      _ = (k + 1) * m i := by rw [hu i, Nat.add_mul, Nat.one_mul]
  have hz (i : ι) : (v i : K) + 1 = 0 := calc
    (v i : K) + 1 = ((v i + 1 : ℕ) : K) := by simp
    _ = (((k + 1) * m i : ℕ) : K) := by rw [hv i]
    _ = 0 := by rw [Nat.cast_mul, CharP.cast_eq_zero K (k + 1), zero_mul]
  rintro ⟨G, hG⟩
  have he := congrArg (fun f : MvPolynomial ι K => f.coeff v) hG
  change (monomial u 1 * F^k).coeff (u + k • m) =
    (∑ i, pderiv i (G i)).coeff v at he
  rw [MvPolynomial.coeff_monomial_mul, one_mul, MvPolynomial.coeff_sum] at he
  apply hc
  exact he.trans (Finset.sum_eq_zero fun i _ => by
    rw [MvPolynomial.coeff_pderiv, hz i, mul_zero])

theorem exposed_coeff_no_rational_primitive {ι K : Type*} [Fintype ι] [Field K]
    (r l : ℕ) [CharP K (r + l + 1)] (F : MvPolynomial ι K) (m u : ι →₀ ℕ)
    (hu : ∀ i, u i + 1 = m i)
    (hc : (F^(r+l)).coeff ((r+l) • m) ≠ 0) :
    ¬ ∃ G : ι → MvPolynomial ι K, monomial u 1 * F^r =
      ∑ i, (F * pderiv i (G i) - (r : MvPolynomial ι K) * G i * pderiv i F) := by
  classical
  let R := MvPolynomial ι K
  have hneg : ((l + 1 : ℕ) : R) = -(r : R) := by
    have h : (r : R) + ((l + 1 : ℕ) : R) = 0 := by
      rw [← Nat.cast_add, ← Nat.add_assoc]
      exact CharP.cast_eq_zero R (r + l + 1)
    linear_combination h
  have hp (i : ι) (d : ℕ) : pderiv i (F^(d+1)) =
      ((d+1 : ℕ) : R) * F^d * pderiv i F := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ F (d+1), Derivation.leibniz, ih]
      simp only [smul_eq_mul, Nat.cast_succ, pow_succ]
      ring
  rintro ⟨G, hG⟩
  apply exposed_coeff_not_divergence (r+l) F m u hu hc
  refine ⟨fun i => G i * F^(l+1), ?_⟩
  calc
    monomial u 1 * F^(r+l) = (monomial u 1 * F^r) * F^l := by rw [pow_add, mul_assoc]
    _ = _ := by
      rw [hG, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Derivation.leibniz, hp i l, hneg]
      simp only [smul_eq_mul, pow_succ]
      ring

end Problem

-- from e11/library/l00
namespace Problem

open scoped Polynomial

noncomputable def padeClear {K : Type*} [Field K] (m : ℕ)
    (h : ℕ → K[X]) (P Q : K[X]) : K[X] :=
  ∑ i ∈ Finset.range (m + 1), h i * P ^ i * Q ^ (m - i)

theorem padeClear_natDegree {K : Type*} [Field K] (A B m : ℕ)
    (h : ℕ → K[X]) (P Q : K[X])
    (hh : ∀ i ≤ m, (h i).natDegree ≤ A)
    (hp : P.natDegree ≤ B) (hq : Q.natDegree ≤ B) :
    (padeClear m h P Q).natDegree ≤ A + B * m := by
  classical
  have term (i : ℕ) (hi : i ≤ m) :
      (h i * P ^ i * Q ^ (m - i)).natDegree ≤ A + B * m := by
    have hs : i + (m - i) = m := by omega
    calc
      _ ≤ (h i * P ^ i).natDegree + (Q ^ (m - i)).natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ (h i).natDegree + (P ^ i).natDegree + (Q ^ (m - i)).natDegree :=
        Nat.add_le_add_right Polynomial.natDegree_mul_le _
      _ = (h i).natDegree + i * P.natDegree + (m - i) * Q.natDegree := by
        simp only [Polynomial.natDegree_pow]
      _ ≤ A + i * B + (m - i) * B :=
        Nat.add_le_add (Nat.add_le_add (hh i hi) (Nat.mul_le_mul_left i hp))
          (Nat.mul_le_mul_left (m - i) hq)
      _ = A + B * m := by
        rw [Nat.add_assoc, ← Nat.add_mul, hs, Nat.mul_comm m B]
  have sums (s : Finset ℕ) (hs : ∀ i ∈ s, i ≤ m) :
      (∑ i ∈ s, h i * P ^ i * Q ^ (m - i)).natDegree ≤ A + B * m := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (Polynomial.natDegree_add_le _ _).trans
        (max_le (term i (hs i (Finset.mem_insert_self _ _)))
          (ih fun j hj => hs j (Finset.mem_insert_of_mem hj)))
  exact sums _ (fun i hi => by
    have := Finset.mem_range.mp hi
    omega)

theorem padeClear_exact_of_bezout_contact {K : Type*} [Field K] (B d : ℕ)
    (h : ℕ → K[X]) (P Q : K[X])
    (hh : ∀ i ≤ B * d, (h i).natDegree ≤ B)
    (hp : P.natDegree ≤ B) (hq : Q.natDegree ≤ B)
    (hc : (Polynomial.X : K[X]) ^ (B * (B * d + 1) + 1) ∣
      padeClear (B * d) h P Q) :
    padeClear (B * d) h P Q = 0 := by
  by_contra hn
  have hhi := Polynomial.natDegree_le_of_dvd hc hn
  have hlo := padeClear_natDegree B B (B * d) h P Q hh hp hq
  have hx : ((Polynomial.X : K[X]) ^ (B * (B * d + 1) + 1)).natDegree =
      B * (B * d + 1) + 1 := by simp
  rw [hx] at hhi
  have he : B * (B * d + 1) = B + B * (B * d) := by ring
  omega

theorem padeClear_dvd_of_jet {K : Type*} [Field K] (m : ℕ)
    (h : ℕ → K[X]) (P Q J D : K[X])
    (hmatch : D ∣ P - Q * J)
    (hrel : D ∣ ∑ i ∈ Finset.range (m + 1), h i * J ^ i) :
    D ∣ padeClear m h P Q := by
  classical
  let π := Ideal.Quotient.mk (Ideal.span {D})
  have ker (p : K[X]) : π p = 0 ↔ D ∣ p :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have hP := (ker _).mpr hmatch
  rw [map_sub, map_mul, sub_eq_zero] at hP
  apply (ker _).mp
  calc
    π (padeClear m h P Q) =
        ∑ i ∈ Finset.range (m + 1), π (h i) * π J ^ i * π Q ^ m := by
      unfold padeClear
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hs : i + (m - i) = m := by omega
      simp only [map_mul, map_pow, hP, mul_pow]
      calc
        π (h i) * (π Q ^ i * π J ^ i) * π Q ^ (m - i) =
            π (h i) * π J ^ i * (π Q ^ i * π Q ^ (m - i)) := by ring
        _ = _ := by rw [← pow_add, hs]
    _ = π (∑ i ∈ Finset.range (m + 1), h i * J ^ i) * π Q ^ m := by
      rw [map_sum, Finset.sum_mul]
      simp only [map_mul, map_pow]
    _ = 0 := by rw [(ker _).mpr hrel, zero_mul]

theorem pade_exact_of_bounded_jet {K : Type*} [Field K] (B d : ℕ)
    (h : ℕ → K[X]) (P Q J : K[X])
    (hh : ∀ i ≤ B * d, (h i).natDegree ≤ B)
    (hp : P.natDegree ≤ B) (hq : Q.natDegree ≤ B)
    (hmatch : (Polynomial.X : K[X]) ^ (B * (B * d + 1) + 1) ∣ P - Q * J)
    (hrel : (Polynomial.X : K[X]) ^ (B * (B * d + 1) + 1) ∣
      ∑ i ∈ Finset.range (B * d + 1), h i * J ^ i) :
    padeClear (B * d) h P Q = 0 :=
  padeClear_exact_of_bezout_contact B d h P Q hh hp hq
    (padeClear_dvd_of_jet (B * d) h P Q J _ hmatch hrel)

end Problem

-- from e11/library/l01
namespace Problem

open scoped Polynomial

open Polynomial in
theorem pade_no_rational_inverse_of_degree {K : Type*} [Field K]
    (v : K[X]) (hv : 2 ≤ v.natDegree) :
    ¬ ∃ P Q : K[X], Q.comp v ≠ 0 ∧ P.comp v = X * Q.comp v := by
  rintro ⟨P, Q, hq, he⟩
  have hd := congrArg Polynomial.natDegree he
  rw [Polynomial.natDegree_comp, Polynomial.natDegree_mul Polynomial.X_ne_zero hq,
    Polynomial.natDegree_X, Polynomial.natDegree_comp] at hd
  by_cases hh : P.natDegree ≤ Q.natDegree
  · have := Nat.mul_le_mul_right v.natDegree hh
    omega
  · have hh' := Nat.mul_le_mul_right v.natDegree
      (show Q.natDegree + 1 ≤ P.natDegree by omega)
    rw [Nat.add_mul, Nat.one_mul] at hh'
    omega

open Polynomial in
theorem pade_quadratic_inverse_iff {K : Type*} [Field K] (l c : K) (hl : l ≠ 0) :
    (∃ P Q : K[X], Q.comp (C c * X ^ 2 + C l * X) ≠ 0 ∧
      P.comp (C c * X ^ 2 + C l * X) = X * Q.comp (C c * X ^ 2 + C l * X)) ↔ c = 0 := by
  constructor
  · intro h
    by_contra hc
    apply (pade_no_rational_inverse_of_degree _ ?_) h
    have h₂ : (C c * X ^ 2).natDegree = 2 := by
      rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr hc)
        (pow_ne_zero 2 Polynomial.X_ne_zero)]
      simp
    have h₁ : (C l * X).natDegree = 1 := by
      rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr hl) Polynomial.X_ne_zero]
      simp
    have hd := Polynomial.natDegree_sub_le (C c * X ^ 2 + C l * X) (C l * X)
    rw [add_sub_cancel_right, h₂, h₁] at hd
    omega
  · rintro rfl
    refine ⟨X, C l, ?_, ?_⟩
    · rw [Polynomial.C_comp]
      exact Polynomial.C_ne_zero.mpr hl
    · simpa only [map_zero, zero_mul, zero_add, Polynomial.X_comp, Polynomial.C_comp]
        using (mul_comm (C l : K[X]) X)

end Problem

-- from e11/library/l02
namespace Problem

open scoped Polynomial

theorem pade_jet_length {K R J : Type*} [Field K] [CommRing R] [Algebra K R]
    [CommRing J] [Algebra K J] (g : R)
    [FiniteDimensional K (R ⧸ Ideal.span {g})]
    (j : R →ₐ[K] J) (hs : Function.Surjective j) (hz : j g = 0) :
    Module.finrank K J ≤ Module.finrank K (R ⧸ Ideal.span {g}) := by
  let I := Ideal.span {g}
  have kills (r : R) (hr : r ∈ I) : j r = 0 := by
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hr
    rw [hv, map_mul, hz, zero_mul]
  let l := Ideal.Quotient.liftₐ I j kills
  have hl : Function.Surjective l := by
    intro y
    obtain ⟨r, rfl⟩ := hs y
    exact ⟨Ideal.Quotient.mk I r, DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp I j kills) r⟩
  exact l.toLinearMap.finrank_le_finrank_of_surjective hl

open Polynomial in
theorem pade_trunc_finrank (K : Type*) [Field K] (n : ℕ) :
    Module.finrank K (K[X] ⧸ Ideal.span {(X : K[X]) ^ n}) = n := by
  change Module.finrank K (AdjoinRoot ((X : K[X]) ^ n)) = n
  have hn : (X : K[X]) ^ n ≠ 0 := pow_ne_zero _ X_ne_zero
  simpa using (AdjoinRoot.powerBasis hn).finrank

open Polynomial in
theorem pade_exact_of_slice_length {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    (N : ℕ) (t g : R)
    (j : R →ₐ[K] (K[X] ⧸ Ideal.span {(X : K[X]) ^ (N+1)}))
    (ht : j t = Ideal.Quotient.mk _ X) (hz : j g = 0)
    (hbez : g ≠ 0 → FiniteDimensional K (R ⧸ Ideal.span {g}) ∧
      Module.finrank K (R ⧸ Ideal.span {g}) ≤ N) : g = 0 := by
  by_contra hn
  obtain ⟨hfd, hbound⟩ := hbez hn
  letI : FiniteDimensional K (R ⧸ Ideal.span {g}) := hfd
  let I := Ideal.span {(X : K[X]) ^ (N+1)}
  let π := Ideal.Quotient.mkₐ K I
  have he : j.comp (Polynomial.aeval t) = π := by
    apply Polynomial.algHom_ext
    change j (Polynomial.aeval t X) = π X
    rwa [Polynomial.aeval_X]
  have hs : Function.Surjective j := by
    intro y
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective K I y
    exact ⟨Polynomial.aeval t p, DFunLike.congr_fun he p⟩
  have h := pade_jet_length g j hs hz
  rw [pade_trunc_finrank] at h
  omega

end Problem

-- from e11/library/l03
namespace Problem

open scoped Polynomial

open Polynomial in
theorem pade_identify_rational_root {K L : Type*} [Field K] [Field L] [Algebra K L]
    (H : K[X]) (hi : Irreducible H) (r : K) (x : L)
    (hr : H.IsRoot r) (hx : Polynomial.aeval x H = 0) :
    x = algebraMap K L r := by
  obtain ⟨s, hs⟩ := Polynomial.dvd_iff_isRoot.mpr hr
  have hu := (hi.isUnit_or_isUnit hs).resolve_left (Polynomial.not_isUnit_X_sub_C r)
  have hc : Polynomial.aeval x (C r) = algebraMap K L r := (Polynomial.aeval x).commutes r
  rw [hs, map_mul, map_sub, Polynomial.aeval_X, hc] at hx
  exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right (hu.map (Polynomial.aeval x)).ne_zero)

open Polynomial in
theorem pade_identify_from_cleared_relation
    {R K L : Type*} [CommRing R] [Field K] [Field L] [Algebra K L]
    (f : R →+* K) (m : ℕ) (h : ℕ → R) (P Q : R) (hq : f Q ≠ 0)
    (H : K[X]) (hH : H = ∑ i ∈ Finset.range (m + 1), C (f (h i)) * X ^ i)
    (hi : Irreducible H) (x : L) (hx : Polynomial.aeval x H = 0)
    (hclear : (∑ i ∈ Finset.range (m + 1), h i * P ^ i * Q ^ (m - i)) = 0) :
    x * algebraMap K L (f Q) = algebraMap K L (f P) := by
  let r := f P / f Q
  have hr : r * f Q = f P := div_mul_cancel₀ _ hq
  let e := Polynomial.evalRingHom r
  have eC (c : K) : e (C c) = c := Polynomial.eval_C
  have eX : e X = r := Polynomial.eval_X
  have he := congrArg f hclear
  rw [map_sum, map_zero] at he
  have hprod : e H * f Q ^ m = 0 := by
    rw [hH, map_sum, Finset.sum_mul]
    refine (Finset.sum_congr rfl ?_).trans he
    intro i hi'
    have hlt := Finset.mem_range.mp hi'
    have hs : i + (m - i) = m := by omega
    have hpow : f Q ^ i * f Q ^ (m - i) = f Q ^ m := by rw [← pow_add, hs]
    calc
      e (C (f (h i)) * X ^ i) * f Q ^ m = (f (h i) * r ^ i) * f Q ^ m := by
        rw [map_mul, map_pow, eC, eX]
      _ = f (h i) * (r * f Q) ^ i * f Q ^ (m - i) := by
        rw [← hpow, mul_pow]
        ring
      _ = f (h i * P ^ i * Q ^ (m - i)) := by rw [hr]; simp only [map_mul, map_pow]
  have hroot : H.IsRoot r := (mul_eq_zero.mp hprod).resolve_right (pow_ne_zero _ hq)
  rw [pade_identify_rational_root H hi r x hroot hx, ← map_mul, hr]

theorem pade_endpoint_divisibility {R : Type*} [CommRing R]
    (m : ℕ) (h : ℕ → R) (P Q : R) (hpq : IsCoprime P Q)
    (he : (∑ i ∈ Finset.range (m + 1), h i * P ^ i * Q ^ (m - i)) = 0) :
    P ∣ h 0 ∧ Q ∣ h m := by
  classical
  let π (d : R) := Ideal.Quotient.mk (Ideal.span {d})
  have kill (d : R) : π d d = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton d))
  have strip (d a u z : R) (hu : π d u * π d a = 1)
      (hz : π d z * π d a ^ m = 0) : d ∣ z := by
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π d z = 0
    calc
      π d z = π d z * (π d u * π d a) ^ m := by rw [hu, one_pow, mul_one]
      _ = (π d z * π d a ^ m) * π d u ^ m := by rw [mul_pow]; ring
      _ = 0 := by rw [hz, zero_mul]
  have endpoint (d : R) (i : ℕ) (hi : i ≤ m)
      (hz : ∀ j ∈ Finset.range (m + 1), j ≠ i →
        π d (h j) * π d P ^ j * π d Q ^ (m - j) = 0) :
      π d (h i) * π d P ^ i * π d Q ^ (m - i) = 0 := by
    have e := congrArg (π d) he
    simp only [map_sum, map_mul, map_pow, map_zero] at e
    have hi' : i ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single i hz (fun hn => (hn hi').elim)] at e
    exact e
  obtain ⟨u, v, huv⟩ := hpq
  constructor
  · have hu := congrArg (π P) huv
    simp only [map_add, map_mul, kill, mul_zero, zero_add, map_one] at hu
    apply strip P Q v (h 0) hu
    have hz := endpoint P 0 (Nat.zero_le m) (by
      intro j _ hj
      rw [kill, zero_pow hj, mul_zero, zero_mul])
    simpa only [pow_zero, mul_one, Nat.sub_zero] using hz
  · have hu := congrArg (π Q) huv
    simp only [map_add, map_mul, kill, mul_zero, add_zero, map_one] at hu
    apply strip Q P u (h m) hu
    have hz := endpoint Q m le_rfl (by
      intro j hj hjm
      have := Finset.mem_range.mp hj
      have hn : m - j ≠ 0 := by omega
      rw [kill, zero_pow hn, mul_zero])
    simpa only [Nat.sub_self, pow_zero, mul_one] using hz

theorem pade_rational_root_degree_budget {K : Type*} [Field K]
    (B m : ℕ) (h : ℕ → K[X]) (P Q : K[X]) (hpq : IsCoprime P Q)
    (h0 : h 0 ≠ 0) (hm : h m ≠ 0)
    (hh : ∀ i ≤ m, (h i).natDegree ≤ B)
    (he : (∑ i ∈ Finset.range (m + 1), h i * P ^ i * Q ^ (m - i)) = 0) :
    P.natDegree ≤ B ∧ Q.natDegree ≤ B := by
  obtain ⟨hp, hq⟩ := pade_endpoint_divisibility m h P Q hpq he
  exact ⟨(Polynomial.natDegree_le_of_dvd hp h0).trans (hh 0 (Nat.zero_le m)),
    (Polynomial.natDegree_le_of_dvd hq hm).trans (hh m le_rfl)⟩

theorem pade_denominator_nonzero_at_origin {K L : Type*} [Field K]
    [CommRing L] [Nontrivial L] (f : K →+* L) (P Q : K[X])
    (hpq : IsCoprime P Q) (w : L) (hres : f (P.eval 0) = w * f (Q.eval 0)) :
    Q.eval 0 ≠ 0 := by
  intro hn
  have hp : P.eval 0 = 0 := by
    apply f.injective
    simpa only [hn, map_zero, mul_zero] using hres
  obtain ⟨u, v, h⟩ := hpq
  have e := congrArg (Polynomial.eval (0 : K)) h
  exact zero_ne_one (by simpa only [Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_one, hp, hn, mul_zero, add_zero] using e)

end Problem

open scoped Polynomial
open MvPolynomial

abbrev MateR := MvPolynomial (Fin 2) ℂ[X]
abbrev MateS := MvPolynomial (Fin 2) ℂ

noncomputable abbrev mateSpec (a : ℂ) : MateR →+* MateS :=
  MvPolynomial.map (Polynomial.evalRingHom a)

noncomputable def matePair {A : Type*} [CommRing A] (F G : MvPolynomial (Fin 2) A) :
    MvPolynomial (Fin 2) A →ₐ[A] MvPolynomial (Fin 2) A := aeval ![F,G]

theorem matePair_zero {A : Type*} [CommRing A] (F G : MvPolynomial (Fin 2) A) :
    matePair F G (X 0) = F := aeval_X _ _

theorem matePair_one {A : Type*} [CommRing A] (F G : MvPolynomial (Fin 2) A) :
    matePair F G (X 1) = G := aeval_X _ _

noncomputable def mateJac {A : Type*} [CommRing A] (F G : MvPolynomial (Fin 2) A) :
    MvPolynomial (Fin 2) A :=
  pderiv 0 F * pderiv 1 G - pderiv 1 F * pderiv 0 G

def MateGeneric (F G : MateR) : Prop :=
  ∀ i : Fin 2, ∃ d : ℂ[X], d ≠ 0 ∧ C d * X i ∈ (matePair F G).range

theorem mate_C_ne_zero {A ι : Type*} [CommRing A] {d : A} (hd : d ≠ 0) :
    (C d : MvPolynomial ι A) ≠ 0 := by
  intro h
  have he := congrArg (MvPolynomial.eval (fun _ : ι => (0 : A))) h
  exact hd (by simpa only [MvPolynomial.eval_C, map_zero] using he)

theorem mate_chain {A : Type*} [CommRing A]
    (θ : MvPolynomial (Fin 2) A →ₐ[A] MvPolynomial (Fin 2) A)
    (i : Fin 2) (p : MvPolynomial (Fin 2) A) :
    pderiv i (θ p) =
      θ (pderiv 0 p) * pderiv i (θ (X 0)) + θ (pderiv 1 p) * pderiv i (θ (X 1)) := by
  have hc (a : A) : θ (C a) = C a := θ.commutes a
  induction p using MvPolynomial.induction_on with
  | C a => simp [hc]
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p j hp =>
    fin_cases j <;> simp [map_mul, Derivation.leibniz, smul_eq_mul, hp, pderiv_X] <;> ring

theorem mate_jac_comp {A : Type*} [CommRing A]
    (θ : MvPolynomial (Fin 2) A →ₐ[A] MvPolynomial (Fin 2) A)
    (p q : MvPolynomial (Fin 2) A) :
    mateJac (θ p) (θ q) = θ (mateJac p q) * mateJac (θ (X 0)) (θ (X 1)) := by
  unfold mateJac
  rw [mate_chain θ 0 p, mate_chain θ 1 q, mate_chain θ 1 p, mate_chain θ 0 q]
  simp only [map_sub, map_mul]
  ring

theorem mate_generic_jac (F G : MateR) (hg : MateGeneric F G) :
    ∃ d : ℂ[X], d ≠ 0 ∧ mateJac F G = C d := by
  let θ := matePair F G
  obtain ⟨b, hb, p, hp⟩ := hg 0
  obtain ⟨c, hc, q, hq⟩ := hg 1
  change θ p = C b * X 0 at hp
  change θ q = C c * X 1 at hq
  have he := mate_jac_comp θ p q
  rw [hp, hq, show θ (X 0) = F from matePair_zero _ _,
    show θ (X 1) = G from matePair_one _ _] at he
  have hleft : mateJac (C b * X 0 : MateR) (C c * X 1) = C (b * c) := by
    simp [mateJac, Derivation.leibniz, smul_eq_mul, pderiv_X]
  rw [hleft] at he
  have hn : (C (b * c) : MateR) ≠ 0 := mate_C_ne_zero (mul_ne_zero hb hc)
  let J := mateJac F G
  change C (b * c) = θ (mateJac p q) * J at he
  have hJ : J ≠ 0 := fun h => hn (by rw [he, h, mul_zero])
  have hK : θ (mateJac p q) ≠ 0 := fun h => hn (by rw [he, h, zero_mul])
  have hd := congrArg MvPolynomial.totalDegree he
  rw [totalDegree_C, totalDegree_mul_of_isDomain hK hJ] at hd
  have hjc : J = C (J.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (by omega)
  refine ⟨J.coeff 0, ?_, hjc⟩
  intro hz
  exact hJ (hjc.trans (by rw [hz, map_zero]))

theorem mate_line_data {f : MateS} (hf : QuotientIsPolynomialRing 2 f) :
    0 < f.totalDegree ∧
    ∃ ρ : MateS →ₐ[ℂ] ℂ[X], Function.Surjective ρ ∧ ∀ r, ρ r = 0 ↔ f ∣ r := by
  refine ⟨Problem.quotientPolynomial_totalDegree_pos (by decide : 1 ≤ 2) hf, ?_⟩
  obtain ⟨e⟩ := hf
  let L := MvPolynomial (Fin 1) ℂ
  let s : L →ₐ[ℂ] ℂ[X] := aeval fun _ => Polynomial.X
  let b : ℂ[X] →ₐ[ℂ] L := Polynomial.aeval (X 0)
  have sx (i : Fin 1) : s (X i) = Polynomial.X := aeval_X _ _
  have bx : b Polynomial.X = X 0 := Polynomial.aeval_X _
  have sb : s.comp b = AlgHom.id ℂ _ := by
    apply Polynomial.algHom_ext
    change s (b Polynomial.X) = Polynomial.X
    rw [bx, sx]
  have bs : b.comp s = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    change b (s (X i)) = X i
    rw [sx, bx, Subsingleton.elim i (0 : Fin 1)]
  let v := e.trans (AlgEquiv.ofAlgHom s b sb bs)
  let q := Ideal.Quotient.mkₐ ℂ (Ideal.span {f})
  refine ⟨v.toAlgHom.comp q, v.surjective.comp (Ideal.Quotient.mkₐ_surjective ℂ _), ?_⟩
  intro r
  change v (Ideal.Quotient.mk _ r) = 0 ↔ _
  rw [← map_zero v, v.injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

theorem mate_residue_derivative {R : Type*} [CommRing R] [Algebra ℂ R]
    (F : R) (ρ : R →ₐ[ℂ] ℂ[X]) (hker : ∀ r : R, ρ r = 0 ↔ F ∣ r)
    (D : Derivation ℂ R R) (hDF : ρ (D F) = 0)
    (u : R) (hu : ρ u = Polynomial.X) (v : R) :
    ρ (D v) = (ρ v).derivative * ρ (D u) := by
  let E : ℂ[X] →ₐ[ℂ] R := Polynomial.aeval u
  have eX : E Polynomial.X = u := Polynomial.aeval_X _
  have eC (a : ℂ) : E (Polynomial.C a) = algebraMap ℂ R a := E.commutes a
  have re : ρ.comp E = AlgHom.id ℂ ℂ[X] := by
    apply Polynomial.algHom_ext
    change ρ (E Polynomial.X) = Polynomial.X
    rw [eX, hu]
  have re' (p : ℂ[X]) : ρ (E p) = p := DFunLike.congr_fun re p
  have chain (p : ℂ[X]) : D (E p) = E p.derivative * D u := by
    have powers (n : ℕ) : D (E (Polynomial.X ^ n)) =
        E ((Polynomial.X : ℂ[X]) ^ n).derivative * D u := by
      induction n with
      | zero => simp
      | succ n ih =>
        simp only [pow_succ, Polynomial.derivative_mul, Polynomial.derivative_X,
          map_mul, map_add, map_one, eX, Derivation.leibniz, smul_eq_mul, ih] <;> ring
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq] <;> ring
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
        map_mul, eC, Derivation.leibniz, smul_eq_mul, powers]
      simp <;> ring
  obtain ⟨s, hs⟩ := (hker (v - E (ρ v))).mp (by rw [map_sub, re', sub_self])
  have hf : ρ F = 0 := (hker F).mpr dvd_rfl
  have he := congrArg (fun r : R => ρ (D r)) hs
  change ρ (D (v - E (ρ v))) = ρ (D (F * s)) at he
  simpa only [map_sub, chain, Derivation.leibniz, smul_eq_mul, map_mul, map_add,
    re', hf, hDF, mul_zero, zero_mul, add_zero, sub_eq_zero] using he

theorem mate_line_kernel (F G : MateS) (hfq : QuotientIsPolynomialRing 2 F)
    (hj : mateJac F G = 0) : ∃ p : ℂ[X], Polynomial.aeval F p = G := by
  obtain ⟨hdeg, ρ, hsur, hker⟩ := mate_line_data hfq
  obtain ⟨u, hu⟩ := hsur Polynomial.X
  let D : Derivation ℂ MateS MateS := pderiv 0 F • pderiv 1 - pderiv 1 F • pderiv 0
  have dapp (v : MateS) : D v = pderiv 0 F * pderiv 1 v - pderiv 1 F * pderiv 0 v := rfl
  have hDF : D F = 0 := by rw [dapp]; ring
  have der := mate_residue_derivative F ρ hker D (by rw [hDF, map_zero]) u hu
  have hdu : ρ (D u) ≠ 0 := by
    intro hz
    have h (v : MateS) : ρ (D v) = 0 := by rw [der v, hz, mul_zero]
    have h₀ : ρ (pderiv 0 F) = 0 := by simpa [dapp, pderiv_X] using h (X 1)
    have h₁ : ρ (pderiv 1 F) = 0 := by simpa [dapp, pderiv_X] using h (X 0)
    have c₀ := mate_residue_derivative F ρ hker (pderiv 0) h₀ u hu
    have c₁ := mate_residue_derivative F ρ hker (pderiv 1) h₁ u hu
    have hy : 1 = (ρ (X 0)).derivative * ρ (pderiv 0 u) := by simpa [pderiv_X] using c₀ (X 0)
    have ht : 0 = (ρ (X 1)).derivative * ρ (pderiv 0 u) := by simpa [pderiv_X] using c₀ (X 1)
    have hv : 1 = (ρ (X 1)).derivative * ρ (pderiv 1 u) := by simpa [pderiv_X] using c₁ (X 1)
    rcases mul_eq_zero.mp ht.symm with h | h
    · exact one_ne_zero (hv.trans (by rw [h, zero_mul]))
    · exact one_ne_zero (hy.trans (by rw [h, mul_zero]))
  have scalar (r : MateS) (hr : D r = 0) : ∃ c : ℂ, F ∣ r - C c := by
    have he := der r
    rw [hr, map_zero] at he
    have hd : (ρ r).derivative = 0 := (mul_eq_zero.mp he.symm).resolve_right hdu
    have hc : ρ r = Polynomial.C ((ρ r).coeff 0) := by
      apply Polynomial.ext
      intro n
      cases n with
      | zero => simp
      | succ n =>
        have hh := congrArg (fun p : ℂ[X] => p.coeff n) hd
        have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        simpa [Polynomial.coeff_derivative, hn, mul_eq_zero] using hh
    refine ⟨(ρ r).coeff 0, (hker _).mp ?_⟩
    rw [map_sub, show ρ (C ((ρ r).coeff 0)) = Polynomial.C ((ρ r).coeff 0) from
      ρ.commutes _, sub_eq_zero]
    exact hc
  have hf : F ≠ 0 := by intro hz; simp [hz] at hdeg
  suffices aux : ∀ d : ℕ, ∀ r : MateS, r.totalDegree = d → D r = 0 →
      ∃ p : ℂ[X], Polynomial.aeval F p = r from aux _ G rfl hj
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro r hd hr
    obtain ⟨c, s, hs⟩ := scalar r hr
    have ec : Polynomial.aeval F (Polynomial.C c) = C c := (Polynomial.aeval F).commutes c
    by_cases hz : s = 0
    · exact ⟨Polynomial.C c, ec.trans (sub_eq_zero.mp (hs.trans (by simp [hz]))).symm⟩
    have hlt := totalDegree_sub r (C c)
    rw [hs, totalDegree_mul_of_isDomain hf hz, totalDegree_C, Nat.max_zero, hd] at hlt
    have hds := congrArg D hs
    have dc : D (C c) = 0 := by rw [dapp]; simp
    simp only [map_sub, hr, dc, sub_self, Derivation.leibniz, smul_eq_mul, hDF,
      mul_zero, add_zero] at hds
    obtain ⟨p, hp⟩ := ih s.totalDegree (by omega) s rfl
      ((mul_eq_zero.mp hds.symm).resolve_left hf)
    refine ⟨Polynomial.C c + Polynomial.X * p, ?_⟩
    rw [map_add, map_mul, ec, Polynomial.aeval_X, hp, ← hs]
    abel

theorem mate_spec_zero (a : ℂ) (p : MateR) :
    mateSpec a p = 0 ↔ C (Polynomial.X - Polynomial.C a) ∣ p := by
  classical
  constructor
  · intro h
    rw [p.as_sum]
    apply Finset.dvd_sum
    intro m _
    have he := congrArg (fun v : MateS => v.coeff m) h
    have hr : (p.coeff m).IsRoot a := by
      simpa [Polynomial.IsRoot.def, mateSpec, MvPolynomial.coeff_map] using he
    obtain ⟨b, hb⟩ := Polynomial.dvd_iff_isRoot.mpr hr
    refine ⟨monomial m b, ?_⟩
    change monomial m (p.coeff m) =
      monomial 0 (Polynomial.X - Polynomial.C a) * monomial m b
    rw [MvPolynomial.monomial_mul_monomial, zero_add, hb]
  · rintro ⟨b, hb⟩
    rw [hb, map_mul]
    simp [mateSpec]

theorem mate_spec_partial (a : ℂ) (i : Fin 2) (p : MateR) :
    mateSpec a (pderiv i p) = pderiv i (mateSpec a p) := by
  classical
  have hX (j : Fin 2) : mateSpec a (pderiv i (X j : MateR)) = pderiv i (X j : MateS) := by
    by_cases h : i = j
    · subst j; simp [pderiv_X]
    · simp [pderiv_X, Ne.symm h]
  have sx (j : Fin 2) : mateSpec a (X j) = X j := by simp [mateSpec]
  induction p using MvPolynomial.induction_on with
  | C d => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, sx, hp, hX]

theorem mate_spec_jac (a : ℂ) (F G : MateR) :
    mateSpec a (mateJac F G) = mateJac (mateSpec a F) (mateSpec a G) := by
  simp only [mateJac, map_sub, map_mul, mate_spec_partial]

theorem mate_specialize_aeval (a : ℂ) (F : MateR) (p : ℂ[X]) :
    mateSpec a (Polynomial.aeval F (p.map (Polynomial.C : ℂ →+* ℂ[X]))) =
    Polynomial.aeval (mateSpec a F) p := by
  let σ := mateSpec a
  let E : (ℂ[X])[X] →ₐ[ℂ[X]] MateR := Polynomial.aeval F
  let V : ℂ[X] →ₐ[ℂ] MateS := Polynomial.aeval (σ F)
  have ec (r : ℂ[X]) : E (Polynomial.C r) = C r := E.commutes r
  have vc (c : ℂ) : V (Polynomial.C c) = C c := V.commutes c
  have ex : E Polynomial.X = F := Polynomial.aeval_X _
  have vx : V Polynomial.X = σ F := Polynomial.aeval_X _
  have sc (c : ℂ) : σ (C (Polynomial.C c)) = C c := by simp [σ, mateSpec]
  change σ (E (p.map Polynomial.C)) = V p
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, map_add, hp, hq]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      map_mul, map_pow, ec, vc, ex, vx, sc]

theorem mate_deriv_aeval_zero {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    (D : Derivation A R R) (F : R) (hF : D F = 0) (p : A[X]) :
    D (Polynomial.aeval F p) = 0 := by
  let E : A[X] →ₐ[A] R := Polynomial.aeval F
  have ec (c : A) : E (Polynomial.C c) = algebraMap A R c := E.commutes c
  have ex : E Polynomial.X = F := Polynomial.aeval_X _
  have powz (n : ℕ) : D (F ^ n) = 0 := by
    induction n with
    | zero => simp
    | succ n ih => simp [pow_succ, Derivation.leibniz, ih, hF]
  change D (E p) = 0
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, add_zero]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, ex, ec]
    simp [Derivation.leibniz, powz]

theorem mate_pair_repair (F G H : MateR) (l : ℂ[X]) (p : (ℂ[X])[X])
    (h : G - Polynomial.aeval F p = C l * H) :
    (matePair F G).range ≤ (matePair F H).range ∧ mateJac F G = C l * mateJac F H := by
  let N := matePair F H
  have hF : F ∈ N.range := ⟨X 0, matePair_zero _ _⟩
  have hH : H ∈ N.range := ⟨X 1, matePair_one _ _⟩
  have e : N.comp (Polynomial.aeval (X 0 : MateR)) = Polynomial.aeval F := by
    apply Polynomial.algHom_ext
    change N (Polynomial.aeval (X 0 : MateR) Polynomial.X) = Polynomial.aeval F Polynomial.X
    rw [Polynomial.aeval_X, Polynomial.aeval_X]
    exact matePair_zero _ _
  have hp : Polynomial.aeval F p ∈ N.range := ⟨_, DFunLike.congr_fun e p⟩
  have he : G = C l * H + Polynomial.aeval F p := sub_eq_iff_eq_add.mp h
  have hG : G ∈ N.range := he ▸ N.range.add_mem (N.range.mul_mem (N.range.algebraMap_mem l) hH) hp
  constructor
  · rintro _ ⟨t, rfl⟩
    change matePair F G t ∈ N.range
    induction t using MvPolynomial.induction_on with
    | C c =>
      rw [show matePair F G (C c) = C c from (matePair F G).commutes c]
      exact N.range.algebraMap_mem c
    | add f g hf hg => rw [map_add]; exact N.range.add_mem hf hg
    | mul_X f i hf =>
      rw [map_mul]
      apply N.range.mul_mem hf
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
      rcases hi with h | h <;> subst i
      · rwa [matePair_zero]
      · rwa [matePair_one]
  · let D : Derivation ℂ[X] MateR MateR := pderiv 0 F • pderiv 1 - pderiv 1 F • pderiv 0
    have df : D F = 0 := by
      change pderiv 0 F * pderiv 1 F - pderiv 1 F * pderiv 0 F = 0
      ring
    have dc : D (C l) = 0 := by
      change pderiv 0 F * pderiv 1 (C l) - pderiv 1 F * pderiv 0 (C l) = 0
      simp
    change D G = C l * D H
    rw [he, map_add, mate_deriv_aeval_zero D F df, add_zero, Derivation.leibniz, dc]
    simp [smul_eq_mul]

theorem mate_repair_at_root (F G : MateR) (d : ℂ[X]) (hd : d ≠ 0)
    (hJ : mateJac F G = C d) (a : ℂ) (ha : d.IsRoot a)
    (line : QuotientIsPolynomialRing 2 (mateSpec a F)) :
    ∃ (H : MateR) (b : ℂ[X]), (matePair F G).range ≤ (matePair F H).range ∧
      b ≠ 0 ∧ mateJac F H = C b ∧ d = (Polynomial.X - Polynomial.C a) * b ∧
      b.natDegree + 1 = d.natDegree := by
  have hj : mateJac (mateSpec a F) (mateSpec a G) = 0 := by
    rw [← mate_spec_jac, hJ]
    simpa [mateSpec] using congrArg (C (σ := Fin 2)) (show d.eval a = 0 from ha)
  obtain ⟨p, hp⟩ := mate_line_kernel _ _ line hj
  let P := p.map (Polynomial.C : ℂ →+* ℂ[X])
  have hz : mateSpec a (G - Polynomial.aeval F P) = 0 := by
    rw [map_sub, mate_specialize_aeval, hp, sub_self]
  obtain ⟨H, hH⟩ := (mate_spec_zero a _).mp hz
  obtain ⟨hle, hfac⟩ := mate_pair_repair F G H _ P hH
  obtain ⟨b, hb⟩ := Polynomial.dvd_iff_isRoot.mpr ha
  have hn : b ≠ 0 := fun h => hd (by rw [hb, h, mul_zero])
  refine ⟨H, b, hle, hn, ?_, hb, ?_⟩
  · apply mul_left_cancel₀ (mate_C_ne_zero (ι := Fin 2) (Polynomial.X_sub_C_ne_zero a))
    calc
      _ = mateJac F G := hfac.symm
      _ = C d := hJ
      _ = _ := by rw [hb, map_mul]
  · rw [hb, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) hn,
        Polynomial.natDegree_X_sub_C]
    omega

theorem mate_injective_of_nonzero_jac (θ : MateS →ₐ[ℂ] MateS)
    (hj : mateJac (θ (X 0)) (θ (X 1)) ≠ 0) : Function.Injective θ := by
  classical
  let w (m : Fin 2 →₀ ℕ) := m 0 + m 1
  have inc (m : Fin 2 →₀ ℕ) (i : Fin 2) :
      w (m + Finsupp.single i 1) = w m + 1 := by
    fin_cases i <;> simp [w] <;> omega
  have closed (p : MateS) (hp : θ p = 0) (i : Fin 2) : θ (pderiv i p) = 0 := by
    have e₀ := mate_chain θ 0 p
    have e₁ := mate_chain θ 1 p
    rw [hp, map_zero] at e₀ e₁
    suffices he : θ (pderiv i p) * (pderiv 0 (θ (X 0)) * pderiv 1 (θ (X 1)) -
        pderiv 1 (θ (X 0)) * pderiv 0 (θ (X 1))) = 0 from
      (mul_eq_zero.mp he).resolve_right hj
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
    rcases hi with h | h <;> subst i
    · linear_combination -(pderiv 1 (θ (X 1))) * e₀ + (pderiv 0 (θ (X 1))) * e₁
    · linear_combination (pderiv 1 (θ (X 0))) * e₀ - (pderiv 0 (θ (X 0))) * e₁
  have aux (n : ℕ) : ∀ p : MateS, (∀ m, n ≤ w m → p.coeff m = 0) → θ p = 0 → p = 0 := by
    induction n with
    | zero =>
      intro p H _
      apply MvPolynomial.ext
      intro m
      simpa using H m (Nat.zero_le _)
    | succ n ih =>
      intro p H hp
      have hD (i : Fin 2) : pderiv i p = 0 := by
        apply ih _ ?_ (closed p hp i)
        intro m hm
        have h := H (m + Finsupp.single i 1) (by rw [inc]; omega)
        simp [MvPolynomial.coeff_pderiv, h]
      have hC : p = C (p.coeff 0) := by
        apply MvPolynomial.ext
        intro m
        by_cases hm : m = 0
        · subst m; simp
        obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
          by_contra! h
          exact hm (Finsupp.ext fun j => h j)
        have hle : Finsupp.single i 1 ≤ m := by
          intro j
          by_cases h : i = j
          · subst j; simpa using (show 1 ≤ m i by omega)
          · simp [Ne.symm h]
        let e := m - Finsupp.single i 1
        have he : e + Finsupp.single i 1 = m := tsub_add_cancel_of_le hle
        have hcoeff := congrArg (fun q : MateS => q.coeff e) (hD i)
        change (pderiv i p).coeff e = (0 : MateS).coeff e at hcoeff
        have hz : p.coeff m * ((e i : ℂ) + 1) = 0 := by
          simpa [MvPolynomial.coeff_pderiv, he] using hcoeff
        have hne : (e i : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (e i)
        simpa [MvPolynomial.coeff_C, hm, Ne.symm hm] using (mul_eq_zero.mp hz).resolve_right hne
      have hc : θ (C (p.coeff 0)) = C (p.coeff 0) := θ.commutes _
      exact hC.trans (hc.symm.trans ((congrArg θ hC.symm).trans hp))
  apply (injective_iff_map_eq_zero θ).2
  intro p hp
  apply aux (p.support.sup w + 1) p ?_ hp
  intro m hm
  by_contra hn
  have hmem : m ∈ p.support := by simpa using hn
  have hle : w m ≤ p.support.sup w := Finset.le_sup hmem
  omega

theorem mate_cancel_one (θ : MateR →ₐ[ℂ[X]] MateR) (a : ℂ)
    (hj : mateJac (mateSpec a (θ (X 0))) (mateSpec a (θ (X 1))) ≠ 0)
    (r : MateR) (hr : C (Polynomial.X - Polynomial.C a) * r ∈ θ.range) : r ∈ θ.range := by
  let U : MateS →ₐ[ℂ] MateS := aeval (fun i => mateSpec a (θ (X i)))
  have ux (i : Fin 2) : U (X i) = mateSpec a (θ (X i)) := aeval_X _ _
  have hi : Function.Injective U := mate_injective_of_nonzero_jac U (by rwa [ux, ux])
  have mc (c : ℂ[X]) : mateSpec a (C c) = C (c.eval a) := by simp [mateSpec]
  have mx (i : Fin 2) : mateSpec a (X i) = X i := by simp [mateSpec]
  have uc (c : ℂ) : U (C c) = C c := U.commutes c
  have tc (c : ℂ[X]) : θ (C c) = C c := θ.commutes c
  have natl (f : MateR) : U (mateSpec a f) = mateSpec a (θ f) := by
    induction f using MvPolynomial.induction_on with
    | C c => rw [tc, mc, uc]
    | add f g hf hg => simp only [map_add, hf, hg]
    | mul_X f i hf => simp only [map_mul, hf, mx, ux]
  obtain ⟨p, hp⟩ := hr
  change θ p = C (Polynomial.X - Polynomial.C a) * r at hp
  have hz : mateSpec a p = 0 := by
    apply hi
    rw [map_zero, natl, hp, map_mul, mc]
    simp
  obtain ⟨b, hb⟩ := (mate_spec_zero a p).mp hz
  rw [hb, map_mul, tc] at hp
  exact ⟨b, mul_left_cancel₀ (mate_C_ne_zero (Polynomial.X_sub_C_ne_zero a)) hp⟩

theorem mate_rootless_aut (F G : MateR) (hg : MateGeneric F G) (d : ℂ[X])
    (hJ : mateJac F G = C d) (hno : ∀ a : ℂ, ¬ d.IsRoot a) :
    ∃ e : MateR ≃ₐ[ℂ[X]] MateR, e (X 0) = F := by
  classical
  let θ := matePair F G
  have one (a : ℂ) (r : MateR) :
      C (Polynomial.X - Polynomial.C a) * r ∈ θ.range → r ∈ θ.range := by
    apply mate_cancel_one
    change mateJac (mateSpec a (matePair F G (X 0))) (mateSpec a (matePair F G (X 1))) ≠ 0
    rw [matePair_zero, matePair_one, ← mate_spec_jac, hJ]
    change MvPolynomial.map (Polynomial.evalRingHom a) (C d) ≠ 0
    rw [MvPolynomial.map_C]
    exact mate_C_ne_zero (hno a)
  have hx (i : Fin 2) : X i ∈ θ.range := by
    obtain ⟨v, hv, hr⟩ := hg i
    change C v * X i ∈ θ.range at hr
    let L (a : ℂ) := Polynomial.X - Polynomial.C a
    have cancel (s : Multiset ℂ) : C (s.map L).prod * X i ∈ θ.range → X i ∈ θ.range := by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, map_mul, mul_assoc]
        exact fun h => ih (one a _ h)
    have he : Polynomial.C v.leadingCoeff⁻¹ * v = (v.roots.map L).prod := calc
      _ = Polynomial.C v.leadingCoeff⁻¹ *
          (Polynomial.C v.leadingCoeff * (v.roots.map L).prod) :=
        congrArg (Polynomial.C v.leadingCoeff⁻¹ * ·) (IsAlgClosed.splits v).eq_prod_roots
      _ = _ := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hv),
          map_one, one_mul]
    have H := θ.range.mul_mem (θ.range.algebraMap_mem (Polynomial.C v.leadingCoeff⁻¹)) hr
    change C (Polynomial.C v.leadingCoeff⁻¹) * (C v * X i) ∈ θ.range at H
    rw [← mul_assoc, ← map_mul, he] at H
    exact cancel v.roots H
  have hs : Function.Surjective θ := by
    intro p
    change p ∈ θ.range
    induction p using MvPolynomial.induction_on with
    | C c => exact θ.range.algebraMap_mem c
    | add f g hf hh => exact θ.range.add_mem hf hh
    | mul_X f i hf => exact θ.range.mul_mem hf (hx i)
  exact ⟨AlgEquiv.ofBijective θ ⟨Problem.pencil_hopfian θ.toRingHom hs, hs⟩, matePair_zero F G⟩

theorem mate_descent_finite (F G : MateR) (hg : MateGeneric F G) (d : ℂ[X]) (hd : d ≠ 0)
    (hJ : mateJac F G = C d)
    (lines : ∀ a : ℂ, d.IsRoot a → QuotientIsPolynomialRing 2 (mateSpec a F)) :
    ∃ e : MateR ≃ₐ[ℂ[X]] MateR, e (X 0) = F := by
  classical
  suffices aux : ∀ n : ℕ, ∀ T : MateR, ∀ b : ℂ[X], b.natDegree = n →
      MateGeneric F T → b ≠ 0 → mateJac F T = C b → b ∣ d →
      ∃ e : MateR ≃ₐ[ℂ[X]] MateR, e (X 0) = F from aux _ G d rfl hg hd hJ dvd_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T b hn hgen hb hdet hdiv
    by_cases hx : ∃ a : ℂ, b.IsRoot a
    · obtain ⟨a, ha⟩ := hx
      have hda : d.IsRoot a := by
        apply Polynomial.dvd_iff_isRoot.mp
        exact (Polynomial.dvd_iff_isRoot.mpr ha).trans hdiv
      obtain ⟨H, c, hle, hc, he, hfac, hdeg⟩ :=
        mate_repair_at_root F T b hb hdet a ha (lines a hda)
      have hdvd : c ∣ b := hfac ▸ dvd_mul_left _ _
      apply ih c.natDegree (by omega) H c rfl _ hc he (hdvd.trans hdiv)
      intro i
      obtain ⟨v, hv, hi⟩ := hgen i
      exact ⟨v, hv, hle hi⟩
    · exact mate_rootless_aut F T hgen b hdet (fun a ha => hx ⟨a, ha⟩)

theorem mate_descent (F G : MateR) (hg : MateGeneric F G)
    (lines : ∀ a : ℂ, QuotientIsPolynomialRing 2 (mateSpec a F)) :
    ∃ e : MateR ≃ₐ[ℂ[X]] MateR, e (X 0) = F := by
  obtain ⟨d, hd, hJ⟩ := mate_generic_jac F G hg
  exact mate_descent_finite F G hg d hd hJ (fun a _ => lines a)



end Problem

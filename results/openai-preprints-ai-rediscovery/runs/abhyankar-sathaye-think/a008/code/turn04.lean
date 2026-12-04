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

open scoped Polynomial

private theorem descent_minimal_slope
    {R : Type*} [CommRing R] [Algebra ℂ R]
    (ι : R →ₐ[ℂ] (ℂ[X])[X]) (w : R)
    (hw : ι w = Polynomial.C (Polynomial.X : ℂ[X]))
    (hprime : ∀ a : ℂ, (Ideal.span {w - algebraMap ℂ R a}).IsPrime)
    (hlift : ∃ v : R, (ι v).natDegree = 1) :
    ∃ v : R, (ι v).natDegree = 1 ∧ ∀ a : ℂ,
      Function.Injective
        (Polynomial.aeval (Ideal.Quotient.mk (Ideal.span {w - algebraMap ℂ R a}) v) :
          ℂ[X] →ₐ[ℂ] (R ⧸ Ideal.span {w - algebraMap ℂ R a})) := by
  classical
  let L (j : ℕ) : Prop :=
    ∃ v : R, (ι v).natDegree = 1 ∧ ((ι v).coeff 1).natDegree = j
  have hex : ∃ j, L j := by
    obtain ⟨v, hv⟩ := hlift
    exact ⟨_, v, hv, rfl⟩
  obtain ⟨v, hv, hminv⟩ := Nat.find_spec hex
  refine ⟨v, hv, ?_⟩
  intro a
  let I : Ideal R := Ideal.span {w - algebraMap ℂ R a}
  let q := Ideal.Quotient.mkₐ ℂ I
  letI : IsDomain (R ⧸ I) := (Ideal.Quotient.isDomain_iff_prime I).mpr (hprime a)
  have hC (d : ℂ) : ι (algebraMap ℂ R d) = Polynomial.C (Polynomial.C d) :=
    ι.commutes d
  have hsep (d : ℂ) : q v ≠ algebraMap ℂ (R ⧸ I) d := by
    intro he
    have heq : Ideal.Quotient.mk I v = Ideal.Quotient.mk I (algebraMap ℂ R d) :=
      he.trans (q.commutes d).symm
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp heq)
    have hpol : ι v - Polynomial.C (Polynomial.C d) =
        Polynomial.C (Polynomial.X - Polynomial.C a) * ι t := by
      simpa only [map_sub, map_mul, hw, hC] using congrArg ι ht
    have hcoeff : (ι v).coeff 1 = (Polynomial.X - Polynomial.C a) * (ι t).coeff 1 := by
      have h := congrArg (fun p : (ℂ[X])[X] => p.coeff 1) hpol
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul] at h
      simpa using h
    have hv0 : ι v ≠ 0 := by
      intro hz
      simp [hz] at hv
    have hv1 : (ι v).coeff 1 ≠ 0 := by
      rw [← hv]
      exact Polynomial.leadingCoeff_ne_zero.mpr hv0
    have ht1 : (ι t).coeff 1 ≠ 0 := fun hz => hv1 (by rw [hcoeff, hz, mul_zero])
    have ht0 : ι t ≠ 0 := fun hz => ht1 (by simp [hz])
    have hca : (Polynomial.C (Polynomial.X - Polynomial.C a) : (ℂ[X])[X]) ≠ 0 :=
      fun hz => Polynomial.X_sub_C_ne_zero a
        (Polynomial.C_injective (hz.trans (map_zero Polynomial.C).symm))
    have hle := Polynomial.natDegree_sub_le (ι v) (Polynomial.C (Polynomial.C d))
    rw [hpol, Polynomial.natDegree_mul hca ht0] at hle
    simp only [Polynomial.natDegree_C, zero_add, hv, Nat.max_zero] at hle
    have htdeg : (ι t).natDegree = 1 :=
      le_antisymm hle (Polynomial.le_natDegree_of_ne_zero ht1)
    have hmin := Nat.find_min' hex
      (show L ((ι t).coeff 1).natDegree from ⟨t, htdeg, rfl⟩)
    have hs := congrArg Polynomial.natDegree hcoeff
    rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) ht1,
      Polynomial.natDegree_X_sub_C] at hs
    omega
  change Function.Injective (Polynomial.aeval (q v) : ℂ[X] →ₐ[ℂ] (R ⧸ I))
  apply (injective_iff_map_eq_zero _).2
  intro p hp
  by_contra hp0
  have hlc : algebraMap ℂ (R ⧸ I) p.leadingCoeff ≠ 0 :=
    ((isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp0)).map
      (algebraMap ℂ (R ⧸ I))).ne_zero
  have hprod (s : Multiset ℂ) :
      Polynomial.aeval (q v) ((s.map (fun d => Polynomial.X - Polynomial.C d)).prod) ≠ 0 := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons d s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub,
        Polynomial.aeval_X, Polynomial.aeval_C]
      exact mul_ne_zero (sub_ne_zero.mpr (hsep d)) ih
  rw [(IsAlgClosed.splits p).eq_prod_roots, map_mul, Polynomial.aeval_C] at hp
  exact (mul_ne_zero hlc (hprod p.roots)) hp

private theorem chart_aeval_mem {R : Type*} [CommRing R] [Algebra ℂ R]
    (S : Subalgebra ℂ R) {x : R} (hx : x ∈ S) (p : ℂ[X]) :
    Polynomial.aeval x p ∈ S := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact S.add_mem hp hq
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      Polynomial.aeval_C, Polynomial.aeval_X]
    exact S.mul_mem (S.algebraMap_mem a) (S.pow_mem hx n)

theorem pair_chart_cancel_denominator {R : Type*} [CommRing R] [IsDomain R] [Algebra ℂ R]
    (w v : R) (hn : ∀ a : ℂ, w - algebraMap ℂ R a ≠ 0)
    (hind : ∀ a : ℂ, Function.Injective
      (Polynomial.aeval (Ideal.Quotient.mk (Ideal.span {w - algebraMap ℂ R a}) v) :
        ℂ[X] →ₐ[ℂ] (R ⧸ Ideal.span {w - algebraMap ℂ R a})))
    (k : ℂ[X]) (hk : k ≠ 0) (r : R)
    (hr : Polynomial.aeval w k * r ∈ Algebra.adjoin ℂ ({w, v} : Set R)) :
    r ∈ Algebra.adjoin ℂ ({w, v} : Set R) := by
  classical
  let S := Algebra.adjoin ℂ ({w, v} : Set R)
  let b : ℂ[X] →ₐ[ℂ] R := Polynomial.aeval v
  let E := Polynomial.eval₂AlgHom b w (fun _ => Commute.all _ _)
  have hwS : w ∈ S := Algebra.subset_adjoin (by simp)
  have hvS : v ∈ S := Algebra.subset_adjoin (by simp)
  have hbC (a : ℂ) : b (Polynomial.C a) = algebraMap ℂ R a := Polynomial.aeval_C _ _
  have hEX : E Polynomial.X = w := by simp [E, Polynomial.eval₂AlgHom_apply]
  have hEC (p : ℂ[X]) : E (Polynomial.C p) = b p := by
    simp [E, Polynomial.eval₂AlgHom_apply]
  have hSE : S ≤ E.range := by
    apply Algebra.adjoin_le
    intro x hx
    rcases Set.mem_insert_iff.mp hx with h | h
    · exact ⟨_, hEX.trans h.symm⟩
    · have he : x = v := Set.mem_singleton_iff.mp h
      exact ⟨Polynomial.C Polynomial.X,
        ((hEC Polynomial.X).trans (Polynomial.aeval_X v)).trans he.symm⟩
  have hES (p : (ℂ[X])[X]) : E p ∈ S := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add]
      exact S.add_mem hp hq
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, hEC, hEX]
      exact S.mul_mem (chart_aeval_mem S hvS a) (S.pow_mem hwS n)
  have peel (a : ℂ) (t : R) (ht : (w - algebraMap ℂ R a) * t ∈ S) : t ∈ S := by
    let q := Ideal.Quotient.mkₐ ℂ (Ideal.span {w - algebraMap ℂ R a})
    have he : q.comp b = Polynomial.aeval (q v) := by
      apply Polynomial.algHom_ext
      change q (b Polynomial.X) = Polynomial.aeval (q v) Polynomial.X
      simp [b]
    have hi : Function.Injective
        ((Ideal.Quotient.mkₐ ℂ (Ideal.span {w - b (Polynomial.C a)})).comp b) := by
      rw [hbC]
      change Function.Injective (q.comp b)
      rw [he]
      exact hind a
    obtain ⟨p, hp⟩ := hSE ht
    change E p = (w - algebraMap ℂ R a) * t at hp
    have hp' : (w - b (Polynomial.C a)) ^ 1 * t = E p := by
      rw [pow_one, hbC]
      exact hp.symm
    obtain ⟨u, _, hu⟩ := Problem.chart_cancel_linear_power b w (Polynomial.C a)
      (by simpa only [hbC] using hn a) hi 1 t p hp'
    change t = E u at hu
    exact hu.symm ▸ hES u
  have strip (s : Multiset ℂ) : ∀ t : R,
      Polynomial.aeval w ((s.map (fun a => Polynomial.X - Polynomial.C a)).prod) * t ∈ S →
      t ∈ S := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      intro t ht
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub, Polynomial.aeval_X,
        Polynomial.aeval_C, mul_assoc] at ht
      exact ih t (peel a _ ht)
  let roots := (k.roots.map (fun a => Polynomial.X - Polynomial.C a)).prod
  have he : Polynomial.aeval w k =
      algebraMap ℂ R k.leadingCoeff * Polynomial.aeval w roots := by
    calc
      _ = Polynomial.aeval w (Polynomial.C k.leadingCoeff * roots) :=
        congrArg (Polynomial.aeval w) (IsAlgClosed.splits k).eq_prod_roots
      _ = _ := by rw [map_mul, Polynomial.aeval_C]
  change Polynomial.aeval w k * r ∈ S at hr
  rw [he] at hr
  have hr' : Polynomial.aeval w roots * (algebraMap ℂ R k.leadingCoeff * r) ∈ S := by
    rw [show Polynomial.aeval w roots * (algebraMap ℂ R k.leadingCoeff * r) =
      (algebraMap ℂ R k.leadingCoeff * Polynomial.aeval w roots) * r by ring]
    exact hr
  have H := S.mul_mem (S.algebraMap_mem k.leadingCoeff⁻¹) (strip k.roots _ hr')
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hk),
    map_one, one_mul] at H

theorem affine_lift_generates_of_fiberwise_independent
    {R : Type*} [CommRing R] [IsDomain R] [Algebra ℂ R]
    (ι : R →ₐ[ℂ] (ℂ[X])[X]) (hinj : Function.Injective ι) (w v : R)
    (hw : ι w = Polynomial.C (Polynomial.X : ℂ[X])) (hv : (ι v).natDegree = 1)
    (hind : ∀ a : ℂ, Function.Injective
      (Polynomial.aeval (Ideal.Quotient.mk (Ideal.span {w - algebraMap ℂ R a}) v) :
        ℂ[X] →ₐ[ℂ] (R ⧸ Ideal.span {w - algebraMap ℂ R a}))) :
    Algebra.adjoin ℂ ({w, v} : Set R) = ⊤ := by
  classical
  let S := Algebra.adjoin ℂ ({w, v} : Set R)
  let T := S.map ι
  have hwS : w ∈ S := Algebra.subset_adjoin (by simp)
  have hvS : v ∈ S := Algebra.subset_adjoin (by simp)
  have hiW (p : ℂ[X]) : ι (Polynomial.aeval w p) = Polynomial.C p := by
    have he : ι.comp (Polynomial.aeval w) =
        (Polynomial.CAlgHom : ℂ[X] →ₐ[ℂ] (ℂ[X])[X]) := by
      apply Polynomial.algHom_ext
      change ι (Polynomial.aeval w Polynomial.X) = Polynomial.C Polynomial.X
      rw [Polynomial.aeval_X, hw]
    exact DFunLike.congr_fun he p
  have hC (p : ℂ[X]) : Polynomial.C p ∈ T := ⟨_, chart_aeval_mem S hwS p, hiW p⟩
  let k := (ι v).coeff 1
  let d := (ι v).coeff 0
  have hk : k ≠ 0 := by
    change (ι v).coeff 1 ≠ 0
    rw [← hv]
    apply Polynomial.leadingCoeff_ne_zero.mpr
    intro hz
    simp [hz] at hv
  have hlin : ι v = Polynomial.C k * Polynomial.X + Polynomial.C d := by
    apply Polynomial.ext
    intro n
    cases n with
    | zero => simp [d]
    | succ n =>
      cases n with
      | zero => simp [k]
      | succ n =>
        have hz : (ι v).coeff (n + 2) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simpa [Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C] using hz
  have hZ : Polynomial.C k * Polynomial.X ∈ T := by
    have H := T.sub_mem (show ι v ∈ T from ⟨v, hvS, rfl⟩) (hC d)
    rwa [hlin, add_sub_cancel_right] at H
  have clear (p : (ℂ[X])[X]) : ∃ j : ℕ, (Polynomial.C k)^j * p ∈ T := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨i, hi⟩ := hp
      obtain ⟨j, hj⟩ := hq
      refine ⟨i + j, ?_⟩
      rw [pow_add]
      convert T.add_mem (T.mul_mem (T.pow_mem (hC k) j) hi)
        (T.mul_mem (T.pow_mem (hC k) i) hj) using 1 <;> ring
    | monomial n a =>
      refine ⟨n, ?_⟩
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      have H := T.mul_mem (hC a) (T.pow_mem hZ n)
      rw [mul_pow] at H
      convert H using 1 <;> ring
  have hn (a : ℂ) : w - algebraMap ℂ R a ≠ 0 := by
    intro hz
    have he := congrArg ι (sub_eq_zero.mp hz)
    have hc : ι (algebraMap ℂ R a) = Polynomial.C (Polynomial.C a) := ι.commutes a
    rw [hw, hc] at he
    exact Polynomial.X_sub_C_ne_zero a (sub_eq_zero.mpr (Polynomial.C_injective he))
  apply top_unique
  intro r _
  obtain ⟨j, hj⟩ := clear (ι r)
  obtain ⟨s, hs, he⟩ := hj
  apply pair_chart_cancel_denominator w v hn hind (k^j) (pow_ne_zero _ hk) r
  have h : s = Polynomial.aeval w (k^j) * r := by
    apply hinj
    rw [map_mul, hiW, map_pow]
    exact he
  exact h ▸ hs

private abbrev DescentPlane := MvPolynomial (Fin 2) ℂ

private theorem plane_coordinate_of_affine_lift
    (ι : DescentPlane →ₐ[ℂ] (ℂ[X])[X]) (hinj : Function.Injective ι)
    (w : DescentPlane) (hw : ι w = Polynomial.C (Polynomial.X : ℂ[X]))
    (hlift : ∃ v : DescentPlane, (ι v).natDegree = 1) : IsCoordinate 2 w := by
  have hc (a : ℂ) : ι (algebraMap ℂ DescentPlane a) = Polynomial.C (Polynomial.C a) :=
    ι.commutes a
  have reflectUnit (r : DescentPlane) (hr : IsUnit (ι r)) : IsUnit r := by
    obtain ⟨b, hb, he⟩ := Polynomial.isUnit_iff.mp hr
    obtain ⟨a, ha, he'⟩ := Polynomial.isUnit_iff.mp hb
    have hh : algebraMap ℂ DescentPlane a = r :=
      hinj ((hc a).trans ((congrArg (fun p : ℂ[X] => (Polynomial.C p : (ℂ[X])[X])) he').trans he))
    exact hh ▸ ha.map (algebraMap ℂ DescentPlane)
  have hprime (a : ℂ) : (Ideal.span {w - algebraMap ℂ DescentPlane a}).IsPrime := by
    have he : ι (w - algebraMap ℂ DescentPlane a) = Polynomial.C (Polynomial.X - Polynomial.C a) := by
      rw [map_sub, hw, hc, map_sub]
    have hi : Irreducible (ι (w - algebraMap ℂ DescentPlane a)) := by
      rw [he]
      exact Problem.pencil_irred_const (Polynomial.irreducible_X_sub_C a)
    have hir : Irreducible (w - algebraMap ℂ DescentPlane a) := by
      refine irreducible_iff.mpr ⟨fun hu => hi.not_isUnit (hu.map ι), ?_⟩
      intro p q hpq
      exact (hi.isUnit_or_isUnit ((congrArg ι hpq).trans (map_mul ι p q))).imp
        (reflectUnit p) (reflectUnit q)
    exact (Ideal.span_singleton_prime hir.ne_zero).mpr hir.prime
  obtain ⟨v, hv, hres⟩ := descent_minimal_slope ι w hw hprime hlift
  have hgen := affine_lift_generates_of_fiberwise_independent ι hinj w v hw hv hres
  let f : DescentPlane →ₐ[ℂ] DescentPlane := MvPolynomial.aeval ![w, v]
  have fw : f (MvPolynomial.X 0) = w := MvPolynomial.aeval_X _ _
  have fv : f (MvPolynomial.X 1) = v := MvPolynomial.aeval_X _ _
  have hsur : Function.Surjective f := by
    apply (AlgHom.range_eq_top f).mp
    apply top_unique
    rw [← hgen]
    apply Algebra.adjoin_le
    intro x hx
    rcases Set.mem_insert_iff.mp hx with he | he
    · exact ⟨_, fw.trans he.symm⟩
    · exact ⟨_, fv.trans (Set.mem_singleton_iff.mp he).symm⟩
  exact ⟨AlgEquiv.ofBijective f ⟨Problem.pencil_hopfian f.toRingHom hsur, hsur⟩, 0, fw⟩

private theorem descent_lift_parameter
    (ι : DescentPlane →ₐ[ℂ] (ℂ[X])[X]) (hinj : Function.Injective ι)
    (A : DescentPlane) (k : ℂ[X]) (hk : 0 < k.natDegree) (hA : ι A = Polynomial.C k)
    (d u : DescentPlane) (hd : d ≠ 0)
    (hu : ι u = ι d * Polynomial.C (Polynomial.X : ℂ[X])) :
    ∃ w, ι w = Polynomial.C (Polynomial.X : ℂ[X]) := by
  classical
  let t : (ℂ[X])[X] := Polynomial.C Polynomial.X
  let c := algebraMap ℂ DescentPlane
  have hc (a : ℂ) : ι (c a) = Polynomial.C (Polynomial.C a) := ι.commutes a
  have hk0 : k ≠ 0 := by intro h; simp [h] at hk
  have hcard : k.roots.card ≠ 0 := by
    intro hz
    have hs : k.roots = 0 := Multiset.card_eq_zero.mp hz
    have hh : k = Polynomial.C k.leadingCoeff := by
      simpa [hs] using (IsAlgClosed.splits k).eq_prod_roots
    have h := congrArg Polynomial.natDegree hh
    rw [Polynomial.natDegree_C] at h
    omega
  have liftprod (l : Multiset ℂ) :
      (Polynomial.C (l.map (fun a => Polynomial.X - Polynomial.C a)).prod : (ℂ[X])[X]) =
        (l.map (fun a => t - ι (c a))).prod := by
    induction l using Multiset.induction_on with
    | empty => simp
    | cons a l ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub, ih, hc, t]
  have hA' : ι A = ι (c k.leadingCoeff) * (k.roots.map (fun a => t - ι (c a))).prod := by
    calc
      _ = Polynomial.C k := hA
      _ = Polynomial.C (Polynomial.C k.leadingCoeff *
          (k.roots.map (fun a => Polynomial.X - Polynomial.C a)).prod) :=
        congrArg (fun p : ℂ[X] => (Polynomial.C p : (ℂ[X])[X])) (IsAlgClosed.splits k).eq_prod_roots
      _ = _ := by rw [map_mul, liftprod, hc]
  suffices H : ∀ e : DescentPlane, e ≠ 0 → ∀ b : DescentPlane,
      ι b = ι e * t → ∃ w, ι w = t from H d hd u hu
  intro e
  induction e using WfDvdMonoid.induction_on_irreducible with
  | zero => simp
  | unit e he =>
    intro _ b hb
    obtain ⟨g, rfl⟩ := he
    refine ⟨(↑g⁻¹ : DescentPlane) * b, ?_⟩
    rw [map_mul, hb, ← mul_assoc, ← map_mul]
    simp
  | mul s i hs hi ih =>
    intro hne b hb
    have prodEq (l : Multiset ℂ) :
        ι (l.map (fun a => b - (i*s) * c a)).prod =
          ι (i*s)^l.card * (l.map (fun a => t - ι (c a))).prod := by
      induction l using Multiset.induction_on with
      | empty => simp
      | cons a l il =>
        simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, map_mul,
          map_sub, hb, il, pow_succ]
        ring
    have hEq : (i*s)^k.roots.card * A =
        c k.leadingCoeff * (k.roots.map (fun a => b - (i*s) * c a)).prod := by
      apply hinj
      simp only [map_mul, map_pow, hA', prodEq]
      ring
    have hfac : i ∣ (i*s)^k.roots.card * A := by
      cases he : k.roots.card with
      | zero => exact (hcard he).elim
      | succ j =>
        exact ⟨(i*s)^j * s * A, by rw [pow_succ]; ring⟩
    rw [hEq] at hfac
    have hnot : ¬ i ∣ c k.leadingCoeff := fun h => hi.not_isUnit
      (isUnit_of_dvd_unit h ((isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hk0)).map c))
    have hstrip (l : Multiset ℂ) : i ∣ (l.map (fun a => b - (i*s) * c a)).prod → i ∣ b := by
      induction l using Multiset.induction_on with
      | empty =>
        intro h
        exact (hi.not_isUnit (isUnit_of_dvd_unit (show i ∣ 1 by simpa using h) isUnit_one)).elim
      | cons a l il =>
        intro h
        rw [Multiset.map_cons, Multiset.prod_cons] at h
        rcases hi.prime.dvd_or_dvd h with H | H
        · have hh : i ∣ (i*s) * c a := ⟨s * c a, mul_assoc _ _ _⟩
          simpa only [sub_add_cancel] using dvd_add H hh
        · exact il H
    obtain ⟨b', hb'⟩ := hstrip k.roots ((hi.prime.dvd_or_dvd hfac).resolve_left hnot)
    have hi0 : ι i ≠ 0 := fun h => hi.ne_zero (hinj (h.trans (map_zero ι).symm))
    simp only [hb', map_mul, mul_assoc] at hb
    exact ih (fun hz => hne (by rw [hz, mul_zero])) b' (mul_left_cancel₀ hi0 hb)

theorem descend_vertical_plane_chart
    (ι : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] (ℂ[X])[X]) (hinj : Function.Injective ι)
    (A : MvPolynomial (Fin 2) ℂ) (k : ℂ[X]) (hk : 0 < k.natDegree)
    (hA : ι A = Polynomial.C k)
    (hopen : ∀ p : (ℂ[X])[X], ∃ j : ℕ, Polynomial.C (k^j) * p ∈ ι.range) :
    ∃ w : MvPolynomial (Fin 2) ℂ, IsCoordinate 2 w ∧
      ι w = Polynomial.C (Polynomial.X : ℂ[X]) ∧ A = Polynomial.aeval w k := by
  have hk0 : k ≠ 0 := by intro h; simp [h] at hk
  have hA0 : A ≠ 0 := by
    intro h
    rw [h, map_zero] at hA
    exact hk0 (Polynomial.C_injective (hA.symm.trans (map_zero Polynomial.C).symm))
  have hpow (j : ℕ) : ι (A^j) = Polynomial.C (k^j) := by rw [map_pow, hA, map_pow]
  obtain ⟨j, u, hu⟩ := hopen (Polynomial.C (Polynomial.X : ℂ[X]))
  change ι u = Polynomial.C (k^j) * Polynomial.C (Polynomial.X : ℂ[X]) at hu
  obtain ⟨w, hw⟩ := descent_lift_parameter ι hinj A k hk hA (A^j) u
    (pow_ne_zero _ hA0) (by rwa [hpow])
  obtain ⟨m, v, hv⟩ := hopen Polynomial.X
  change ι v = Polynomial.C (k^m) * Polynomial.X at hv
  have hcm : (Polynomial.C (k^m) : (ℂ[X])[X]) ≠ 0 := by simpa using pow_ne_zero m hk0
  have hv' : (ι v).natDegree = 1 := by
    rw [hv, Polynomial.natDegree_mul hcm Polynomial.X_ne_zero,
      Polynomial.natDegree_C, Polynomial.natDegree_X, zero_add]
  refine ⟨w, plane_coordinate_of_affine_lift ι hinj w hw ⟨v, hv'⟩, hw, hinj ?_⟩
  have he : ι.comp (Polynomial.aeval w) = (Polynomial.CAlgHom : ℂ[X] →ₐ[ℂ] (ℂ[X])[X]) := by
    apply Polynomial.algHom_ext
    change ι (Polynomial.aeval w Polynomial.X) = Polynomial.C Polynomial.X
    rw [Polynomial.aeval_X, hw]
  exact hA.trans (DFunLike.congr_fun he k).symm

/-- For a hypersurface `A*z+B=0`, a quotient-plane chart making `A` univariate
descends to a base-plane chart with exactly the same parameter and polynomial. -/
theorem descend_linear_modification_coefficient
    (A B : MvPolynomial (Fin 2) ℂ)
    (e : (Polynomial (MvPolynomial (Fin 2) ℂ) ⧸
      Ideal.span {Polynomial.C A * Polynomial.X + Polynomial.C B}) ≃ₐ[ℂ] (ℂ[X])[X])
    (k : ℂ[X]) (hk : 0 < k.natDegree)
    (hA : e (Ideal.Quotient.mk _ (Polynomial.C A)) = Polynomial.C k) :
    ∃ w : MvPolynomial (Fin 2) ℂ, IsCoordinate 2 w ∧
      e (Ideal.Quotient.mk _ (Polynomial.C w)) = Polynomial.C (Polynomial.X : ℂ[X]) ∧
      A = Polynomial.aeval w k := by
  classical
  let F : DescentPlane[X] := Polynomial.C A * Polynomial.X + Polynomial.C B
  let I : Ideal DescentPlane[X] := Ideal.span {F}
  let q := e.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ I)
  let ι : DescentPlane →ₐ[ℂ] (ℂ[X])[X] := q.comp Polynomial.CAlgHom
  have hiC (a : DescentPlane) : ι a = q (Polynomial.C a) := rfl
  change ι A = Polynomial.C k at hA
  have hk0 : k ≠ 0 := by intro h; simp [h] at hk
  have hA0 : A ≠ 0 := by
    intro h
    rw [h, map_zero] at hA
    exact hk0 (Polynomial.C_injective (hA.symm.trans (map_zero Polynomial.C).symm))
  have ker (p : DescentPlane[X]) : q p = 0 ↔ p ∈ I := by
    change e (Ideal.Quotient.mk I p) = 0 ↔ _
    constructor
    · intro h
      exact Ideal.Quotient.eq_zero_iff_mem.mp (e.injective (h.trans (map_zero e).symm))
    · intro h
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr h, map_zero]
  have hinj : Function.Injective ι := by
    have hc : F.coeff 1 = A := by simp [F, Polynomial.coeff_C_mul]
    have hd : 1 ≤ F.natDegree := Polynomial.le_natDegree_of_ne_zero (hc ▸ hA0 : F.coeff 1 ≠ 0)
    apply (injective_iff_map_eq_zero _).2
    intro r hr
    by_contra hr0
    have hm : Polynomial.C r ∈ I := (ker _).mp hr
    have hdvd : F ∣ Polynomial.C r := Ideal.mem_span_singleton.mp hm
    have hle := Polynomial.natDegree_le_of_dvd hdvd
      (show (Polynomial.C r : DescentPlane[X]) ≠ 0 by simpa using hr0)
    rw [Polynomial.natDegree_C] at hle
    omega
  have hqF : q F = 0 := (ker F).mpr (Ideal.subset_span (Set.mem_singleton F))
  have hX : ι (-B) = Polynomial.C k * q Polynomial.X := by
    change q (Polynomial.C A * Polynomial.X + Polynomial.C B) = 0 at hqF
    rw [map_add, map_mul] at hqF
    change ι A * q Polynomial.X + ι B = 0 at hqF
    rw [map_neg, ← hA]
    linear_combination -hqF
  have hpow (i : ℕ) : ι (A^i) = Polynomial.C (k^i) := by rw [map_pow, hA, map_pow]
  have clear (p : DescentPlane[X]) :
      ∃ (j : ℕ) (u : DescentPlane), ι u = Polynomial.C (k^j) * q p := by
    induction p using Polynomial.induction_on' with
    | add p s ip is' =>
      obtain ⟨i, u, hu⟩ := ip
      obtain ⟨j, v, hv⟩ := is'
      refine ⟨i+j, A^j*u + A^i*v, ?_⟩
      simp only [map_add, map_mul, hpow, hu, hv, pow_add] <;> ring
    | monomial n a =>
      refine ⟨n, a * (-B)^n, ?_⟩
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul ι, map_pow ι, hX,
        map_mul q, map_pow q, ← hiC, map_pow Polynomial.C, mul_pow]
      ring
  apply descend_vertical_plane_chart ι hinj A k hk hA
  intro p
  have hq : Function.Surjective q := e.surjective.comp (Ideal.Quotient.mkₐ_surjective ℂ I)
  obtain ⟨f, rfl⟩ := hq p
  obtain ⟨j, u, hu⟩ := clear f
  exact ⟨j, u, hu⟩



end Problem

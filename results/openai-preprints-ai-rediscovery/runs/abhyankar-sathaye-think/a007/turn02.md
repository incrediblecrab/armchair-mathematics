```lean
open MvPolynomial

private theorem implicit_adjoin_injective
    {B R S : Type*} [CommRing B] [Algebra ℂ B]
    [CommRing R] [IsDomain R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    (b : B →ₐ[ℂ] R) (q : R →ₐ[ℂ] S) (hb : Function.Injective (q.comp b))
    (g : R) (hg : g ≠ 0) (hqg : q g = 0) :
    Function.Injective (Polynomial.eval₂AlgHom b g (fun _ => Commute.all _ _)) := by
  let E := Polynomial.eval₂AlgHom b g (fun _ => Commute.all _ _)
  have hC (a : B) : E (Polynomial.C a) = b a := by
    simp [E, Polynomial.eval₂AlgHom_apply]
  have hX : E Polynomial.X = g := by simp [E, Polynomial.eval₂AlgHom_apply]
  have red (u : Polynomial B) : q (E u) = (q.comp b) (u.coeff 0) := calc
    q (E u) = q (E (Polynomial.X * u.divX + Polynomial.C (u.coeff 0))) :=
      congrArg (fun t => q (E t)) (Polynomial.X_mul_divX_add u).symm
    _ = _ := by simp only [map_add, map_mul, hC, hX, hqg, zero_mul, zero_add,
                            AlgHom.comp_apply]
  apply (injective_iff_map_eq_zero E).2
  intro u
  refine Polynomial.recOnHorner (M := fun t => E t = 0 → t = 0) u (fun _ => rfl) ?_ ?_
  · intro t a ht ha _ hz
    have h := red (t + Polynomial.C a)
    rw [hz, map_zero] at h
    have hh := hb (h.symm.trans (map_zero (q.comp b)).symm)
    exact (ha (by simpa [ht] using hh)).elim
  · intro t _ ih hz
    rw [map_mul, hX] at hz
    rw [ih ((mul_eq_zero.mp hz).resolve_right hg), zero_mul]

set_option maxHeartbeats 800000 in
theorem quotient_of_irreducible_implicit_equation {m : ℕ}
    (q : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ)
    (hq : Function.Surjective q) (F : MvPolynomial (Fin (m + 1)) ℂ)
    (hir : Irreducible F) (hF : q F = 0) :
    QuotientIsPolynomialRing (m + 1) F := by
  classical
  let A := MvPolynomial (Fin (m + 1)) ℂ
  let B := MvPolynomial (Fin m) ℂ
  let I : Ideal A := Ideal.span {F}
  let p := Ideal.Quotient.mkₐ ℂ I
  letI : IsDomain (A ⧸ I) := (Ideal.Quotient.isDomain_iff_prime I).mpr
    ((Ideal.span_singleton_prime hir.ne_zero).mpr hir.prime)
  have kill (g : A) (hg : g ∈ I) : q g = 0 := by
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hg
    rw [hs, map_mul, hF, zero_mul]
  let l := Ideal.Quotient.liftₐ I q kill
  have hl (g : A) : l (p g) = q g :=
    DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp I q kill) g
  have hpF : p F = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton F))
  choose v hv using fun i : Fin m => hq (X i)
  let b : B →ₐ[ℂ] A := aeval v
  have hsec : q.comp b = AlgHom.id ℂ B := by
    apply MvPolynomial.algHom_ext
    intro i
    change q (b (X i)) = X i
    rw [show b (X i) = v i from aeval_X _ _, hv]
  have hqb (a : B) : q (b a) = a := DFunLike.congr_fun hsec a
  have hb : Function.Injective (l.comp (p.comp b)) := by
    intro x y h
    change l (p (b x)) = l (p (b y)) at h
    simpa only [hl, hqb] using h
  have ker (g : A) (hg : q g = 0) : p g = 0 := by
    by_contra hpg
    let E := Polynomial.eval₂AlgHom b g (fun _ => Commute.all _ _)
    let E' := Polynomial.eval₂AlgHom (p.comp b) (p g) (fun _ => Commute.all _ _)
    have hi : Function.Injective E' :=
      implicit_adjoin_injective (p.comp b) l hb (p g) hpg (by rw [hl, hg])
    have hn (u : Polynomial B) : p (E u) = E' u := by
      change p.toRingHom (u.eval₂ b.toRingHom g) = u.eval₂ (p.comp b).toRingHom (p g)
      rw [Polynomial.hom_eval₂] <;> rfl
    have hi₁ : Function.Injective (p.comp E) := by
      intro x y he
      apply hi
      exact (hn x).symm.trans (he.trans (hn y))
    let E₂ := Polynomial.eval₂AlgHom E F (fun _ => Commute.all _ _)
    have hi₂ : Function.Injective E₂ := implicit_adjoin_injective E p hi₁ F hir.ne_zero hpF
    let e : MvPolynomial (Fin (m + 1 + 1)) ℂ ≃ₐ[ℂ] Polynomial (Polynomial B) :=
      (finSuccEquiv ℂ (m + 1)).trans (Polynomial.mapAlgEquiv (finSuccEquiv ℂ m))
    let f := E₂.comp e.toAlgHom
    have hf : Function.Injective f := hi₂.comp e.injective
    have heval : aeval (fun i => f (X i)) = f := by
      apply MvPolynomial.algHom_ext
      intro i
      exact aeval_X _ _
    have hai : AlgebraicIndependent ℂ (fun i => f (X i)) := by
      change Function.Injective (aeval (fun i => f (X i)))
      rwa [heval]
    have hle : Cardinal.mk (Fin (m + 1 + 1)) ≤ Algebra.trdeg ℂ A := by
      first | exact hai.cardinalMk_le_trdeg | exact?
    have dim : Cardinal.mk (Fin (m + 1)) = Algebra.trdeg ℂ A :=
      (IsTranscendenceBasis.mvPolynomial (Fin (m + 1)) ℂ).cardinalMk_eq_trdeg
    rw [← dim] at hle
    simp only [Cardinal.mk_fin] at hle
    have : m + 1 + 1 ≤ m + 1 := by exact_mod_cast hle
    omega
  have hinj : Function.Injective l := by
    apply (injective_iff_map_eq_zero l).2
    intro y hy
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ I y
    exact ker g ((hl g).symm.trans hy)
  have hsurj : Function.Surjective l := by
    intro y
    obtain ⟨g, rfl⟩ := hq y
    exact ⟨p g, hl g⟩
  exact ⟨AlgEquiv.ofBijective l ⟨hinj, hsurj⟩⟩

theorem quotient_of_minimal_implicit_equation {m : ℕ}
    (q : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ)
    (hq : Function.Surjective q) (F : MvPolynomial (Fin (m + 1)) ℂ)
    (hne : F ≠ 0) (hF : q F = 0)
    (hmin : ∀ g : MvPolynomial (Fin (m + 1)) ℂ,
      g ≠ 0 → q g = 0 → F.totalDegree ≤ g.totalDegree) :
    QuotientIsPolynomialRing (m + 1) F := by
  apply quotient_of_irreducible_implicit_equation q hq F _ hF
  have unit0 (g : MvPolynomial (Fin (m + 1)) ℂ) (hg : g ≠ 0)
      (hd : g.totalDegree = 0) : IsUnit g := by
    obtain ⟨a, rfl⟩ : ∃ a : ℂ, g = C a := ⟨_, totalDegree_eq_zero_iff_eq_C.mp hd⟩
    have ha : a ≠ 0 := fun e => hg (by rw [e, map_zero])
    exact (isUnit_iff_ne_zero.mpr ha).map C
  refine irreducible_iff.mpr ⟨fun hu => not_isUnit_zero (hF ▸ hu.map q), ?_⟩
  intro u v huv
  have hu : u ≠ 0 := fun e => hne (by rw [huv, e, zero_mul])
  have hv : v ≠ 0 := fun e => hne (by rw [huv, e, mul_zero])
  have hd := congrArg MvPolynomial.totalDegree huv
  rw [totalDegree_mul_of_isDomain hu hv] at hd
  rw [huv, map_mul] at hF
  rcases mul_eq_zero.mp hF with h | h
  · have := hmin u hu h
    exact Or.inr (unit0 v hv (by omega))
  · have := hmin v hv h
    exact Or.inl (unit0 u hu (by omega))
```

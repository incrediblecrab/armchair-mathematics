```lean
open MvPolynomial
open scoped Polynomial

private abbrev ExcPlane := MvPolynomial (Fin 2) ℂ
private abbrev ExcSpace := MvPolynomial (Fin 3) ℂ

private noncomputable def excParam (a b : ℂ) : ExcSpace →ₐ[ℂ] ℂ[X] :=
  aeval ![Polynomial.C a, Polynomial.C b, Polynomial.X]

private theorem excParam_X (a b : ℂ) (i : Fin 3) :
    excParam a b (X i) = (![Polynomial.C a, Polynomial.C b, Polynomial.X] : Fin 3 → ℂ[X]) i :=
  aeval_X _ _

private theorem exc_scalar_of_relation {R : Type*} [CommRing R] [IsDomain R] [Algebra ℂ R]
    (w : R) (p : ℂ[X]) (hp : p ≠ 0) (hz : Polynomial.aeval w p = 0) :
    ∃ a : ℂ, w = algebraMap ℂ R a := by
  classical
  by_contra hn
  have prod (s : Multiset ℂ) :
      Polynomial.aeval w (s.map (fun a => Polynomial.X - Polynomial.C a)).prod ≠ 0 := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub, Polynomial.aeval_X,
        Polynomial.aeval_C]
      exact mul_ne_zero (sub_ne_zero.mpr fun h => hn ⟨a, h⟩) ih
  have hc : Polynomial.aeval w (Polynomial.C p.leadingCoeff) ≠ 0 := by
    rw [Polynomial.aeval_C]
    exact ((isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp)).map
      (algebraMap ℂ R)).ne_zero
  have he := congrArg (Polynomial.aeval w) ((IsAlgClosed.splits p).eq_prod_roots)
  rw [map_mul] at he
  exact (mul_ne_zero hc (prod p.roots)) (he.symm.trans hz)

private theorem exc_not_all_scalar (E : ExcPlane) (hi : Irreducible E) :
    ¬ ∀ u : ExcPlane, ∃ c : ℂ, E ∣ u - C c := by
  intro h
  obtain ⟨a, v, hv⟩ := h (X 0)
  obtain ⟨b, w, hw⟩ := h (X 1)
  obtain ⟨e, he⟩ :=
    Problem.axis_affine_equiv (n := 1) (1 : ℂ) one_ne_zero (C a)
  have he' : e (X 0) = (X 0 : ExcPlane) - C a := by
    simpa only [map_one, one_mul, MvPolynomial.rename_C] using he
  have hir : Irreducible ((X 0 : ExcPlane) - C a) := by
    rw [← he']
    exact (MulEquiv.irreducible_iff e).mpr prime_X.irreducible
  have hu := (hir.isUnit_or_isUnit hv).resolve_left hi.not_isUnit
  let V := MvPolynomial.eval (![a, b+1] : Fin 2 → ℂ)
  have vx : V (X 0) = a := MvPolynomial.eval_X _
  have vy : V (X 1) = b + 1 := MvPolynomial.eval_X _
  have vc (d : ℂ) : V (C d) = d := by simp [V]
  have h₀ := congrArg V hv
  rw [map_sub, vx, vc, sub_self, map_mul] at h₀
  have hE := (mul_eq_zero.mp h₀.symm).resolve_right (hu.map V).ne_zero
  have h₁ := congrArg V hw
  rw [map_sub, vy, vc, map_mul, hE, zero_mul] at h₁
  exact one_ne_zero (by linear_combination h₁ : (1 : ℂ) = 0)

private theorem exc_factor_param (q : ExcSpace →ₐ[ℂ] ExcPlane) (hq : Function.Surjective q)
    (E : ExcPlane) (hi : Irreducible E) (P Q : ℂ[X]) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hx : E ∣ Polynomial.aeval (q (X 0)) P) (hy : E ∣ Polynomial.aeval (q (X 1)) Q) :
    ∃ a b : ℂ, ∃ e : (ExcPlane ⧸ Ideal.span {E}) ≃ₐ[ℂ] ℂ[X],
      ∀ p, e (Ideal.Quotient.mk _ (q p)) = excParam a b p := by
  let I := Ideal.span {E}
  let π := Ideal.Quotient.mkₐ ℂ I
  letI : IsDomain (ExcPlane ⧸ I) :=
    (Ideal.Quotient.isDomain_iff_prime _).mpr ((Ideal.span_singleton_prime hi.ne_zero).mpr hi.prime)
  have van (v : ExcPlane) (g : ℂ[X]) (hd : E ∣ Polynomial.aeval v g) :
      Polynomial.aeval (π v) g = 0 := by
    rw [Polynomial.aeval_algHom_apply π v g]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hd)
  obtain ⟨a, ha⟩ := exc_scalar_of_relation _ P hP (van _ P hx)
  obtain ⟨b, hb⟩ := exc_scalar_of_relation _ Q hQ (van _ Q hy)
  let u := π (q (X 2))
  let j : ℂ[X] →ₐ[ℂ] (ExcPlane ⧸ I) := Polynomial.aeval u
  have hj : j.comp (excParam a b) = π.comp q := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · exact (congrArg j (excParam_X a b 0)).trans ((j.commutes a).trans ha.symm)
    · exact (congrArg j (excParam_X a b 1)).trans ((j.commutes b).trans hb.symm)
    · exact (congrArg j (excParam_X a b 2)).trans (Polynomial.aeval_X u)
  have hs : Function.Surjective j := by
    intro t
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ I t
    obtain ⟨p, rfl⟩ := hq r
    exact ⟨excParam a b p, DFunLike.congr_fun hj p⟩
  have hinj : Function.Injective j := by
    apply (injective_iff_map_eq_zero j).2
    intro g hg
    by_contra hn
    obtain ⟨d, hd⟩ := exc_scalar_of_relation u g hn hg
    have sc : j = (Algebra.ofId ℂ (ExcPlane ⧸ I)).comp (Polynomial.aeval d) := by
      apply Polynomial.algHom_ext
      change Polynomial.aeval u (Polynomial.X : ℂ[X]) =
        algebraMap ℂ (ExcPlane ⧸ I) (Polynomial.aeval d (Polynomial.X : ℂ[X]))
      simpa only [Polynomial.aeval_X] using hd
    apply exc_not_all_scalar E hi
    intro v
    obtain ⟨p, hp⟩ := hs (π v)
    refine ⟨Polynomial.aeval d p, Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp ?_)⟩
    calc
      π v = j p := hp.symm
      _ = algebraMap ℂ (ExcPlane ⧸ I) (Polynomial.aeval d p) := DFunLike.congr_fun sc p
      _ = π (C (Polynomial.aeval d p)) := (π.commutes _).symm
  let e := AlgEquiv.ofBijective j ⟨hinj, hs⟩
  refine ⟨a, b, e.symm, fun p => e.symm_apply_eq.mpr ?_⟩
  exact (DFunLike.congr_fun hj p).symm

private noncomputable def excOne : ℂ[X] ≃ₐ[ℂ] MvPolynomial (Fin 1) ℂ := by
  let f : ℂ[X] →ₐ[ℂ] MvPolynomial (Fin 1) ℂ := Polynomial.aeval (X 0)
  let g : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] ℂ[X] := aeval (fun _ => Polynomial.X)
  have hf : f Polynomial.X = X 0 := Polynomial.aeval_X _
  have hg (i : Fin 1) : g (X i) = Polynomial.X := aeval_X _ _
  apply AlgEquiv.ofAlgHom f g
  · apply MvPolynomial.algHom_ext
    intro i
    change f (g (X i)) = X i
    rw [hg, hf, Subsingleton.elim (α := Fin 1) 0 i]
  · apply Polynomial.algHom_ext
    change g (f Polynomial.X) = Polynomial.X
    rw [hf, hg]

private theorem exc_ker {E : ExcPlane} (e : (ExcPlane ⧸ Ideal.span {E}) ≃ₐ[ℂ] ℂ[X])
    (v w : ExcPlane) :
    E ∣ v - w ↔ e (Ideal.Quotient.mk _ v) = e (Ideal.Quotient.mk _ w) := by
  rw [e.injective.eq_iff, Ideal.Quotient.eq, Ideal.mem_span_singleton]

theorem exceptional_divisors_single_pencil
    (q : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ)
    (hq : Function.Surjective q)
    (G : MvPolynomial (Fin 2) ℂ) (hn : G ≠ 0) (hnu : ¬ IsUnit G)
    (P Q : ℂ[X]) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hx : G ∣ Polynomial.aeval (q (X 0)) P)
    (hy : G ∣ Polynomial.aeval (q (X 1)) Q) :
    ∃ D : MvPolynomial (Fin 2) ℂ, Irreducible D ∧ D ∣ G ∧ QuotientIsPolynomialRing 2 D ∧
      ∀ v, v ∣ G → ∃ p : ℂ[X], v = Polynomial.aeval D p := by
  classical
  have pick : ∀ s : ExcPlane, s ≠ 0 → ¬ IsUnit s → ∃ D, Irreducible D ∧ D ∣ s := by
    intro s
    induction s using WfDvdMonoid.induction_on_irreducible with
    | zero => intro h; exact (h rfl).elim
    | unit s hs => intro _ h; exact (h hs).elim
    | mul s i hs hi ih => intro _ _; exact ⟨i, hi, dvd_mul_right _ _⟩
  obtain ⟨D, hiD, hdD⟩ := pick G hn hnu
  obtain ⟨a, b, eD, hD⟩ := exc_factor_param q hq D hiD P Q hP hQ (hdD.trans hx) (hdD.trans hy)
  have hpoly : QuotientIsPolynomialRing 2 D := ⟨eD.trans excOne⟩
  let fD := eD.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ (Ideal.span {D}))
  have hzD : fD D = 0 := by
    change eD (Ideal.Quotient.mk _ D) = 0
    rw [show Ideal.Quotient.mk (Ideal.span {D}) D = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton D)), map_zero]
  have hC (d : ℂ) : Polynomial.aeval D (Polynomial.C d) = C d :=
    (Polynomial.aeval D).commutes d
  have factor (E : ExcPlane) (hiE : Irreducible E) (hdE : E ∣ G) :
      ∃ p : ℂ[X], E = Polynomial.aeval D p := by
    obtain ⟨a', b', eE, hE⟩ :=
      exc_factor_param q hq E hiE P Q hP hQ (hdE.trans hx) (hdE.trans hy)
    let fE := eE.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ (Ideal.span {E}))
    have sep {d d' : ℂ} (hne : d' ≠ d) (w : ExcPlane)
        (hw : fD w = Polynomial.C d) (hw' : fE w = Polynomial.C d') : IsUnit (fE D) := by
      have hd := (exc_ker eD w (C d)).mpr (hw.trans (fD.commutes d).symm)
      have hh := map_dvd fE hd
      rw [map_sub, hw', show fE (C d) = Polynomial.C d from fE.commutes d, ← map_sub] at hh
      exact isUnit_of_dvd_unit hh ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)).map Polynomial.C)
    have scalar : ∃ c : ℂ, fE D = Polynomial.C c := by
      by_cases heq : a' = a ∧ b' = b
      · obtain ⟨ha, hb⟩ := heq
        subst a'
        subst b'
        obtain ⟨w, hw⟩ := hq D
        refine ⟨0, ?_⟩
        calc
          fE D = excParam a b w := (congrArg fE hw).symm.trans (hE w)
          _ = fD D := (hD w).symm.trans (congrArg fD hw)
          _ = Polynomial.C 0 := hzD.trans (map_zero Polynomial.C).symm
      · have hu : IsUnit (fE D) := by
          by_cases ha : a' = a
          · exact sep (fun hb => heq ⟨ha, hb⟩) (q (X 1))
              ((hD _).trans (excParam_X a b 1)) ((hE _).trans (excParam_X a' b' 1))
          · exact sep ha (q (X 0))
              ((hD _).trans (excParam_X a b 0)) ((hE _).trans (excParam_X a' b' 0))
        obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp hu
        exact ⟨c, hc.symm⟩
    obtain ⟨c, hc⟩ := scalar
    obtain ⟨u, hu⟩ := (exc_ker eE D (C c)).mpr (hc.trans (fE.commutes c).symm)
    have hir := Problem.allFibers_irreducible (by decide : 1 ≤ 2) hpoly c
    have hunit := (hir.isUnit_or_isUnit hu).resolve_left hiE.not_isUnit
    obtain ⟨hd, hdeg⟩ := isUnit_iff_totalDegree_of_isReduced.mp hunit
    let d := u.coeff 0
    have hud : u = C d := totalDegree_eq_zero_iff_eq_C.mp hdeg
    have hd' : d ≠ 0 := isUnit_iff_ne_zero.mp hd
    refine ⟨Polynomial.C d⁻¹ * (Polynomial.X - Polynomial.C c), ?_⟩
    simp only [map_mul, map_sub, Polynomial.aeval_X, hC]
    rw [hu, hud, mul_left_comm (C d⁻¹) E, ← map_mul, inv_mul_cancel₀ hd', map_one, mul_one]
  refine ⟨D, hiD, hdD, hpoly, ?_⟩
  intro v
  induction v using WfDvdMonoid.induction_on_irreducible with
  | zero => intro _; exact ⟨0, (map_zero (Polynomial.aeval D)).symm⟩
  | unit v hv =>
    intro _
    have h := totalDegree_eq_zero_iff_eq_C.mp (isUnit_iff_totalDegree_of_isReduced.mp hv).2
    exact ⟨Polynomial.C _, h.trans (hC _).symm⟩
  | mul v i hv hi ih =>
    intro h
    obtain ⟨p, hp⟩ := factor i hi ((dvd_mul_right i v).trans h)
    obtain ⟨r, hr⟩ := ih ((dvd_mul_left v i).trans h)
    exact ⟨p*r, by rw [map_mul, ← hp, ← hr]⟩
```

```lean
open MvPolynomial

private abbrev SqAmbient := MvPolynomial (Fin 3) ℂ
private abbrev SqPlane := MvPolynomial (Fin 2) ℂ

private theorem sq_descend {S : Type*} [CommRing S] [Algebra ℂ S]
    {F : SqAmbient}
    (e : (SqAmbient ⧸ Ideal.span {F}) ≃ₐ[ℂ] SqPlane)
    (p : SqAmbient →ₐ[ℂ] S) (hp : p F = 0) :
    ∃ l : SqPlane →ₐ[ℂ] S, ∀ t, l (e (Ideal.Quotient.mk _ t)) = p t := by
  have kills (t : SqAmbient) (h : t ∈ Ideal.span {F}) : p t = 0 := by
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp h
    rw [hv, map_mul, hp, zero_mul]
  let L := Ideal.Quotient.liftₐ (Ideal.span {F}) p kills
  refine ⟨L.comp e.symm.toAlgHom, fun t => ?_⟩
  change L (e.symm (e (Ideal.Quotient.mk _ t))) = p t
  rw [AlgEquiv.symm_apply_apply]
  exact DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp _ p kills) t

-- The two lines of the plane section x=0 yield an obstruction for the
-- smooth quadric whose conic at infinity is irreducible.
theorem smooth_quadric_conic_not_polynomial :
    ¬ QuotientIsPolynomialRing 3
      (X 0 * X 1 - X 2 * (X 2 - 1) : SqAmbient) := by
  classical
  let x : SqAmbient := X 0
  let y : SqAmbient := X 1
  let z : SqAmbient := X 2
  let F := x*y-z*(z-1)
  change ¬ QuotientIsPolynomialRing 3 F
  rintro ⟨e⟩
  let q := e.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ (Ideal.span {F}))
  have hqs : Function.Surjective q :=
    e.surjective.comp (Ideal.Quotient.mkₐ_surjective ℂ _)
  have hF : q F = 0 := by
    change e (Ideal.Quotient.mk _ F) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton F)), map_zero]
  have rel : q x * q y = q z * (q z - 1) := by
    simpa only [F, map_sub, map_mul, map_one, sub_eq_zero] using hF
  let s : SqPlane := X 0
  let t : SqPlane := X 1
  let A : SqAmbient →ₐ[ℂ] SqPlane := aeval ![s, t*(s*t-1), s*t]
  have ax : A x = s := aeval_X _ _
  have ay : A y = t*(s*t-1) := aeval_X _ _
  have az : A z = s*t := aeval_X _ _
  have af : A F = 0 := by
    simp only [F, map_sub, map_mul, map_one, ax, ay, az]
    ring
  obtain ⟨u, hu⟩ := sq_descend e A af
  change ∀ r, u (q r) = A r at hu
  let K := FractionRing SqPlane
  letI : Algebra ℂ K := ((algebraMap SqPlane K).comp (algebraMap ℂ SqPlane)).toAlgebra
  let j : SqPlane →ₐ[ℂ] K :=
    { (algebraMap SqPlane K) with commutes' := fun _ => rfl }
  have hj : Function.Injective j := IsFractionRing.injective SqPlane K
  have hn : q x ≠ 0 := by
    intro hz
    have H := (hu x).trans ax
    rw [hz, map_zero] at H
    exact (X_ne_zero (R := ℂ) (0 : Fin 2)) H.symm
  have hn' : j (q x) ≠ 0 := fun h => hn (hj (h.trans (map_zero j).symm))
  let v : SqPlane →ₐ[ℂ] K := aeval ![j (q x), j (q z) / j (q x)]
  have vs : v s = j (q x) := aeval_X _ _
  have vt : v t = j (q z) / j (q x) := aeval_X _ _
  have cancel : j (q x) * (j (q z) / j (q x)) = j (q z) := by field_simp
  have jr : j (q x) * j (q y) = j (q z) * (j (q z) - 1) := by
    simpa only [map_mul, map_sub, map_one] using congrArg j rel
  have back : v.comp A = j.comp q := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change v (A x) = j (q x)
      rw [ax, vs]
    · change v (A y) = j (q y)
      rw [ay, map_mul, map_sub, map_mul, map_one, vs, vt, cancel]
      apply mul_left_cancel₀ hn'
      rw [← mul_assoc, cancel, jr]
    · change v (A z) = j (q z)
      rw [az, map_mul, vs, vt, cancel]
  have vu (b : SqPlane) : v (u b) = j b := by
    obtain ⟨r, rfl⟩ := hqs b
    rw [hu]
    exact DFunLike.congr_fun back r
  have inj : Function.Injective u := fun a b h =>
    hj ((vu a).symm.trans ((congrArg v h).trans (vu b)))
  have reflect {b : SqPlane} (h : IsUnit (u b)) : IsUnit b := by
    obtain ⟨ha, hd⟩ := isUnit_iff_totalDegree_of_isReduced.mp h
    let a := (u b).coeff 0
    have hC : u b = C a := totalDegree_eq_zero_iff_eq_C.mp hd
    have hb : b = C a := inj (hC.trans (u.commutes a).symm)
    rw [hb]
    exact ha.map C
  have hi : Irreducible (u (q x)) := by
    rw [hu, ax]
    exact prime_X.irreducible
  have hir : Irreducible (q x) := by
    refine irreducible_iff.mpr ⟨fun h => hi.not_isUnit (h.map u), ?_⟩
    intro a b hab
    have h : u (q x) = u a * u b := by rw [hab, map_mul]
    exact (hi.isUnit_or_isUnit h).imp reflect reflect
  have nodvd (c : ℂ) (hc : c*(c-1) = 0) (r : SqAmbient)
      (hr : (aeval (![0,0,c] : Fin 3 → ℂ)) r ≠ 0) : ¬ q x ∣ q r := by
    let pt : SqAmbient →ₐ[ℂ] ℂ := aeval ![0,0,c]
    have px : pt x = 0 := aeval_X _ _
    have py : pt y = 0 := aeval_X _ _
    have pz : pt z = c := aeval_X _ _
    have pf : pt F = 0 := by
      simp only [F, map_sub, map_mul, map_one, px, py, pz, hc, zero_mul, sub_zero]
    obtain ⟨ev, he⟩ := sq_descend e pt pf
    change ∀ r, ev (q r) = pt r at he
    rintro ⟨d, hd⟩
    apply hr
    change pt r = 0
    rw [← he, hd, map_mul, he, px, zero_mul]
  have hdvd : q x ∣ q z * (q z - 1) := ⟨q y, rel.symm⟩
  rcases hir.prime.dvd_or_dvd hdvd with hz | hz
  · exact nodvd 1 (by norm_num) z (by
      change (1 : ℂ) ≠ 0
      norm_num) hz
  · apply nodvd 0 (by norm_num) (z-1) (by
      rw [map_sub, map_one]
      change (0 : ℂ) - 1 ≠ 0
      norm_num)
    simpa only [map_sub, map_one] using hz
```

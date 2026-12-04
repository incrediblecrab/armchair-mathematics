```lean
open MvPolynomial
open scoped Polynomial

private theorem modification_base_prime {m : ℕ}
    (k : ℂ[X]) (hk : k ≠ 0) (p : (ℂ[X])[X])
    (q : ((ℂ[X])[X])[X] →ₐ[ℂ] MvPolynomial (Fin m) ℂ)
    (hq : Function.Surjective q)
    (hker : RingHom.ker q = Ideal.span
      {Polynomial.C (Polynomial.C k) * Polynomial.X + Polynomial.C p})
    {g : ℂ[X]} (hg : Irreducible g) :
    Prime (q (Polynomial.C (Polynomial.C g))) := by
  classical
  let L := (ℂ[X])[X]
  let A := MvPolynomial (Fin m) ℂ
  let G : L[X] := Polynomial.C (Polynomial.C k) * Polynomial.X + Polynomial.C p
  let s : L →ₐ[ℂ] A := q.comp Polynomial.CAlgHom
  let b : ℂ[X] →ₐ[ℂ] A := s.comp Polynomial.CAlgHom
  have hG : q G = 0 := by
    change G ∈ RingHom.ker q
    rw [hker]
    exact Ideal.subset_span (Set.mem_singleton _)
  have rel : b k * q Polynomial.X = s (-p) := by
    change q (Polynomial.C (Polynomial.C k) * Polynomial.X + Polynomial.C p) = 0 at hG
    rw [map_add, map_mul] at hG
    change b k * q Polynomial.X + s p = 0 at hG
    rw [map_neg]
    linear_combination hG
  have gpos : 0 < G.natDegree := by
    by_contra hn
    have he := Polynomial.eq_C_of_natDegree_eq_zero (p := G) (Nat.eq_zero_of_not_pos hn)
    have h := congrArg (fun z : L[X] => z.coeff 1) he
    simpa [G, Polynomial.coeff_mul_X, hk] using h
  have injS : Function.Injective s := by
    intro v w h
    by_contra hn
    have hv : Polynomial.C (v - w) ≠ (0 : L[X]) := by simpa using sub_ne_zero.mpr hn
    have hm : Polynomial.C (v - w) ∈ RingHom.ker q := by
      change s (v - w) = 0
      rw [map_sub, h, sub_self]
    rw [hker] at hm
    have ht := Polynomial.natDegree_le_of_dvd (Ideal.mem_span_singleton.mp hm) hv
    change G.natDegree ≤ (Polynomial.C (v - w)).natDegree at ht
    rw [Polynomial.natDegree_C] at ht
    omega
  have injB : Function.Injective b := fun _ _ h => Polynomial.C_injective (injS h)
  have reflectUnit (v : ℂ[X]) (h : IsUnit (b v)) : IsUnit v := by
    obtain ⟨hc, hd⟩ := isUnit_iff_totalDegree_of_isReduced.mp h
    let a := (b v).coeff 0
    have he : b v = C a := totalDegree_eq_zero_iff_eq_C.mp hd
    have hc' : b (Polynomial.C a) = C a := b.commutes a
    rw [injB (he.trans hc'.symm)]
    exact hc.map Polynomial.C

  -- A rational function of the base variable regular in A is already polynomial.
  let Sat (v : ℂ[X]) := ∀ (f : ℂ[X]) (z : A), b v * z = b f → ∃ t, b t = z
  have satMul {u v : ℂ[X]} (hu : Sat u) (hv : Sat v) : Sat (u * v) := by
    intro f z h
    obtain ⟨t, ht⟩ := hu f (b v * z) (by rwa [← mul_assoc, ← map_mul])
    exact hv t z ht.symm
  have satUnit {v : ℂ[X]} (hv : IsUnit v) : Sat v := by
    obtain ⟨u, rfl⟩ := hv
    intro f z h
    refine ⟨(↑u⁻¹ : ℂ[X]) * f, ?_⟩
    rw [map_mul, ← h, ← mul_assoc, ← map_mul]
    simp
  have satRoot (a : ℂ) : Sat (Polynomial.X - Polynomial.C a) := by
    let l : ℂ[X] := Polynomial.X - Polynomial.C a
    change Sat l
    intro f z hz
    have hd : l ∣ f - Polynomial.C (f.eval a) :=
      Polynomial.dvd_iff_isRoot.mpr (by simp [Polynomial.IsRoot.def])
    obtain ⟨v, hv⟩ := hd
    have H := congrArg b hv
    rw [map_sub, map_mul, ← hz] at H
    have he : b (Polynomial.C (f.eval a)) = b l * (z - b v) := by
      linear_combination -H
    have hzero : f.eval a = 0 := by
      by_contra hn
      have hu : IsUnit (b (Polynomial.C (f.eval a))) :=
        ((isUnit_iff_ne_zero.mpr hn).map Polynomial.C).map b
      exact Polynomial.not_isUnit_X_sub_C a
        (reflectUnit l (isUnit_of_dvd_unit ⟨_, he⟩ hu))
    simp only [hzero, map_zero, sub_zero] at hv
    have hne : b l ≠ 0 := fun h =>
      Polynomial.X_sub_C_ne_zero a (injB (h.trans (map_zero b).symm))
    refine ⟨v, mul_left_cancel₀ hne ?_⟩
    rw [← map_mul, ← hv, hz]
  have sat (d : ℂ[X]) (hd : d ≠ 0) : Sat d := by
    have prod (T : Multiset ℂ) :
        Sat (T.map (fun a => Polynomial.X - Polynomial.C a)).prod := by
      induction T using Multiset.induction_on with
      | empty => simpa using satUnit (isUnit_one : IsUnit (1 : ℂ[X]))
      | cons a T ih =>
        rw [Multiset.map_cons, Multiset.prod_cons]
        exact satMul (satRoot a) ih
    rw [(IsAlgClosed.splits d).eq_prod_roots]
    exact satMul (satUnit ((isUnit_iff_ne_zero.mpr
      (Polynomial.leadingCoeff_ne_zero.mpr hd)).map Polynomial.C)) (prod _)

  -- Inverting k eliminates the last variable; keep its denominator explicit.
  have clearDen (z : A) : ∃ d : ℂ[X], d ≠ 0 ∧ ∃ f : L, b d * z = s f := by
    obtain ⟨v, rfl⟩ := hq z
    refine Polynomial.recOnHorner
      (M := fun v => ∃ d : ℂ[X], d ≠ 0 ∧ ∃ f : L, b d * q v = s f) v ?_ ?_ ?_
    · exact ⟨1, one_ne_zero, 0, by simp⟩
    · intro t a _ _ ih
      obtain ⟨d, hd, f, hf⟩ := ih
      refine ⟨d, hd, f + Polynomial.C d * a, ?_⟩
      simp only [map_add, mul_add, hf, map_mul]
      rfl
    · intro t _ ih
      obtain ⟨d, hd, f, hf⟩ := ih
      refine ⟨d * k, mul_ne_zero hd hk, f * (-p), ?_⟩
      calc
        b (d * k) * q (t * Polynomial.X) =
            (b d * q t) * (b k * q Polynomial.X) := by rw [map_mul, map_mul]; ring
        _ = s (f * (-p)) := by rw [hf, rel, map_mul]
  have factor (u v : A) (h : b g = u * v) : ∃ t, b t = u := by
    obtain ⟨d, hd, f, hf⟩ := clearDen u
    obtain ⟨j, hj, w, hw⟩ := clearDen v
    have key : f * w = Polynomial.C (d * j * g) := by
      apply injS
      change s (f * w) = b (d * j * g)
      calc
        s (f * w) = (b d * u) * (b j * v) := by rw [map_mul, hf, hw]
        _ = (b d * b j) * (u * v) := by ring
        _ = b (d * j * g) := by simp only [map_mul, h]
    have hn : Polynomial.C (d * j * g) ≠ (0 : L) := by
      simpa using mul_ne_zero (mul_ne_zero hd hj) hg.ne_zero
    have hle := Polynomial.natDegree_le_of_dvd
      (show f ∣ Polynomial.C (d * j * g) from ⟨w, key.symm⟩) hn
    rw [Polynomial.natDegree_C] at hle
    have he := Polynomial.eq_C_of_natDegree_eq_zero (p := f) (Nat.eq_zero_of_le_zero hle)
    exact sat d hd (f.coeff 0) u (hf.trans (congrArg s he))
  change Prime (b g)
  apply Irreducible.prime
  refine irreducible_iff.mpr ⟨fun hu => hg.not_isUnit (reflectUnit g hu), ?_⟩
  intro u v h
  obtain ⟨u', hu⟩ := factor u v h
  obtain ⟨v', hv⟩ := factor v u (h.trans (mul_comm _ _))
  have he : g = u' * v' := injB (by rw [map_mul, hu, hv, h])
  rcases hg.isUnit_or_isUnit he with H | H
  · exact Or.inl (hu ▸ H.map b)
  · exact Or.inr (hv ▸ H.map b)

private theorem modification_linear_fibers
    (k : ℂ[X]) (hk : k ≠ 0) (p : (ℂ[X])[X])
    (q : ((ℂ[X])[X])[X] →ₐ[ℂ] MvPolynomial (Fin 2) ℂ)
    (hq : Function.Surjective q)
    (hker : RingHom.ker q = Ideal.span
      {Polynomial.C (Polynomial.C k) * Polynomial.X + Polynomial.C p})
    (a : ℂ) (ha : k.IsRoot a) :
    ∃ b c : ℂ, b ≠ 0 ∧
      p.map (Polynomial.evalRingHom a) = Polynomial.C b * Polynomial.X + Polynomial.C c := by
  classical
  let L := (ℂ[X])[X]
  let A := MvPolynomial (Fin 2) ℂ
  let G : L[X] := Polynomial.C (Polynomial.C k) * Polynomial.X + Polynomial.C p
  let s : L →ₐ[ℂ] A := q.comp Polynomial.CAlgHom
  let b : ℂ[X] →ₐ[ℂ] A := s.comp Polynomial.CAlgHom
  let l : ℂ[X] := Polynomial.X - Polynomial.C a
  have linIrr (z : ℂ) : Irreducible (Polynomial.X - Polynomial.C z) := by
    first | exact Polynomial.irreducible_X_sub_C z
          | exact (Polynomial.prime_X_sub_C z).irreducible
          | exact?
  have hp : Prime (b l) := modification_base_prime k hk p q hq hker (linIrr a)
  let res := Polynomial.mapRingHom (Polynomial.evalRingHom a)
  let liftP := Polynomial.mapRingHom (Polynomial.C : ℂ →+* ℂ[X])
  let t := s.toRingHom.comp liftP
  let P := res p
  have rl (v : ℂ[X]) : res (liftP v) = v := by
    apply Polynomial.ext
    intro i
    change ((v.map Polynomial.C).map (Polynomial.evalRingHom a)).coeff i = _
    simp [Polynomial.coeff_map]
  have divRed (v : L) (hv : res v = 0) : Polynomial.C l ∣ v := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    apply Polynomial.dvd_iff_isRoot.mpr
    change v.map (Polynomial.evalRingHom a) = 0 at hv
    simpa only [Polynomial.coeff_map, Polynomial.coeff_zero] using
      congrArg (fun z : ℂ[X] => z.coeff i) hv
  have lk : l ∣ k := Polynomial.dvd_iff_isRoot.mpr ha
  have qG : q G = 0 := by
    change G ∈ RingHom.ker q
    rw [hker]
    exact Ideal.subset_span (Set.mem_singleton _)
  have Gn : G ≠ 0 := by
    intro he
    have h := congrArg (fun z : L[X] => z.coeff 1) he
    simpa [G, Polynomial.coeff_mul_X, hk] using h
  have Pn : P ≠ 0 := by
    intro hz
    obtain ⟨r, hr⟩ := divRed p hz
    obtain ⟨j, hj⟩ := lk
    let H : L[X] := Polynomial.C (Polynomial.C j) * Polynomial.X + Polynomial.C r
    have hG : G = Polynomial.C (Polynomial.C l) * H := by
      simp only [G, H, hj, hr, map_mul]
      ring
    have h := qG
    rw [hG, map_mul] at h
    have hm : H ∈ RingHom.ker q := (mul_eq_zero.mp h).resolve_left hp.ne_zero
    rw [hker] at hm
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hm
    change H = G * v at hv
    have he : G * 1 = G * (Polynomial.C (Polynomial.C l) * v) := calc
      G * 1 = G := mul_one _
      _ = Polynomial.C (Polynomial.C l) * H := hG
      _ = _ := by rw [hv]; ring
    have hu : IsUnit (Polynomial.C (Polynomial.C l) : L[X]) :=
      isUnit_of_dvd_unit ⟨_, mul_left_cancel₀ Gn he⟩ isUnit_one
    exact hp.irreducible.not_isUnit (hu.map q)
  have lower (v : ℂ[X]) (h : b l ∣ t v) : P ∣ v := by
    obtain ⟨z, hz⟩ := h
    obtain ⟨u, rfl⟩ := hq z
    have hm : Polynomial.C (liftP v) - Polynomial.C (Polynomial.C l) * u ∈ RingHom.ker q := by
      change q (_ - _ * u) = 0
      rw [map_sub, map_mul, sub_eq_zero]
      exact hz
    rw [hker] at hm
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hm
    change _ = G * w at hw
    have H := congrArg (fun f : L[X] => res (f.eval 0)) hw
    have hrl : res (Polynomial.C l) = 0 := by
      change (Polynomial.C l).map (Polynomial.evalRingHom a) = 0
      simp [l]
    have hG0 : G.eval 0 = p := by simp [G]
    refine ⟨res (w.eval 0), ?_⟩
    simpa only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hG0,
      map_sub, map_mul, rl, hrl, zero_mul, sub_zero, P] using H
  have hpt : b l ∣ t P := by
    have hd : b l ∣ s p := by
      obtain ⟨j, hj⟩ := lk
      refine ⟨-(b j * q Polynomial.X), ?_⟩
      have H := qG
      change q (Polynomial.C (Polynomial.C k) * Polynomial.X + Polynomial.C p) = 0 at H
      rw [map_add, map_mul] at H
      change b k * q Polynomial.X + s p = 0 at H
      rw [hj, map_mul] at H
      linear_combination H
    have hv := divRed (p - liftP P) (by simp only [map_sub, rl, P, sub_self])
    have hds := map_dvd s hv
    change b l ∣ s (p - liftP P) at hds
    rw [map_sub] at hds
    change b l ∣ s (liftP P)
    convert dvd_sub hd hds using 1 <;> ring
  have hnu : ¬ IsUnit P := fun hu =>
    hp.irreducible.not_isUnit (isUnit_of_dvd_unit hpt (hu.map t))
  have hprod : b l ∣ t (P.roots.map (fun z => Polynomial.X - Polynomial.C z)).prod := by
    have H := hpt
    rw [(IsAlgClosed.splits P).eq_prod_roots, map_mul] at H
    have hu : IsUnit (Polynomial.C P.leadingCoeff : ℂ[X]) :=
      (isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr Pn)).map Polynomial.C
    exact (hp.dvd_or_dvd H).resolve_left
      (fun h => hp.irreducible.not_isUnit (isUnit_of_dvd_unit h (hu.map t)))
  have findFactor (T : Multiset ℂ) :
      b l ∣ t (T.map (fun z => Polynomial.X - Polynomial.C z)).prod →
      ∃ z : ℂ, b l ∣ t (Polynomial.X - Polynomial.C z) := by
    induction T using Multiset.induction_on with
    | empty =>
      intro H
      have H' : b l ∣ 1 := by simpa using H
      exact (hp.irreducible.not_isUnit (isUnit_of_dvd_unit H' isUnit_one)).elim
    | cons z T ih =>
      intro H
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul] at H
      rcases hp.dvd_or_dvd H with h | h
      · exact ⟨z, h⟩
      · exact ih h
  obtain ⟨z, hz⟩ := findFactor _ hprod
  obtain ⟨w, hw⟩ := lower _ hz
  have hu := ((linIrr z).isUnit_or_isUnit hw).resolve_left hnu
  obtain ⟨v, hv, he⟩ := Polynomial.isUnit_iff.mp hu
  rw [← he] at hw
  have hv0 : v ≠ 0 := isUnit_iff_ne_zero.mp hv
  refine ⟨v⁻¹, -(v⁻¹ * z), inv_ne_zero hv0, ?_⟩
  change P = _
  calc
    P = Polynomial.C v⁻¹ * (P * Polynomial.C v) := by
      rw [mul_left_comm, ← map_mul, inv_mul_cancel₀ hv0, map_one, mul_one]
    _ = _ := by rw [← hw, map_neg, map_mul]; ring

theorem isCoordinate_univariate_linear_modification
    (k : ℂ[X]) (hk : k ≠ 0) (p : (ℂ[X])[X])
    (hF : QuotientIsPolynomialRing 3
      (Problem.planeCoeffHom k * X 2 + p.eval₂ Problem.planeCoeffHom (X 1))) :
    IsCoordinate 3
      (Problem.planeCoeffHom k * X 2 + p.eval₂ Problem.planeCoeffHom (X 1)) := by
  classical
  let R := MvPolynomial (Fin 3) ℂ
  let L := (ℂ[X])[X]
  let a := Polynomial.aeval (X 0 : R)
  let d := Polynomial.eval₂AlgHom a (X 1 : R) (fun _ => Commute.all _ _)
  let t := Polynomial.eval₂AlgHom d (X 2 : R) (fun _ => Commute.all _ _)
  let i : R →ₐ[ℂ] L[X] :=
    aeval ![Polynomial.C (Polynomial.C Polynomial.X), Polynomial.C Polynomial.X, Polynomial.X]
  have i0 : i (X 0) = Polynomial.C (Polynomial.C Polynomial.X) := aeval_X _ _
  have i1 : i (X 1) = Polynomial.C Polynomial.X := aeval_X _ _
  have i2 : i (X 2) = Polynomial.X := aeval_X _ _
  have aX : a Polynomial.X = X 0 := by simp [a]
  have dC (v : ℂ[X]) : d (Polynomial.C v) = a v := by
    simp [d, Polynomial.eval₂AlgHom_apply]
  have dX : d Polynomial.X = X 1 := by simp [d, Polynomial.eval₂AlgHom_apply]
  have tC (v : L) : t (Polynomial.C v) = d v := by simp [t, Polynomial.eval₂AlgHom_apply]
  have tX : t Polynomial.X = X 2 := by simp [t, Polynomial.eval₂AlgHom_apply]
  have ti : t.comp i = AlgHom.id ℂ R := by
    apply MvPolynomial.algHom_ext
    intro j
    change t (i (X j)) = X j
    fin_cases j
    · rw [i0, tC, dC, aX]
    · rw [i1, tC, dX]
    · rw [i2, tX]
  have base : i.comp a =
      (Polynomial.CAlgHom : L →ₐ[ℂ] L[X]).comp
        (Polynomial.CAlgHom : ℂ[X] →ₐ[ℂ] L) := by
    apply Polynomial.algHom_ext
    change i (a Polynomial.X) = Polynomial.C (Polynomial.C Polynomial.X)
    rw [aX, i0]
  have ib (v : ℂ[X]) : i (a v) = Polynomial.C (Polynomial.C v) :=
    DFunLike.congr_fun base v
  have plane (v : L) : i (d v) = Polynomial.C v := by
    refine Polynomial.recOnHorner (M := fun z => i (d z) = Polynomial.C z) v ?_ ?_ ?_
    · simp
    · intro z c _ _ h
      simp only [map_add, dC, ib, h]
    · intro z _ h
      simp only [map_mul, dX, i1, h]
  have it (v : L[X]) : i (t v) = v := by
    refine Polynomial.recOnHorner (M := fun z => i (t z) = z) v ?_ ?_ ?_
    · simp
    · intro z c _ _ h
      simp only [map_add, tC, plane, h]
    · intro z _ h
      simp only [map_mul, tX, i2, h]
  let F : R := Problem.planeCoeffHom k * X 2 + p.eval₂ Problem.planeCoeffHom (X 1)
  let G : L[X] := Polynomial.C (Polynomial.C k) * Polynomial.X + Polynomial.C p
  have tG : t G = F := by
    change t (Polynomial.C (Polynomial.C k) * Polynomial.X + Polynomial.C p) = F
    rw [map_add, map_mul, tC, tX, tC, dC]
    rfl
  have iF : i F = G := tG ▸ it G
  obtain ⟨e⟩ := hF
  let π := e.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ (Ideal.span {F}))
  let q := π.comp t
  have hπ : Function.Surjective π := e.surjective.comp Ideal.Quotient.mk_surjective
  have hq : Function.Surjective q := hπ.comp (fun z => ⟨i z, DFunLike.congr_fun ti z⟩)
  have ker : RingHom.ker q = Ideal.span {G} := by
    ext z
    change e (Ideal.Quotient.mk (Ideal.span {F}) (t z)) = 0 ↔ z ∈ Ideal.span {G}
    have he : e (Ideal.Quotient.mk (Ideal.span {F}) (t z)) = 0 ↔ t z ∈ Ideal.span {F} :=
      ⟨fun h => Ideal.Quotient.eq_zero_iff_mem.mp (e.injective (h.trans (map_zero e).symm)),
       fun h => (congrArg e (Ideal.Quotient.eq_zero_iff_mem.mpr h)).trans (map_zero e)⟩
    rw [he, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
    constructor
    · intro h
      simpa only [iF, it] using map_dvd i h
    · intro h
      simpa only [tG] using map_dvd t h
  obtain ⟨v, hv, hv'⟩ := Problem.inverse_mod_of_linear_fibers k hk p
    (modification_linear_fibers k hk p q hq ker)
  exact Problem.coordinate_of_inverse_mod k hk p v hv hv'
```

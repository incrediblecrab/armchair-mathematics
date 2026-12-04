```lean
open MvPolynomial
open scoped Polynomial

set_option maxHeartbeats 800000 in
theorem isCoordinate_of_dense_vertical_curves {m : ℕ}
    (F : MvPolynomial (Fin (m + 1)) ℂ)
    (e : (MvPolynomial (Fin (m + 1)) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ]
      MvPolynomial (Fin m) ℂ)
    (b : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin (m + 1)) ℂ)
    (hsec : ∀ s, e (Ideal.Quotient.mk (Ideal.span {F}) (b s)) = s)
    (hdense : ∀ u : MvPolynomial (Fin m) ℂ, u ≠ 0 →
      ∃ (v : Fin m → ℂ) (c : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] ℂ[X]),
        eval v u ≠ 0 ∧ (∀ s, c (b s) = Polynomial.C (eval v s)) ∧
          0 < (c F).natDegree) :
    IsCoordinate (m + 1) F := by
  classical
  let B := MvPolynomial (Fin m) ℂ
  let R := MvPolynomial (Fin (m + 1)) ℂ
  let E := Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _)
  have eC (s : B) : E (Polynomial.C s) = b s := by
    simp [E, Polynomial.eval₂AlgHom_apply]
  have eX : E Polynomial.X = F := by simp [E, Polynomial.eval₂AlgHom_apply]

  have multiple (x : R) (hx : x ≠ 0) : ∃ p : B[X], p ≠ 0 ∧ x ∣ E p := by
    by_contra hn
    have kill (p : B[X]) (hp : x ∣ E p) : p = 0 := by
      by_contra h
      exact hn ⟨p, h, hp⟩
    let J := Polynomial.eval₂AlgHom E x (fun _ => Commute.all _ _)
    have jC (p : B[X]) : J (Polynomial.C p) = E p := by
      simp [J, Polynomial.eval₂AlgHom_apply]
    have jX : J Polynomial.X = x := by simp [J, Polynomial.eval₂AlgHom_apply]
    have vanish (p : (B[X])[X]) (hp : J p = 0) : p.coeff 0 = 0 := by
      apply kill
      refine ⟨-J p.divX, ?_⟩
      have h := congrArg J (Polynomial.X_mul_divX_add p)
      rw [map_add, map_mul, jX, jC, hp] at h
      linear_combination h
    have kerJ (p : (B[X])[X]) : J p = 0 → p = 0 := by
      refine Polynomial.recOnHorner (M := fun t => J t = 0 → t = 0) p
        (fun _ => rfl) ?_ ?_
      · intro t a ht ha _ hz
        exact (ha (by simpa [ht] using vanish (t + Polynomial.C a) hz)).elim
      · intro t _ ih hz
        rw [map_mul, jX] at hz
        rw [ih ((mul_eq_zero.mp hz).resolve_right hx), zero_mul]
    have hinj : Function.Injective J := by
      intro p q hpq
      apply sub_eq_zero.mp
      apply kerJ
      exact (map_sub J.toRingHom p q).trans (sub_eq_zero.mpr hpq)
    let a := (finSuccEquiv ℂ (m + 1)).trans (Polynomial.mapAlgEquiv (finSuccEquiv ℂ m))
    let g := J.comp a.toAlgHom
    have he : aeval (fun i : Fin (m + 2) => g (X i)) = g := by
      apply MvPolynomial.algHom_ext
      intro i
      exact MvPolynomial.aeval_X _ _
    have hi : Function.Injective (aeval (fun i : Fin (m + 2) => g (X i)) :
        MvPolynomial (Fin (m + 2)) ℂ →ₐ[ℂ] R) := by
      rw [he]
      exact hinj.comp a.injective
    have hai : AlgebraicIndependent ℂ (fun i : Fin (m + 2) => g (X i)) := hi
    have hh : Cardinal.mk (Fin (m + 2)) ≤ Algebra.trdeg ℂ R := by
      first
      | exact hai.cardinalMk_le_trdeg
      | simpa using hai.lift_cardinalMk_le_trdeg
      | exact?
    have hdim : Algebra.trdeg ℂ R = Cardinal.mk (Fin (m + 1)) :=
      (IsTranscendenceBasis.mvPolynomial (Fin (m + 1)) ℂ).cardinalMk_eq_trdeg.symm
    simp only [hdim, Cardinal.mk_fin] at hh
    have : m + 2 ≤ m + 1 := by exact_mod_cast hh
    omega

  have specialize (v : Fin m → ℂ) (c : R →ₐ[ℂ] ℂ[X])
      (hc : ∀ s, c (b s) = Polynomial.C (eval v s)) (p : B[X]) :
      c (E p) = (p.map (eval v)).comp (c F) := by
    refine Polynomial.recOnHorner
      (M := fun t => c (E t) = (t.map (eval v)).comp (c F)) p ?_ ?_ ?_
    · simp
    · intro t a _ _ ih
      simp only [map_add, eC, hc, Polynomial.map_add, Polynomial.map_C,
        Polynomial.add_comp, Polynomial.C_comp, ih]
    · intro t _ ih
      simp only [map_mul, eX, Polynomial.map_mul, Polynomial.map_X,
        Polynomial.mul_comp, Polynomial.X_comp, ih]

  have control (x : R) (hx : x ≠ 0) :
      ∃ u : B, u ≠ 0 ∧ ∃ d : ℕ, ∀ (v : Fin m → ℂ) (c : R →ₐ[ℂ] ℂ[X]),
        eval v u ≠ 0 → (∀ s, c (b s) = Polynomial.C (eval v s)) →
        0 < (c F).natDegree →
        c x ≠ 0 ∧ (c x).natDegree ≤ d * (c F).natDegree := by
    obtain ⟨p, hp, hd⟩ := multiple x hx
    refine ⟨p.leadingCoeff, Polynomial.leadingCoeff_ne_zero.mpr hp, p.natDegree, ?_⟩
    intro v c hu hc hpos
    have hp' : p.map (eval v) ≠ 0 := by
      intro hz
      apply hu
      change eval v (p.coeff p.natDegree) = 0
      simpa only [Polynomial.coeff_map, Polynomial.coeff_zero] using
        congrArg (fun t : ℂ[X] => t.coeff p.natDegree) hz
    have hn : c (E p) ≠ 0 := by
      rw [specialize v c hc p]
      intro hz
      have h := congrArg Polynomial.natDegree hz
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_zero] at h
      have hdz := (mul_eq_zero.mp h).resolve_right (Nat.ne_of_gt hpos)
      have hC := Polynomial.eq_C_of_natDegree_eq_zero hdz
      rw [hC, Polynomial.C_comp] at hz
      exact hp' (hC.trans hz)
    have hd' : c x ∣ c (E p) := map_dvd c hd
    constructor
    · intro hz
      obtain ⟨t, ht⟩ := hd'
      exact hn (by rw [ht, hz, zero_mul])
    · calc
        (c x).natDegree ≤ (c (E p)).natDegree := Polynomial.natDegree_le_of_dvd hd' hn
        _ = (p.map (eval v)).natDegree * (c F).natDegree := by
          rw [specialize v c hc p, Polynomial.natDegree_comp]
        _ ≤ _ := Nat.mul_le_mul_right _ (by apply Polynomial.natDegree_map_le)

  let Bound (r : R) (d : ℕ) : Prop :=
    ∃ u : B, u ≠ 0 ∧ ∀ (v : Fin m → ℂ) (c : R →ₐ[ℂ] ℂ[X]),
      eval v u ≠ 0 → (∀ s, c (b s) = Polynomial.C (eval v s)) →
      0 < (c F).natDegree → (c r).natDegree ≤ d * (c F).natDegree
  have bounded (r : R) : ∃ d, Bound r d := by
    by_cases hr : r = 0
    · subst r
      exact ⟨0, 1, one_ne_zero, fun _ _ _ _ _ => by simp⟩
    obtain ⟨u, hu, d, H⟩ := control r hr
    exact ⟨d, u, hu, fun v c hv hc hp => (H v c hv hc hp).2⟩
  let pole (r : R) := Nat.find (bounded r)
  have spec (r : R) : Bound r (pole r) := Nat.find_spec (bounded r)
  have least (r : R) (d : ℕ) (h : Bound r d) : pole r ≤ d := Nat.find_min' (bounded r) h
  apply Problem.isCoordinate_of_poleDescent F e b hsec pole
  · intro r s
    apply least
    obtain ⟨u, hu, H⟩ := spec r
    refine ⟨u, hu, ?_⟩
    intro v c hv hc hp
    rw [map_sub, hc]
    exact (Polynomial.natDegree_sub_le _ _).trans (by simpa using H v c hv hc hp)
  · intro q hq
    obtain ⟨u, hu, H⟩ := spec (F * q)
    cases he : pole (F * q) with
    | zero =>
      obtain ⟨w, hw, d, W⟩ := control q hq
      obtain ⟨v, c, hm, hc, hp⟩ := hdense (u * w) (mul_ne_zero hu hw)
      have huv : eval v u ≠ 0 := fun h => hm (by rw [map_mul, h, zero_mul])
      have hwv : eval v w ≠ 0 := fun h => hm (by rw [map_mul, h, mul_zero])
      have hq' := (W v c hwv hc hp).1
      have hf : c F ≠ 0 := by intro h; simp [h] at hp
      have hi := H v c huv hc hp
      simp only [map_mul, Polynomial.natDegree_mul hf hq', he, zero_mul] at hi
      omega
    | succ d =>
      apply Nat.lt_succ_of_le
      apply least
      refine ⟨u, hu, ?_⟩
      intro v c hv hc hp
      by_cases hq' : c q = 0
      · simp [hq']
      have hf : c F ≠ 0 := by intro h; simp [h] at hp
      have hi := H v c hv hc hp
      simp only [map_mul, Polynomial.natDegree_mul hf hq', he, Nat.succ_mul] at hi
      omega
```

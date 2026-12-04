```lean
/-- Away from one proper hypersurface of the base, the degree bound in
`quotientChart_bounded_curve_locus` is automatic. This does not require the
quotient hypothesis: restricting the `n + 1` chart functions to `X i = 0`
already gives a polynomial relation in `n` variables. -/
theorem chart_generic_curve_degree_bound (n : ℕ)
    (s : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ)
    (F : MvPolynomial (Fin (n + 1)) ℂ) (i : Fin (n + 1)) :
    ∃ (d : ℕ) (b : MvPolynomial (Fin n) ℂ), b ≠ 0 ∧
      ∀ (v : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ)
        (c : MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] Polynomial ℂ),
        (∀ a, c (s a) = Polynomial.C (v a)) →
        v b ≠ 0 → 0 < (c F).natDegree →
        (c (MvPolynomial.X i)).natDegree ≤ d * (c F).natDegree := by
  classical
  let A := MvPolynomial (Fin (n + 1)) ℂ
  let B := MvPolynomial (Fin n) ℂ
  let E : A ≃ₐ[ℂ] Polynomial B :=
    (MvPolynomial.renameEquiv ℂ (Equiv.swap i 0)).trans (MvPolynomial.finSuccEquiv ℂ n)
  have hX : E (MvPolynomial.X i) = Polynomial.X := by
    change MvPolynomial.finSuccEquiv ℂ n
      (MvPolynomial.rename (Equiv.swap i 0) (MvPolynomial.X i)) = _
    simp
  let g : Polynomial B →ₐ[ℂ] A :=
    { toRingHom := Polynomial.eval₂RingHom s.toRingHom F
      commutes' := by
        intro z
        change Polynomial.eval₂ s.toRingHom F (Polynomial.C (MvPolynomial.C z)) =
          MvPolynomial.C z
        simpa only [Polynomial.eval₂_C] using s.commutes z }
  let o : Polynomial B →ₐ[ℂ] B :=
    { toRingHom := Polynomial.evalRingHom (0 : B)
      commutes' := by
        intro z
        change (Polynomial.C (MvPolynomial.C z)).eval (0 : B) = MvPolynomial.C z
        simp }
  let h : A →ₐ[ℂ] B := ((o.comp E.toAlgHom).comp g).comp E.toAlgHom
  have hnot : ¬ Function.Injective h := by
    intro hi
    have hai : AlgebraicIndependent ℂ (fun j : Fin (n + 1) => h (MvPolynomial.X j)) := by
      have he : MvPolynomial.aeval (fun j : Fin (n + 1) => h (MvPolynomial.X j)) = h := by
        apply MvPolynomial.algHom_ext
        intro j
        simp
      change Function.Injective (MvPolynomial.aeval (fun j : Fin (n + 1) => h (MvPolynomial.X j)))
      rwa [he]
    have hle : Cardinal.mk (Fin (n + 1)) ≤ Algebra.trdeg ℂ B := by
      first
      | exact hai.cardinalMk_le_trdeg
      | simpa using hai.lift_cardinalMk_le_trdeg
      | exact?
    rw [← (IsTranscendenceBasis.mvPolynomial (Fin n) ℂ).cardinalMk_eq_trdeg] at hle
    simp only [Cardinal.mk_fin] at hle
    have : n + 1 ≤ n := by exact_mod_cast hle
    omega
  obtain ⟨a, a', haa, hne⟩ : ∃ a a' : A, h a = h a' ∧ a ≠ a' := by
    by_contra! hall
    exact hnot (fun _ _ he => hall _ _ he)
  let p := E (a - a')
  have hp : p ≠ 0 := by
    intro he
    exact hne (sub_eq_zero.mp (E.injective (he.trans (map_zero E).symm)))
  have hz : (E (g p)).eval 0 = 0 := by
    change h (a - a') = 0
    rw [map_sub, haa, sub_self]
  have hdvd : Polynomial.X ∣ E (g p) := by
    apply Polynomial.X_dvd_iff.mpr
    simpa using hz
  have hd : MvPolynomial.X i ∣ g p := by
    obtain ⟨t, ht⟩ := hdvd
    refine ⟨E.symm t, E.injective ?_⟩
    simpa only [map_mul, hX, E.apply_symm_apply] using ht
  refine ⟨p.natDegree, p.leadingCoeff, Polynomial.leadingCoeff_ne_zero.mpr hp, ?_⟩
  intro v c hc hv hF
  have hval (w : Polynomial B) : c (g w) = (w.map v.toRingHom).comp (c F) := by
    induction w using Polynomial.induction_on' with
    | add w z hw hz =>
      simp only [map_add, Polynomial.map_add, Polynomial.add_comp, hw, hz]
    | monomial k r =>
      have hC : g (Polynomial.C r) = s r := by
        change Polynomial.eval₂ s.toRingHom F (Polynomial.C r) = _
        simp
      have hT : g Polynomial.X = F := by
        change Polynomial.eval₂ s.toRingHom F Polynomial.X = _
        simp
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow, hC, hT, hc, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, Polynomial.mul_comp,
        Polynomial.pow_comp, Polynomial.C_comp, Polynomial.X_comp]
  have hpmap : p.map v.toRingHom ≠ 0 := by
    intro he
    have hh := congrArg (fun z : Polynomial ℂ => z.coeff p.natDegree) he
    apply hv
    simpa [Polynomial.leadingCoeff] using hh
  have hvalne : (p.map v.toRingHom).comp (c F) ≠ 0 := by
    intro he
    have hh := congrArg Polynomial.natDegree he
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_zero] at hh
    have hz' : (p.map v.toRingHom).natDegree = 0 :=
      (Nat.mul_eq_zero.mp hh).resolve_right (Nat.ne_of_gt hF)
    have hconst := Polynomial.eq_C_of_natDegree_eq_zero hz'
    rw [hconst, Polynomial.C_comp] at he
    exact hpmap (hconst.trans he)
  have hdal : c (MvPolynomial.X i) ∣ c (g p) := by
    obtain ⟨t, ht⟩ := hd
    exact ⟨c t, by rw [ht, map_mul]⟩
  calc
    (c (MvPolynomial.X i)).natDegree ≤ (c (g p)).natDegree :=
      Polynomial.natDegree_le_of_dvd hdal (by rwa [hval])
    _ = (p.map v.toRingHom).natDegree * (c F).natDegree := by
      rw [hval, Polynomial.natDegree_comp]
    _ ≤ p.natDegree * (c F).natDegree :=
      Nat.mul_le_mul_right _ (by apply Polynomial.natDegree_map_le)
```

```lean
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
  let E : A ≃ₐ[ℂ] Polynomial B := MvPolynomial.finSuccEquiv ℂ n
  let g : Polynomial B →ₐ[ℂ] A :=
    { toRingHom := Polynomial.eval₂RingHom s.toRingHom F
      commutes' := by
        intro z
        change Polynomial.eval₂ s.toRingHom F (Polynomial.C ((algebraMap ℂ B) z)) =
          (algebraMap ℂ A) z
        rw [Polynomial.eval₂_C] <;> exact s.commutes z }

  -- Restrict to X i = 0. The quotient map factors through this restriction.
  let τ := Equiv.swap i (0 : Fin (n + 1))
  let f : Fin (n + 1) → B :=
    Fin.cases (motive := fun _ => B) 0 (fun j => MvPolynomial.X j)
  let r : A →ₐ[ℂ] B := MvPolynomial.aeval (fun j => f (τ j))
  let J : Ideal A := Ideal.span {MvPolynomial.X i}
  let π : A →ₐ[ℂ] (A ⧸ J) := Ideal.Quotient.mkₐ ℂ J
  let t : B →ₐ[ℂ] (A ⧸ J) :=
    MvPolynomial.aeval (fun j : Fin n => π (MvPolynomial.X (τ.symm j.succ)))
  have hgen (j : Fin (n + 1)) : t (f j) = π (MvPolynomial.X (τ.symm j)) := by
    refine Fin.cases (motive := fun k => t (f k) = π (MvPolynomial.X (τ.symm k))) ?_ ?_ j
    · change t 0 = π (MvPolynomial.X (τ.symm 0))
      have h0 : τ.symm 0 = i := by
        apply τ.injective
        simp [τ]
      rw [map_zero, h0]
      symm
      change Ideal.Quotient.mk J (MvPolynomial.X i) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    · intro k
      change t (MvPolynomial.X k) = π (MvPolynomial.X (τ.symm k.succ))
      simp [t]
  have htr : t.comp r = π := by
    apply MvPolynomial.algHom_ext
    intro j
    change t (r (MvPolynomial.X j)) = π (MvPolynomial.X j)
    calc
      _ = t (f (τ j)) := by simp only [r, MvPolynomial.aeval_X]
      _ = π (MvPolynomial.X (τ.symm (τ j))) := hgen _
      _ = _ := by rw [τ.symm_apply_apply]

  let h : A →ₐ[ℂ] B := (r.comp g).comp E.toAlgHom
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
  have hz : r (g p) = 0 := by
    change h (a - a') = 0
    rw [map_sub, haa, sub_self]
  have hd : MvPolynomial.X i ∣ g p := by
    have hzq : π (g p) = 0 := calc
      π (g p) = (t.comp r) (g p) := by rw [htr]
      _ = t (r (g p)) := rfl
      _ = 0 := by rw [hz, map_zero]
    have hm : g p ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp hzq
    exact Ideal.mem_span_singleton.mp hm

  refine ⟨p.natDegree, p.leadingCoeff, Polynomial.leadingCoeff_ne_zero.mpr hp, ?_⟩
  intro v c hc hv hF
  have hval (w : Polynomial B) : c (g w) = (w.map v.toRingHom).comp (c F) := by
    induction w using Polynomial.induction_on' with
    | add w z hw hz =>
      simp only [map_add, Polynomial.map_add, Polynomial.add_comp, hw, hz]
    | monomial k b =>
      have hC : g (Polynomial.C b) = s b := by
        change Polynomial.eval₂ s.toRingHom F (Polynomial.C b) = _
        simp
      have hT : g Polynomial.X = F := by
        change Polynomial.eval₂ s.toRingHom F Polynomial.X = _
        simp
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow, hC, hT, hc, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, Polynomial.mul_comp,
        Polynomial.pow_comp, Polynomial.C_comp, Polynomial.X_comp] <;> rfl
  have hpmap : p.map v.toRingHom ≠ 0 := by
    intro he
    have hh := congrArg (fun z : Polynomial ℂ => z.coeff p.natDegree) he
    change (p.map v.toRingHom).coeff p.natDegree = (0 : Polynomial ℂ).coeff p.natDegree at hh
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hh
    apply hv
    change v (p.coeff p.natDegree) = 0
    exact hh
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
    obtain ⟨w, hw⟩ := hd
    exact ⟨c w, by rw [hw, map_mul]⟩
  calc
    (c (MvPolynomial.X i)).natDegree ≤ (c (g p)).natDegree :=
      Polynomial.natDegree_le_of_dvd hdal (by rwa [hval])
    _ = (p.map v.toRingHom).natDegree * (c F).natDegree := by
      rw [hval, Polynomial.natDegree_comp]
    _ ≤ p.natDegree * (c F).natDegree :=
      Nat.mul_le_mul_right _ (by apply Polynomial.natDegree_map_le)
```

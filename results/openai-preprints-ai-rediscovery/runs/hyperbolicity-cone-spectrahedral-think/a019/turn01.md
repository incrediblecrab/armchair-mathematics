```lean
noncomputable def rayObstructionSymbol {ι : Type} (e : ι → ℝ) :
    MvPolynomial ι ℝ →+* Polynomial (MvPolynomial ι ℝ) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (fun i => Polynomial.C (MvPolynomial.C (e i)) * Polynomial.X -
      Polynomial.C (MvPolynomial.X i))

private theorem rayObstruction_specialize {ι : Type} (e x : ι → ℝ)
    (p : MvPolynomial ι ℝ) :
    (rayObstructionSymbol e p).map (MvPolynomial.eval x) = linePolynomial p e x := by
  let G := MvPolynomial.eval₂Hom Polynomial.C
    (fun i => Polynomial.C (e i) * Polynomial.X - Polynomial.C (x i))
  change (rayObstructionSymbol e p).map (MvPolynomial.eval x) = G p
  induction p using MvPolynomial.induction_on with
  | C a => simp [rayObstructionSymbol, G]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.map_mul, hp, map_mul]
    congr 1
    simp [rayObstructionSymbol, G]

private theorem rayObstruction_shift {ι : Type} (p : MvPolynomial ι ℝ)
    (e x : ι → ℝ) (s : ℝ) (t : ℂ) :
    Polynomial.aeval t (linePolynomial p e (x + s • e)) =
      Polynomial.aeval (t - (s : ℂ)) (linePolynomial p e x) := by
  let F (z : ℂ) (y : ι → ℝ) : MvPolynomial ι ℝ →+* ℂ :=
    (Polynomial.aeval z).toRingHom.comp (MvPolynomial.eval₂Hom Polynomial.C
      (fun i => Polynomial.C (e i) * Polynomial.X - Polynomial.C (y i)))
  change F t (x + s • e) p = F (t - (s : ℂ)) x p
  have hX (i : ι) :
      F t (x + s • e) (MvPolynomial.X i) = F (t - (s : ℂ)) x (MvPolynomial.X i) := by
    simp [F, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> push_cast <;> ring
  induction p using MvPolynomial.induction_on with
  | C a => simp [F]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, hp, hX]

private theorem rayObstruction_cut {ι : Type} (p : MvPolynomial ι ℝ)
    (e x : ι → ℝ) (s : ℝ) :
    x + s • e ∈ hyperbolicityCone p e ↔
      ∀ t : ℂ, Polynomial.aeval t (linePolynomial p e x) = 0 →
        t.im = 0 ∧ 0 ≤ t.re + s := by
  constructor
  · intro h t ht
    have h' := h (t + (s : ℂ)) (by
      rw [rayObstruction_shift, add_sub_cancel_right]
      exact ht)
    simpa [Complex.add_im, Complex.add_re] using h'
  · intro h t ht
    rw [rayObstruction_shift] at ht
    simpa [Complex.sub_im, Complex.sub_re] using h (t - (s : ℂ)) ht

private theorem rayObstruction_minCut {ι : Type} (p : MvPolynomial ι ℝ)
    (e x : ι → ℝ)
    (hr : ∀ t : ℂ, Polynomial.aeval t (linePolynomial p e x) = 0 → t.im = 0)
    (hex : ∃ t : ℂ, Polynomial.aeval t (linePolynomial p e x) = 0) :
    ∃ u : ℂ, Polynomial.aeval u (linePolynomial p e x) = 0 ∧
      ∀ s : ℝ, x + s • e ∈ hyperbolicityCone p e ↔ 0 ≤ u.re + s := by
  classical
  let f := (linePolynomial p e x).map (algebraMap ℝ ℂ)
  have heval (t : ℂ) : f.eval t = Polynomial.aeval t (linePolynomial p e x) := by
    simp only [f, Polynomial.eval_map, Polynomial.aeval_def]
  have hf : f ≠ 0 := by
    intro hz
    have hi := hr Complex.I (by rw [← heval, hz]; simp)
    simpa using hi
  let S := f.roots.toFinset
  have hS (t : ℂ) : t ∈ S ↔ Polynomial.aeval t (linePolynomial p e x) = 0 := by
    simp only [S, Multiset.mem_toFinset, Polynomial.mem_roots hf, Polynomial.IsRoot, heval]
  obtain ⟨t, ht⟩ := hex
  obtain ⟨u, hu, hmin⟩ := S.exists_min_image Complex.re ⟨t, (hS t).2 ht⟩
  refine ⟨u, (hS u).1 hu, fun s => ?_⟩
  rw [rayObstruction_cut]
  exact ⟨fun h => (h u ((hS u).1 hu)).2, fun h v hv =>
    ⟨hr v hv, h.trans (add_le_add_right (hmin v ((hS v).2 hv)) s)⟩⟩

private theorem rayObstruction_commonRoot {ι : Type} (p q : MvPolynomial ι ℝ)
    (e x : ι → ℝ) (hp : IsHyperbolic p e)
    (hK : hyperbolicityCone p e = hyperbolicityCone q e)
    (hex : ∃ t : ℂ, Polynomial.aeval t (linePolynomial p e x) = 0) :
    ∃ u : ℂ, Polynomial.aeval u (linePolynomial p e x) = 0 ∧
      Polynomial.aeval u (linePolynomial q e x) = 0 := by
  obtain ⟨u, hu, hcut⟩ := rayObstruction_minCut p e x (hp.2.2 x) hex
  have hqcut (s : ℝ) : x + s • e ∈ hyperbolicityCone q e ↔ 0 ≤ u.re + s := by
    rw [← hK]
    exact hcut s
  have hqr (t : ℂ) (ht : Polynomial.aeval t (linePolynomial q e x) = 0) : t.im = 0 :=
    (((rayObstruction_cut q e x (-u.re)).1 ((hqcut _).2 (by linarith))) t ht).1
  have hqe : ∃ t : ℂ, Polynomial.aeval t (linePolynomial q e x) = 0 := by
    by_contra hn
    have hh := (hqcut (-u.re - 1)).1 ((rayObstruction_cut q e x _).2
      (fun t ht => False.elim (hn ⟨t, ht⟩)))
    linarith
  obtain ⟨v, hv, hvcut⟩ := rayObstruction_minCut q e x hqr hqe
  have h₁ := (hvcut (-u.re)).1 ((hqcut _).2 (by linarith))
  have h₂ := (hqcut (-v.re)).1 ((hvcut _).2 (by linarith))
  have huv : u = v := Complex.ext (by linarith) ((hp.2.2 x u hu).trans (hqr v hv).symm)
  exact ⟨u, hu, huv.symm ▸ hv⟩

private theorem rayObstruction_clear {R : Type} [CommRing R] [IsDomain R]
    (U : Polynomial (FractionRing R)) :
    ∃ c : R, c ≠ 0 ∧ ∃ A : Polynomial R,
      A.map (algebraMap R (FractionRing R)) =
        Polynomial.C (algebraMap R (FractionRing R) c) * U := by
  induction U using Polynomial.induction_on' with
  | add U V hU hV =>
    obtain ⟨c, hc, A, hA⟩ := hU
    obtain ⟨d, hd, B, hB⟩ := hV
    refine ⟨c*d, mul_ne_zero hc hd, Polynomial.C d * A + Polynomial.C c * B, ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hA, hB, map_mul]
    ring
  | monomial n k =>
    obtain ⟨⟨a, d⟩, h⟩ := IsLocalization.surj (nonZeroDivisors R) k
    have hd : (d : R) ≠ 0 := by
      first
      | exact nonZeroDivisors.ne_zero d.property
      | exact mem_nonZeroDivisors_iff_ne_zero.mp d.property
      | intro hz; exact one_ne_zero (d.property 1 (by simp [hz]))
    have hk : algebraMap R (FractionRing R) a =
        algebraMap R (FractionRing R) (d : R) * k := by
      first | simpa [mul_comm] using h.symm | simpa [mul_comm] using h
    refine ⟨d, hd, Polynomial.monomial n a, ?_⟩
    first
    | simp only [Polynomial.map_monomial, Polynomial.C_mul_monomial, hk]
    | simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, hk, map_mul, mul_assoc]

/-- Equal cones force a common factor on the generic line. No smooth graph patch,
orthant hypothesis, or bound on the degree of the second polynomial is required. -/
theorem rayObstruction_not_coprime {ι : Type} (p q : MvPolynomial ι ℝ) (e : ι → ℝ)
    (hp : IsHyperbolic p e) (hK : hyperbolicityCone p e = hyperbolicityCone q e)
    (hex : ∀ x : ι → ℝ, ∃ t : ℂ, Polynomial.aeval t (linePolynomial p e x) = 0) :
    ¬ IsCoprime
      ((rayObstructionSymbol e p).map
        (algebraMap (MvPolynomial ι ℝ) (FractionRing (MvPolynomial ι ℝ))))
      ((rayObstructionSymbol e q).map
        (algebraMap (MvPolynomial ι ℝ) (FractionRing (MvPolynomial ι ℝ)))) := by
  classical
  let R := MvPolynomial ι ℝ
  let f := algebraMap R (FractionRing R)
  rintro ⟨U, V, hUV⟩
  obtain ⟨c, hc, A, hA⟩ := rayObstruction_clear (R := R) U
  obtain ⟨d, hd, B, hB⟩ := rayObstruction_clear (R := R) V
  have hbez : (Polynomial.C d * A) * rayObstructionSymbol e p +
      (Polynomial.C c * B) * rayObstructionSymbol e q = Polynomial.C (c*d) := by
    apply Polynomial.map_injective f (IsFractionRing.injective R (FractionRing R))
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hA, hB, map_mul]
    linear_combination (Polynomial.C (f c) * Polynomial.C (f d)) * hUV
  apply mul_ne_zero hc hd
  apply MvPolynomial.funext_set (fun _ : ι => (Set.univ : Set ℝ)) (fun _ => Set.infinite_univ)
  intro x _
  obtain ⟨t, ht, hq⟩ := rayObstruction_commonRoot p q e x hp hK (hex x)
  let E : Polynomial R →+* ℂ :=
    (Polynomial.aeval t).toRingHom.comp (Polynomial.mapRingHom (MvPolynomial.eval x))
  have hs (g : MvPolynomial ι ℝ) :
      E (rayObstructionSymbol e g) = Polynomial.aeval t (linePolynomial g e x) := by
    change Polynomial.aeval t ((rayObstructionSymbol e g).map (MvPolynomial.eval x)) = _
    rw [rayObstruction_specialize]
  have hzero : E (Polynomial.C (c*d)) = 0 := by
    rw [← hbez, map_add, map_mul, hs p, ht, mul_zero, map_mul, hs q, hq, mul_zero, add_zero]
  change Polynomial.aeval t ((Polynomial.C (c*d)).map (MvPolynomial.eval x)) = 0 at hzero
  rw [Polynomial.map_C, Polynomial.aeval_C] at hzero
  change ((MvPolynomial.eval x (c*d) : ℝ) : ℂ) = 0 at hzero
  rw [map_zero]
  exact_mod_cast hzero
```

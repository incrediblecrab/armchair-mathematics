```lean
theorem marked_line_morphism {ι K : Type} [CommRing K]
    (p : MvPolynomial ι ℝ) (e x : ι → ℝ)
    (f : Polynomial ℝ →+* K) (v : MvPolynomial ι ℝ →+* K)
    (hC : ∀ a : ℝ, f (Polynomial.C a) = v (MvPolynomial.C a))
    (hX : ∀ i, f (Polynomial.C (e i) * Polynomial.X - Polynomial.C (x i)) =
      v (MvPolynomial.X i)) :
    f (linePolynomial p e x) = v p := by
  let L : MvPolynomial ι ℝ →+* Polynomial ℝ := MvPolynomial.eval₂Hom Polynomial.C
    (fun i => Polynomial.C (e i) * Polynomial.X - Polynomial.C (x i))
  change f (L p) = v p
  have hc (a : ℝ) : f (L (MvPolynomial.C a)) = v (MvPolynomial.C a) := by
    simpa [L] using hC a
  have hx (i : ι) : f (L (MvPolynomial.X i)) = v (MvPolynomial.X i) := by
    simpa [L] using hX i
  induction p using MvPolynomial.induction_on
  · exact hc _
  · rename_i p q hp hq
    simp only [map_add, hp, hq]
  · rename_i p i hp
    simp only [map_mul, hp, hx]

theorem marked_line_translate {ι : Type} (p : MvPolynomial ι ℝ) (e x : ι → ℝ)
    (r : ℝ) (t : ℂ) :
    Polynomial.aeval t (linePolynomial p e (fun i => x i + r * e i)) =
      Polynomial.aeval (t - (r : ℂ)) (linePolynomial p e x) := by
  let L : MvPolynomial ι ℝ →+* Polynomial ℝ := MvPolynomial.eval₂Hom Polynomial.C
    (fun i => Polynomial.C (e i) * Polynomial.X - Polynomial.C (x i))
  let v : MvPolynomial ι ℝ →+* ℂ := (Polynomial.aeval (t - (r : ℂ))).toRingHom.comp L
  change _ = v p
  apply marked_line_morphism p e _ (Polynomial.aeval t).toRingHom v
  · intro a
    simp [v, L]
  · intro i
    simp [v, L] <;> push_cast <;> ring

theorem marked_line_eval_real {ι : Type} (p : MvPolynomial ι ℝ) (e x : ι → ℝ) (r : ℝ) :
    (linePolynomial p e x).eval r = MvPolynomial.eval (fun i => e i * r - x i) p := by
  apply marked_line_morphism p e x (Polynomial.evalRingHom r)
    (MvPolynomial.eval (fun i => e i * r - x i))
  · intro a
    simp
  · intro i
    simp

theorem marked_aeval_ofReal (q : Polynomial ℝ) (y : ℝ) :
    Polynomial.aeval (y : ℂ) q = ((q.eval y : ℝ) : ℂ) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp

theorem marked_section_of_cone_pencil {ι n : Type} [Fintype n]
    (p : MvPolynomial ι ℝ) (e x : ι → ℝ) (hp : IsHyperbolic p e)
    (M V : Matrix n n ℝ) (hV : V.PosSemidef) (hnV : V ≠ 0)
    (hpen : ∀ r : ℝ, (fun i => x i + r * e i) ∈ hyperbolicityCone p e ↔
      (M + r • V).PosSemidef) :
    ∃ u : ℝ,
      IsGreatest {s : ℝ | MvPolynomial.eval (fun i => e i * (-s) - x i) p = 0} u ∧
      ∀ r : ℝ, (M + r • V).PosSemidef ↔ u ≤ r := by
  classical
  let q := linePolynomial p e x
  have hq : q ≠ 0 := by
    intro hz
    have ht : Polynomial.aeval Complex.I q = 0 := by rw [hz, map_zero]
    simpa using hp.2.2 x Complex.I ht
  let R : Finset ℝ := q.roots.toFinset.image (fun t : ℝ => -t)
  have memR (s : ℝ) : s ∈ R ↔ q.eval (-s) = 0 := by
    constructor
    · intro h
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
      simpa only [neg_neg] using
        ((Polynomial.mem_roots hq).mp (Multiset.mem_toFinset.mp ht))
    · intro h
      exact Finset.mem_image.mpr
        ⟨-s, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr h), neg_neg s⟩
  have sec (r : ℝ) : (M + r • V).PosSemidef ↔ ∀ s ∈ R, s ≤ r := by
    rw [← hpen r]
    constructor
    · intro hm s hs
      have hz : Polynomial.aeval ((r : ℂ) - (s : ℂ))
          (linePolynomial p e (fun i => x i + r * e i)) = 0 := by
        rw [marked_line_translate,
          show (r : ℂ) - (s : ℂ) - (r : ℂ) = ((-s : ℝ) : ℂ) by push_cast; ring]
        change Polynomial.aeval ((-s : ℝ) : ℂ) q = 0
        simp only [marked_aeval_ofReal, (memR s).mp hs, Complex.ofReal_zero]
      have h := (hm _ hz).2
      simpa only [Complex.sub_re, Complex.ofReal_re, sub_nonneg] using h
    · intro hb t ht
      rw [marked_line_translate] at ht
      have him : t.im = 0 := by simpa using hp.2.2 x _ ht
      have hc : ((-(r - t.re) : ℝ) : ℂ) = t - (r : ℂ) := by
        apply Complex.ext
        · simp <;> ring
        · simp [him]
      have hz : ((q.eval (-(r - t.re)) : ℝ) : ℂ) = 0 := by
        rw [← marked_aeval_ofReal, hc]
        exact ht
      have h := hb (r - t.re) ((memR _).mpr (by exact_mod_cast hz))
      exact ⟨him, by linarith⟩
  have hRn : R.Nonempty := by
    by_contra hn
    obtain ⟨v, hv⟩ := glueQ_exists_pos hV hnV
    let r := -(glueQ M v + 1) / glueQ V v
    have hps := (sec r).2 (fun s hs => (hn ⟨s, hs⟩).elim)
    have h := hps.dotProduct_mulVec_nonneg v
    simp only [← glueQ_eq, glueQ_add, glueQ_smul] at h
    have hr : r * glueQ V v = -(glueQ M v + 1) := div_mul_cancel₀ _ hv.ne'
    linarith only [h, hr]
  have hS (s : ℝ) : s ∈ R ↔ MvPolynomial.eval (fun i => e i * (-s) - x i) p = 0 := by
    rw [memR]
    change (linePolynomial p e x).eval (-s) = 0 ↔ _
    rw [marked_line_eval_real]
  refine ⟨R.max' hRn, ⟨(hS _).mp (R.max'_mem hRn), ?_⟩, ?_⟩
  · intro s hs
    exact R.le_max' s ((hS s).mpr hs)
  · intro r
    exact (sec r).trans ⟨fun h => h _ (R.max'_mem hRn),
      fun h s hs => (R.le_max' s hs).trans h⟩
```

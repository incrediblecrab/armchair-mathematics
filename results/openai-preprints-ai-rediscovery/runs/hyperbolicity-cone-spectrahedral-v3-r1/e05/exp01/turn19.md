```lean
-- If finitely many determinant polynomials cover a rational boundary patch,
-- one fixed block vanishes generically on it, regardless of block sizes.
theorem faceGraph_singleBlock {ι β : Type} [Fintype β]
    (s : ι → Set ℝ) (hs : ∀ i, (s i).Infinite)
    (a b : MvPolynomial ι ℝ) (D : β → Polynomial (MvPolynomial ι ℝ))
    (ha : ∀ x ∈ Set.univ.pi s, MvPolynomial.eval x a ≠ 0)
    (hcover : ∀ x ∈ Set.univ.pi s, ∃ i,
      (D i).eval₂ (MvPolynomial.eval x)
        (-(MvPolynomial.eval x b) / MvPolynomial.eval x a) = 0) :
    ∃ i, ∀ (K : Type) [Field K] (f : MvPolynomial ι ℝ →+* K), f a ≠ 0 →
      (D i).eval₂ f (-(f b) / f a) = 0 := by
  classical
  choose n c hc using fun i : β => graph_clear_denominators a b (D i)
  have hz : (∏ i, c i) = 0 := by
    apply MvPolynomial.funext_set s hs
    intro x hx
    obtain ⟨i, hi⟩ := hcover x hx
    have hh := hc i ℝ (MvPolynomial.eval x) (ha x hx)
    rw [hi, zero_mul] at hh
    simp only [map_prod, map_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hh.symm
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hz
  refine ⟨i, ?_⟩
  intro K _ f hf
  have hh := hc i K f hf
  rw [hi, map_zero, mul_eq_zero] at hh
  exact hh.resolve_right (pow_ne_zero _ hf)

theorem faceCone_subset_of_dvd {ι : Type} {p q : MvPolynomial ι ℝ}
    (e : ι → ℝ) (h : p ∣ q) :
    hyperbolicityCone q e ⊆ hyperbolicityCone p e := by
  obtain ⟨r, rfl⟩ := h
  intro x hx t ht
  apply hx t
  have hm : linePolynomial (p * r) e x =
      linePolynomial p e x * linePolynomial r e x := by
    exact map_mul (MvPolynomial.eval₂Hom Polynomial.C
      (fun i => Polynomial.C (e i) * Polynomial.X - Polynomial.C (x i))) p r
  rw [hm, map_mul, ht, zero_mul]

-- φ reinserts the marked coordinate. If all blocks are outer bounds, the
-- block forced by exact patch contact already gives the entire root cone.
theorem faceGraph_oneBlock_exact {ι β J : Type} [Fintype β]
    (s : ι → Set ℝ) (hs : ∀ i, (s i).Infinite)
    (a b : MvPolynomial ι ℝ) (D : β → Polynomial (MvPolynomial ι ℝ))
    (hab : IsRelPrime a b)
    (ha : ∀ x ∈ Set.univ.pi s, MvPolynomial.eval x a ≠ 0)
    (hcover : ∀ x ∈ Set.univ.pi s, ∃ i,
      (D i).eval₂ (MvPolynomial.eval x)
        (-(MvPolynomial.eval x b) / MvPolynomial.eval x a) = 0)
    (φ : Polynomial (MvPolynomial ι ℝ) →+* MvPolynomial J ℝ) (e : J → ℝ)
    (hout : ∀ i, hyperbolicityCone (φ (Polynomial.C a * Polynomial.X + Polynomial.C b)) e
      ⊆ hyperbolicityCone (φ (D i)) e) :
    ∃ i, hyperbolicityCone (φ (D i)) e =
      hyperbolicityCone (φ (Polynomial.C a * Polynomial.X + Polynomial.C b)) e := by
  obtain ⟨i, hi⟩ := faceGraph_singleBlock s hs a b D ha hcover
  have hd := rational_graph_dvd s hs a b (D i) hab ha
    (fun x hx => hi ℝ (MvPolynomial.eval x) (ha x hx))
  exact ⟨i, Set.Subset.antisymm (faceCone_subset_of_dvd e (map_dvd φ hd)) (hout i)⟩
```

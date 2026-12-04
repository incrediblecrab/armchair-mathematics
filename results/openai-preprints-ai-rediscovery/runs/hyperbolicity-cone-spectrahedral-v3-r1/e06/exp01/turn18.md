```lean
noncomputable def pairSection {ι : Type} (e : ι → ℝ) : Option ι → ℝ
  | none => 0
  | some i => e i

noncomputable def pairSplit {ι : Type} (p₀ a : MvPolynomial ι ℝ) :
    MvPolynomial (Option ι) ℝ :=
  MvPolynomial.rename some p₀ -
    MvPolynomial.X none ^ 2 * MvPolynomial.rename some a

private theorem pairLine {ι : Type} (p₀ a : MvPolynomial ι ℝ)
    (e : ι → ℝ) (x : Option ι → ℝ) :
    linePolynomial (pairSplit p₀ a) (pairSection e) x =
      linePolynomial p₀ e (x ∘ some) -
        Polynomial.C (x none) ^ 2 * linePolynomial a e (x ∘ some) := by
  let φ := MvPolynomial.eval₂Hom Polynomial.C
    (fun i : Option ι =>
      Polynomial.C (pairSection e i) * Polynomial.X - Polynomial.C (x i))
  have hX : φ (MvPolynomial.X none) = -Polynomial.C (x none) := by
    simp [φ, pairSection]
  change φ (MvPolynomial.rename some p₀ -
    MvPolynomial.X none ^ 2 * MvPolynomial.rename some a) = _
  rw [map_sub, map_mul, map_pow, hX, neg_sq]
  change linePolynomial (MvPolynomial.rename some p₀) (pairSection e) x -
    Polynomial.C (x none) ^ 2 *
      linePolynomial (MvPolynomial.rename some a) (pairSection e) x = _
  rw [linePolynomial_rename, linePolynomial_rename]
  rfl

private theorem pairConeMul {ι : Type} (p q : MvPolynomial ι ℝ) (e : ι → ℝ) :
    hyperbolicityCone (p * q) e = hyperbolicityCone p e ∩ hyperbolicityCone q e := by
  ext x
  have hm : linePolynomial (p * q) e x = linePolynomial p e x * linePolynomial q e x :=
    map_mul (MvPolynomial.eval₂Hom Polynomial.C
      (fun i => Polynomial.C (e i) * Polynomial.X - Polynomial.C (x i))) p q
  constructor
  · intro hx
    exact ⟨faceCone_subset_of_dvd e (dvd_mul_right p q) hx,
      faceCone_subset_of_dvd e (dvd_mul_left q p) hx⟩
  · rintro ⟨hp, hq⟩ t ht
    rw [hm, map_mul, mul_eq_zero] at ht
    exact ht.elim (hp t) (hq t)

theorem onePair_multiplier_no_cut {ι : Type} (p₀ a h : MvPolynomial ι ℝ) (e : ι → ℝ)
    (hconv : Convex ℝ (hyperbolicityCone (pairSplit p₀ a) (pairSection e)))
    (hdiag : hyperbolicityCone p₀ e ⊆ hyperbolicityCone h e) :
    hyperbolicityCone (pairSplit p₀ a * MvPolynomial.rename some h) (pairSection e) =
      hyperbolicityCone (pairSplit p₀ a) (pairSection e) := by
  rw [pairConeMul, Set.inter_eq_left]
  intro x hx
  let y : Option ι → ℝ := fun
    | none => -x none
    | some i => x (some i)
  have hy : y ∈ hyperbolicityCone (pairSplit p₀ a) (pairSection e) := by
    intro t ht
    apply hx t
    rw [pairLine] at ht ⊢
    simpa [y, Function.comp_def] using ht
  have hm := hconv hx hy (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  have heq : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = pairSection (x ∘ some) := by
    funext j
    cases j with
    | none => change 1 / 2 * x none + 1 / 2 * (-x none) = 0; ring
    | some i => change 1 / 2 * x (some i) + 1 / 2 * x (some i) = x (some i); ring
  rw [heq] at hm
  have hp : x ∘ some ∈ hyperbolicityCone p₀ e := by
    intro t ht
    apply hm t
    rw [pairLine]
    simpa [pairSection, Function.comp_def] using ht
  rw [hyperbolicityCone_rename]
  exact hdiag hp
```

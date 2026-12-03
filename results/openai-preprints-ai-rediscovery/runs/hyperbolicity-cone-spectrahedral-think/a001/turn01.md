```lean
open Filter
open scoped Topology

/-- If finitely many polynomial inequalities describe the epigraph of a rational
graph on a product of infinite sets, its primitive graph polynomial divides one
*nonzero* constraint. Taking the constraints to be principal minors avoids any
assumption that a representing pencil has nonzero full determinant. -/
theorem rational_graph_dvd_nonzero_constraint
    {ι κ : Type} [Fintype κ] (s : ι → Set ℝ) (hs : ∀ i, (s i).Infinite)
    (a b : MvPolynomial ι ℝ) (D : κ → Polynomial (MvPolynomial ι ℝ))
    (hab : IsRelPrime a b)
    (ha : ∀ x ∈ Set.univ.pi s, MvPolynomial.eval x a ≠ 0)
    (hK : ∀ x ∈ Set.univ.pi s, ∀ z : ℝ,
      (∀ j, 0 ≤ (D j).eval₂ (MvPolynomial.eval x) z) ↔
        -(MvPolynomial.eval x b) / MvPolynomial.eval x a ≤ z) :
    ∃ j, D j ≠ 0 ∧ Polynomial.C a * Polynomial.X + Polynomial.C b ∣ D j := by
  classical
  let J := {j : κ // D j ≠ 0}
  let T : Polynomial (MvPolynomial ι ℝ) := ∏ j : J, D j.val
  have hT : ∀ x ∈ Set.univ.pi s,
      T.eval₂ (MvPolynomial.eval x)
        (-(MvPolynomial.eval x b) / MvPolynomial.eval x a) = 0 := by
    intro x hx
    let z₀ := -(MvPolynomial.eval x b) / MvPolynomial.eval x a
    let f : J → ℝ → ℝ := fun j z => ((D j.val).map (MvPolynomial.eval x)).eval z
    have hc (j : J) : Continuous (f j) := by
      dsimp only [f]
      first | exact Polynomial.continuous _ | fun_prop
    have hcut (z : ℝ) : (∀ j : J, 0 ≤ f j z) ↔ z₀ ≤ z := by
      change _ ↔ -(MvPolynomial.eval x b) / MvPolynomial.eval x a ≤ z
      rw [← hK x hx z]
      constructor
      · intro h j
        by_cases hj : D j = 0
        · simp [hj]
        · simpa only [f, Polynomial.eval_map] using h ⟨j, hj⟩
      · intro h j
        simpa only [f, Polynomial.eval_map] using h j.val
    have hvan : ∃ j : J, f j z₀ = 0 := by
      by_contra hn
      have hp : ∀ᶠ z in 𝓝 z₀, ∀ j : J, 0 < f j z := by
        apply Filter.eventually_all.mpr
        intro j
        have hj : 0 < f j z₀ :=
          lt_of_le_of_ne ((hcut z₀).2 le_rfl j) (fun he => hn ⟨j, he.symm⟩)
        exact (isOpen_lt continuous_const (hc j)).mem_nhds hj
      have hp' : ∀ᶠ z in 𝓝[<] z₀, ∀ j : J, 0 < f j z :=
        hp.filter_mono nhdsWithin_le_nhds
      obtain ⟨z, hz, hlt⟩ :=
        (hp'.and (self_mem_nhdsWithin : Set.Iio z₀ ∈ 𝓝[<] z₀)).exists
      exact (not_le_of_gt hlt) ((hcut z).1 (fun j => (hz j).le))
    obtain ⟨j, hj⟩ := hvan
    let E := Polynomial.eval₂RingHom (MvPolynomial.eval x) z₀
    change E (∏ k : J, D k.val) = 0
    rw [map_prod, Finset.prod_eq_zero_iff]
    refine ⟨j, Finset.mem_univ j, ?_⟩
    change (D j.val).eval₂ (MvPolynomial.eval x) z₀ = 0
    simpa only [f, Polynomial.eval_map] using hj
  let F := FractionRing (MvPolynomial ι ℝ)
  let g := algebraMap (MvPolynomial ι ℝ) F
  have ha0 : a ≠ 0 := by
    intro h
    let x := fun i => (hs i).nonempty.choose
    have hx : x ∈ Set.univ.pi s := fun i _ => (hs i).nonempty.choose_spec
    exact ha x hx (by simp [h])
  have hg : g a ≠ 0 := by
    intro h
    apply ha0
    apply IsFractionRing.injective (MvPolynomial ι ℝ) F
    change g a = g 0
    simpa only [map_zero] using h
  let φ := Polynomial.eval₂RingHom g (-(g b) / g a)
  have ht := graph_root_transfer s hs a b T ha hT g hg
  change φ (∏ j : J, D j.val) = 0 at ht
  rw [map_prod, Finset.prod_eq_zero_iff] at ht
  obtain ⟨j, _, hj⟩ := ht
  refine ⟨j.val, j.property, ?_⟩
  apply (graph_linear_primitive hab).dvd_of_fraction_map_dvd_fraction_map (K := F)
  exact graph_map_dvd a b (D j.val) g hg hj
```

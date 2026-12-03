```lean
open scoped BigOperators

/-- For phases measured in half-turns, count every integer level strictly above
the initial phase and at most the final phase. No monotonicity of the phase is
needed. Using `(a,b]` allows adjacent intervals to share an endpoint. -/
theorem phase_rises_le_simpleCriticalZeroCount
    {T : ℝ} (hN : 0 < zeroCount T) {m : ℕ}
    (a b : Fin m → ℝ) (θ : Fin m → ℝ → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ b i) (hb : ∀ i, b i ≤ T)
    (hdisj : Pairwise fun i j => Disjoint (Set.Ioc (a i) (b i)) (Set.Ioc (a j) (b j)))
    (hcont : ∀ i, ContinuousOn (θ i) (Set.Icc (a i) (b i)))
    (hcross : ∀ i t, t ∈ Set.Ioc (a i) (b i) → ∀ n : ℤ, θ i t = (n : ℝ) →
      riemannZeta ⟨1 / 2, t⟩ = 0 ∧ analyticOrderAt riemannZeta ⟨1 / 2, t⟩ = 1) :
    (∑ i, (Finset.Ioc ⌊θ i (a i)⌋ ⌊θ i (b i)⌋).card) ≤ simpleCriticalZeroCount T := by
  classical
  let L (i : Fin m) : Finset ℤ := Finset.Ioc ⌊θ i (a i)⌋ ⌊θ i (b i)⌋
  have hex (i : Fin m) (n : ↥(L i)) :
      ∃ t ∈ Set.Ioc (a i) (b i), θ i t = (n.val : ℝ) := by
    have hn : ⌊θ i (a i)⌋ < n.val ∧ n.val ≤ ⌊θ i (b i)⌋ :=
      Finset.mem_Ioc.mp n.property
    have h₁ : θ i (a i) < (n.val : ℝ) := Int.floor_lt.mp hn.1
    have h₂ : (n.val : ℝ) ≤ θ i (b i) := Int.le_floor.mp hn.2
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc (hab i) (hcont i)
      (show (n.val : ℝ) ∈ Set.Icc (θ i (a i)) (θ i (b i)) from ⟨h₁.le, h₂⟩)
    have hne : a i ≠ t := by
      intro h
      subst t
      exact h₁.ne he
    exact ⟨t, ⟨lt_of_le_of_ne ht.1 hne, ht.2⟩, he⟩
  choose x hxmem hxθ using hex
  let z (p : Σ i, ↥(L i)) : ℂ := ⟨1 / 2, x p.1 p.2⟩
  have hinj : Function.Injective z := by
    rintro ⟨i, n⟩ ⟨j, q⟩ he
    have hx : x i n = x j q := congrArg Complex.im he
    have hij : i = j := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) (hxmem i n)
        (by rw [hx]; exact hxmem j q)
    subst j
    have hnq : (n.val : ℝ) = (q.val : ℝ) :=
      (hxθ i n).symm.trans ((congrArg (θ i) hx).trans (hxθ i q))
    have hv : n.val = q.val := by exact_mod_cast hnq
    have heq : n = q := Subtype.ext hv
    cases heq
    rfl
  let S : Set ℂ := {ρ : ℂ | IsNontrivialZero ρ ∧ ρ.re = 1 / 2 ∧
    0 < ρ.im ∧ ρ.im ≤ T ∧ analyticOrderAt riemannZeta ρ = 1}
  have hsub : Set.range z ⊆ S := by
    rintro _ ⟨⟨i, n⟩, rfl⟩
    obtain ⟨hz, ho⟩ := hcross i (x i n) (hxmem i n) n.val (hxθ i n)
    exact ⟨⟨hz, by norm_num [z], by norm_num [z]⟩, rfl,
      lt_of_le_of_lt (ha i) (hxmem i n).1, (hxmem i n).2.trans (hb i), ho⟩
  rw [zeroCount, finsum_mem_def] at hN
  have hfin : (Function.support ((nontrivialZerosUpTo T).indicator zetaZeroOrder)).Finite := by
    by_contra hinf
    exact (ne_of_gt hN) (finsum_of_not_hasFiniteSupport hinf)
  have hS : S.Finite := hfin.subset (by
    rintro ρ ⟨hz, _, hp, ht, ho⟩
    have hm : ρ ∈ nontrivialZerosUpTo T := ⟨hz, hp, ht⟩
    change (nontrivialZerosUpTo T).indicator zetaZeroOrder ρ ≠ 0
    rw [Set.indicator_of_mem hm]
    simp [zetaZeroOrder, ho])
  change (∑ i, (L i).card) ≤ S.ncard
  have h := Set.ncard_le_ncard hsub hS
  rw [Set.ncard_range_of_injective hinj] at h
  simpa [Nat.card_eq_fintype_card, Fintype.card_sigma] using h
```

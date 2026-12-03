```lean
theorem compact_sequence_close_lag {E : Type*} [PseudoMetricSpace E] [CompactSpace E]
    (f : ℕ → E) {ε : ℝ} (hε : 0 < ε) (K : ℕ) :
    ∃ j d : ℕ, K ≤ d ∧ dist (f (j + d)) (f j) < ε := by
  classical
  have hb : TotallyBounded (Set.range f) :=
    TotallyBounded.subset (Set.subset_univ _) isCompact_univ.totallyBounded
  obtain ⟨t, htr, ht, hcov⟩ := Metric.finite_approx_of_totallyBounded hb ε hε
  let idx : E → ℕ := fun x => if h : x ∈ Set.range f then Classical.choose h else 0
  have hidx (x : E) (hx : x ∈ t) : f (idx x) = x := by
    have hr := htr hx
    simpa only [idx, dif_pos hr] using Classical.choose_spec hr
  let B := ht.toFinset.sup idx
  have hm := hcov (Set.mem_range_self (B + K))
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hm
  obtain ⟨hxt, hball⟩ := Set.mem_iUnion.mp hx
  have hxB : idx x ≤ B :=
    Finset.le_sup (s := ht.toFinset) (f := idx) (by simpa using hxt)
  refine ⟨idx x, B + K - idx x, by omega, ?_⟩
  rw [show idx x + (B + K - idx x) = B + K by omega, hidx x hxt]
  exact hball

theorem simultaneous_phase_return {ι : Type*} [Fintype ι] (u : ι → Circle)
    {ε : ℝ} (hε : 0 < ε) (K : ℕ) :
    ∃ d : ℕ, K ≤ d ∧ ∀ i, ‖(u i : ℂ) ^ d - 1‖ < ε := by
  let f : ℕ → ι → Circle := fun n i => u i ^ n
  obtain ⟨j, d, hd, h⟩ := compact_sequence_close_lag f hε K
  refine ⟨d, hd, fun i => ?_⟩
  have hi := (dist_pi_lt_iff hε).mp h i
  change dist (↑(u i ^ (j + d)) : ℂ) (↑(u i ^ j) : ℂ) < ε at hi
  simp only [Complex.dist_eq, Circle.coe_pow, pow_add] at hi
  have he : (u i : ℂ) ^ j * (u i : ℂ) ^ d - (u i : ℂ) ^ j =
      (u i : ℂ) ^ j * ((u i : ℂ) ^ d - 1) := by ring
  rw [he, norm_mul, norm_pow] at hi
  simpa using hi
```

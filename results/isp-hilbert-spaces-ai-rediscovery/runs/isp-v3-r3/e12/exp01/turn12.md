```lean
open Filter Topology in
theorem rectangle_row_test_passes_to_limit
    (G : ℕ → ℕ → ℕ → ℂ) (A : ℕ → ℕ → ℂ) (K : ℝ)
    (hentry : ∀ j i, Tendsto (fun n => G n j i) atTop (𝓝 (A j i)))
    (hrect : ∀ (n : ℕ) (F I : Finset ℕ) (α : ℕ → ℝ),
      F ⊆ Finset.range n → I ⊆ Finset.range n →
      (∀ i ∈ I, 0 ≤ α i) → (∑ i ∈ I, α i) = 1 →
      ∑ j ∈ F, Real.sqrt (∑ i ∈ I, α i * ‖G n j i‖ ^ 2) ≤ K) :
    ∀ (F I : Finset ℕ) (α : ℕ → ℝ), (∀ i ∈ I, 0 ≤ α i) →
      (∑ i ∈ I, α i) = 1 →
      ∑ j ∈ F, Real.sqrt (∑ i ∈ I, α i * ‖A j i‖ ^ 2) ≤ K := by
  have sumlim (f : ℕ → ℕ → ℝ) (g : ℕ → ℝ)
      (h : ∀ i, Tendsto (f i) atTop (𝓝 (g i))) (s : Finset ℕ) :
      Tendsto (fun n => ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, g i)) := by
    induction s using Finset.induction_on with
    | empty => simpa using (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop))
    | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih
  intro F I α hα hmass
  have hlim : Tendsto
      (fun n => ∑ j ∈ F, Real.sqrt (∑ i ∈ I, α i * ‖G n j i‖ ^ 2))
      atTop (𝓝 (∑ j ∈ F, Real.sqrt (∑ i ∈ I, α i * ‖A j i‖ ^ 2))) := by
    apply sumlim
    intro j
    apply (Real.continuous_sqrt.tendsto _).comp
    apply sumlim
    intro i
    exact tendsto_const_nhds.mul ((hentry j i).norm.pow 2)
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop ((F ∪ I).sup id + 1)] with n hn
  apply hrect n F I α _ _ hα hmass
  · intro j hj
    exact Finset.mem_range.mpr (by
      have h := Finset.le_sup (f := id) (Finset.mem_union_left I hj)
      change j ≤ (F ∪ I).sup id at h
      omega)
  · intro i hi
    exact Finset.mem_range.mpr (by
      have h := Finset.le_sup (f := id) (Finset.mem_union_right F hi)
      change i ≤ (F ∪ I).sup id at h
      omega)

-- g₀(t)=0, gₙ₊₁(t)=gₙ(t)+(t²−gₙ(t)²)/2.
-- For a=|t|, eₙ=a−gₙ(t) satisfies the recurrence below.
theorem coupled_abs_polynomial_error (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (e : ℕ → ℝ) (he : e 0 = a)
    (hstep : ∀ n, e (n + 1) = e n * (1 - a + e n / 2)) :
    ∀ n : ℕ, 0 ≤ e n ∧ e n ≤ a ∧ e n ≤ 2 / ((n : ℝ) + 2) := by
  intro n
  induction n with
  | zero => simpa [he] using And.intro ha (And.intro (le_refl a) ha')
  | succ n ih =>
    obtain ⟨hl, hm, hu⟩ := ih
    let r : ℝ := 2 / ((n : ℝ) + 2)
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hr : r ≤ 1 := by
      apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 2)).mpr
      linarith
    have her : e n ≤ r := hu
    have hfactor : 0 ≤ 1 - a + e n / 2 := by linarith
    have hfactor' : 1 - a + e n / 2 ≤ 1 := by linarith
    rw [hstep]
    refine ⟨mul_nonneg hl hfactor, (mul_le_of_le_one_right hl hfactor').trans hm, ?_⟩
    calc
      _ ≤ e n * (1 - e n / 2) := mul_le_mul_of_nonneg_left (by linarith) hl
      _ ≤ r * (1 - r / 2) := by
        have hprod := mul_nonneg (sub_nonneg.mpr her)
          (show 0 ≤ 1 - (r + e n) / 2 by linarith)
        nlinarith
      _ ≤ _ := by
        dsimp [r]
        push_cast
        field_simp [show (n : ℝ) + 2 ≠ 0 by positivity,
          show (n : ℝ) + 1 + 2 ≠ 0 by positivity] <;> nlinarith
```

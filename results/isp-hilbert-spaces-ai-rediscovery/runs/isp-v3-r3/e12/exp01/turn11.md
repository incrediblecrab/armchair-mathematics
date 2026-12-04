```lean
open Filter Topology in
theorem notP_of_bounded_polynomial_transfer
    {X H : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [TopologicalSpace.SeparableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hdim : ¬ FiniteDimensional ℂ X)
    (S : X →L[ℂ] X) (T : H →L[ℂ] H)
    (J : X →L[ℂ] H) (B : H →L[ℂ] X)
    (hS : ∀ N : Submodule ℂ X, IsClosed (N : Set X) →
      (∀ x ∈ N, S x ∈ N) → N = ⊥ ∨ N = ⊤)
    (hJ : DenseRange J) (hne : ∃ x : X, J x ≠ 0) (hB : Function.Injective B)
    (hinter : ∀ x : X, J (S x) = T (J x))
    (p : ℕ → Polynomial ℂ) (Q : ℕ → H →L[ℂ] H)
    (hpoly : ∀ n z, Q n z =
      ∑ k ∈ (p n).support, (p n).coeff k • ((T : H → H)^[k]) z)
    (C : ℝ) (hbound : ∀ n, ‖Q n‖ ≤ C)
    (hcore : ∀ x : X, Tendsto (fun n => Q n (J x)) atTop (𝓝 (J (B (J x))))) :
    ¬ P := by
  let K := LinearMap.ker J.toLinearMap
  have hiK : ∀ x ∈ K, S x ∈ K := by
    intro x hx
    change J x = 0 at hx
    change J (S x) = 0
    rw [hinter, hx, map_zero]
  have hinj : Function.Injective J := by
    rcases hS K J.isClosed_ker hiK with hk | hk
    · exact LinearMap.ker_eq_bot.mp hk
    · obtain ⟨x, hx⟩ := hne
      exact (hx (show x ∈ K by rw [hk]; trivial)).elim
  have hinf : ¬ FiniteDimensional ℂ H := fun _ =>
    hdim (FiniteDimensional.of_injective J.toLinearMap hinj)
  haveI : TopologicalSpace.SeparableSpace H := by
    first
    | exact hJ.separableSpace J.continuous
    | exact hJ.separableSpace_of_separableSpace J.continuous
    | obtain ⟨s, hsc, hsd⟩ := TopologicalSpace.exists_countable_dense X
      refine ⟨⟨J '' s, hsc.image _, ?_⟩⟩
      intro z
      apply closure_minimal _ isClosed_closure (hJ z)
      rintro _ ⟨x, rfl⟩
      exact J.continuous.continuousAt.mem_closure_image (hsd x)
  let L := J.comp B
  have hlim (z : H) : Tendsto (fun n => Q n z) atTop (𝓝 (L z)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let d := C + ‖L‖ + 1
    have hC : 0 ≤ C := (norm_nonneg (Q 0)).trans (hbound 0)
    have hd : 0 < d := by dsimp [d]; positivity
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Metric.mem_closure_iff.mp (hJ z)
      (ε / (2 * d)) (div_pos hε (by positivity))
    have hx' : ‖z - J x‖ < ε / (2 * d) := by
      simpa only [dist_eq_norm, norm_sub_rev] using hx
    have herr : d * ‖z - J x‖ < ε / 2 := by
      have hh := (lt_div_iff₀ (by positivity : 0 < 2 * d)).mp hx'
      linarith
    filter_upwards [Metric.tendsto_nhds.mp (hcore x) (ε / 2) (half_pos hε)] with n hn
    change dist (Q n (J x)) (L (J x)) < ε / 2 at hn
    rw [dist_eq_norm] at hn ⊢
    have hQz : ‖Q n (z - J x)‖ ≤ C * ‖z - J x‖ :=
      ((Q n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hbound n) (norm_nonneg _))
    calc
      _ = ‖Q n (z - J x) + (Q n (J x) - L (J x)) - L (z - J x)‖ := by
        congr 1
        rw [map_sub, map_sub]
        abel
      _ ≤ ‖Q n (z - J x)‖ + ‖Q n (J x) - L (J x)‖ + ‖L (z - J x)‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ C * ‖z - J x‖ + ‖Q n (J x) - L (J x)‖ + ‖L‖ * ‖z - J x‖ :=
        add_le_add (add_le_add hQz le_rfl) (L.le_opNorm _)
      _ < ε := by dsimp [d] at herr; nlinarith [norm_nonneg (z - J x)]
  intro hP
  obtain ⟨M, hc, hbot, htop, hi⟩ := hP H hinf T
  let N := M.comap J.toLinearMap
  have hiN : ∀ x ∈ N, S x ∈ N := by
    intro x hx
    change J (S x) ∈ M
    rw [hinter]
    exact hi _ hx
  rcases hS N (hc.preimage J.continuous) hiN with hn | hn
  · apply hbot
    apply le_antisymm _ bot_le
    intro z hz
    have ho := orbitClosure_le_of_invariant T z M hc hi hz
    have hQ (n : ℕ) : Q n z ∈ M := by
      rw [hpoly]
      exact M.sum_mem fun k _ => M.smul_mem _ (ho (iterate_mem_orbitClosure T z k))
    have hbz : B z ∈ N := hc.mem_of_tendsto (hlim z) (Eventually.of_forall hQ)
    rw [hn] at hbz
    exact hB ((show B z = 0 from hbz).trans (map_zero B).symm)
  · apply htop
    apply le_antisymm le_top
    have hr : Set.range J ⊆ (M : Set H) := by
      rintro _ ⟨x, rfl⟩
      exact (show x ∈ N by rw [hn]; trivial)
    exact fun z _ => closure_minimal hr hc (hJ z)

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
  intro F I α hα hmass
  have hlim : Tendsto
      (fun n => ∑ j ∈ F, Real.sqrt (∑ i ∈ I, α i * ‖G n j i‖ ^ 2))
      atTop (𝓝 (∑ j ∈ F, Real.sqrt (∑ i ∈ I, α i * ‖A j i‖ ^ 2))) := by
    apply tendsto_finset_sum
    intro j _
    apply Real.continuous_sqrt.continuousAt.tendsto.comp
    apply tendsto_finset_sum
    intro i _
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
```

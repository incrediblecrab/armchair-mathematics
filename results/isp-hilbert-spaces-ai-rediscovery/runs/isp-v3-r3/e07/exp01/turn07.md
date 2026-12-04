```lean
abbrev ShiftSeq (E : Type) [NormedAddCommGroup E] := ↥(lp (fun _ : ℕ => E) 2)

theorem shift_coefficient_model
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (hdim : ¬ FiniteDimensional ℂ H) :
    Nonempty (H ≃ₗᵢ[ℂ] ShiftSeq ℂ) := by
  classical
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ H
  have far {i j : w} (h : i ≠ j) : 1 ≤ dist (b i) (b j) := by
    have hs : dist (b i) (b j) ^ 2 = 2 := by
      rw [dist_eq_norm, norm_sub_sq (𝕜 := ℂ)]
      simp [b.orthonormal.1, b.orthonormal.2 h] <;> norm_num
    nlinarith [dist_nonneg (x := b i) (y := b j)]
  obtain ⟨d, hd⟩ : ∃ d : ℕ → H, DenseRange d := by exact?
  have near (i : w) : ∃ n : ℕ, dist (b i) (d n) < 1 / 3 := by
    obtain ⟨n, hn⟩ := (Metric.denseRange_iff.mp hd) (b i) (1 / 3) (by norm_num)
    exact ⟨n, by first | exact hn | simpa only [dist_comm] using hn⟩
  choose k hk using near
  have kinj : Function.Injective k := by
    intro i j heq
    by_contra hij
    have hi := hk i
    rw [heq] at hi
    have hj := hk j
    rw [dist_comm] at hj
    linarith [far hij, dist_triangle (b i) (d (k j)) (b j)]
  haveI : Countable w := by first | exact kinj.countable | exact?
  haveI : Infinite w := by
    rcases finite_or_infinite w with hf | hi
    · letI : Fintype w := Fintype.ofFinite w
      exact False.elim (hdim (FiniteDimensional.of_fintype_basis b.toOrthonormalBasis.toBasis))
    · exact hi
  let q : ℕ ≃ w := Classical.choice (nonempty_equiv_of_countable (α := ℕ) (β := w))
  have hr : Set.range (fun n : ℕ => b (q n)) = Set.range b := by
    ext x
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨q n, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨q.symm i, congrArg b (q.apply_symm_apply i)⟩
  have ho : Orthonormal ℂ (fun n : ℕ => b (q n)) :=
    b.orthonormal.comp q q.injective
  apply Nonempty.intro
  apply HilbertBasis.repr
  apply HilbertBasis.mk ho
  rw [hr, b.dense_span]

theorem shift_separable
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace.SeparableSpace E] :
    TopologicalSpace.SeparableSpace (ShiftSeq E) := by
  classical
  let F (s : Finset ℕ) (d : ℕ → E) : ShiftSeq E :=
    ∑ i ∈ s, (lp.singleContinuousLinearMap ℂ (fun _ : ℕ => E) 2 i) (d i)
  have hc (s : Finset ℕ) : Continuous (F s) := by
    dsimp only [F]
    fun_prop
  let U := ⋃ s : Finset ℕ, Set.range (F s)
  have hs : TopologicalSpace.IsSeparable U := by
    apply TopologicalSpace.isSeparable_iUnion.mpr
    intro s
    have h := (TopologicalSpace.isSeparable_univ_iff.mpr
      (inferInstance : TopologicalSpace.SeparableSpace (ℕ → E))).image (hc s)
    simpa only [Set.image_univ] using h
  have hall : closure U = Set.univ := by
    apply Set.eq_univ_of_forall
    intro v
    apply mem_closure_of_tendsto (lp.hasSum_single (p := 2) (by norm_num) v)
    apply Filter.Eventually.of_forall
    intro s
    exact Set.mem_iUnion.mpr ⟨s, ⟨fun i => v i, rfl⟩⟩
  exact TopologicalSpace.isSeparable_univ_iff.mp (hall ▸ hs.closure)

#check ContinuousLinearMap.restrict
#check IsClosed.isClosedEmbedding_subtypeVal
#check Submodule.map_subtype_inj
#check Submodule.map_subtype_top
#check Submodule.mem_span_singleton
#check Module.End.HasEigenvector.apply_eq_smul
#check FiniteDimensional.of_surjective
#check Submodule.finiteDimensional_span_singleton
```

import Mathlib

namespace Problem

def P : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H], ¬ FiniteDimensional ℂ H → ∀ T : H →L[ℂ] H,
  ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧ ∀ x ∈ M, T x ∈ M


open Filter Set Topology
open scoped BigOperators

theorem finite_basis_energy {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ℕ ℂ H) (a : ℕ → ℂ) (s : Finset ℕ) :
    ‖∑ i ∈ s, a i • b i‖ ^ 2 = ∑ i ∈ s, ‖a i‖ ^ 2 := by
  classical
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), sum_inner]
  change (∑ i ∈ s, inner ℂ (a i • b i) (∑ j ∈ s, a j • b j)).re = _
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have he : inner ℂ (a i • b i) (∑ j ∈ s, a j • b j) =
      inner ℂ (a i • b i) (a i • b i) := by
    conv_lhs => rw [inner_smul_left, b.orthonormal.inner_right_sum a hi]
    rw [inner_smul_left, inner_smul_right, (orthonormal_iff_ite.mp b.orthonormal) i i]
    simp
  calc
    _ = (inner ℂ (a i • b i) (a i • b i)).re := congrArg Complex.re he
    _ = ‖a i • b i‖ ^ 2 :=
      (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (a i • b i)).symm
    _ = _ := by rw [norm_smul, b.orthonormal.norm_eq_one i, mul_one]

theorem weighted_unit_closed {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ℕ ℂ H) (w : ℕ → ℝ) (C : ℝ) :
    IsClosed {x : H | ‖x‖ = 1 ∧ ∀ s : Finset ℕ,
      ∑ i ∈ s, w i * ‖(b.repr x) i‖ ^ 2 ≤ C} := by
  have heq : {x : H | ‖x‖ = 1 ∧ ∀ s : Finset ℕ,
      ∑ i ∈ s, w i * ‖(b.repr x) i‖ ^ 2 ≤ C} =
      {x : H | ‖x‖ = 1} ∩ ⋂ s : Finset ℕ,
        {x : H | ∑ i ∈ s, w i * ‖(b.repr x) i‖ ^ 2 ≤ C} := by
    ext x
    simp
  rw [heq]
  refine (isClosed_eq continuous_norm continuous_const).inter (isClosed_iInter fun s => ?_)
  apply isClosed_le _ continuous_const
  simp_rw [HilbertBasis.repr_apply_apply]
  fun_prop

theorem weighted_prefix_error {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ℕ ℂ H) (x : H) {w : ℕ → ℝ} (hw : Monotone w)
    {C : ℝ} (hx : ∀ s : Finset ℕ, ∑ i ∈ s, w i * ‖(b.repr x) i‖ ^ 2 ≤ C)
    (N : ℕ) (hN : 0 < w N) :
    ‖x - ∑ i ∈ Finset.range N, (b.repr x) i • b i‖ ^ 2 ≤ C / w N := by
  classical
  let a : ℕ → ℂ := fun i => (b.repr x) i
  have hu : Tendsto (fun s : Finset ℕ => ∑ i ∈ s, a i • b i) atTop (𝓝 x) :=
    b.hasSum_repr x
  apply le_of_tendsto ((hu.sub_const _).norm.pow 2)
  filter_upwards [eventually_ge_atTop (Finset.range N)] with s hs
  have heq : (∑ i ∈ s \ Finset.range N, a i • b i) =
      (∑ i ∈ s, a i • b i) - ∑ i ∈ Finset.range N, a i • b i :=
    eq_sub_iff_add_eq.mpr (Finset.sum_sdiff hs)
  change ‖(∑ i ∈ s, a i • b i) - ∑ i ∈ Finset.range N, a i • b i‖ ^ 2 ≤ _
  rw [← heq, finite_basis_energy]
  apply (le_div_iff₀ hN).mpr
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum fun i hi => ?_).trans (hx _)
  rw [mul_comm (‖a i‖ ^ 2)]
  have hiN : N ≤ i := by simpa using (Finset.mem_sdiff.mp hi).2
  exact mul_le_mul_of_nonneg_right (hw hiN) (sq_nonneg _)

theorem compact_of_uniform_prefix_approximation {H : Type}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (S : Set H) (hclosed : IsClosed S) (R : ℝ)
    (hR : ∀ x ∈ S, ‖x‖ ≤ R)
    (hprefix : ∀ δ : ℝ, 0 < δ → ∃ F : Submodule ℂ H,
      FiniteDimensional ℂ F ∧ ∀ x ∈ S, ∃ y : F, dist x (y : H) < δ) :
    IsCompact S := by
  refine isCompact_iff_totallyBounded_isComplete.mpr ⟨?_, hclosed.isComplete⟩
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  obtain ⟨F, hF, happ⟩ := hprefix (ε / 2) (half_pos hε)
  let : FiniteDimensional ℂ F := hF
  let K : Set H := F.subtypeL '' Metric.closedBall (0 : F) (R + ε / 2)
  have hK : IsCompact K :=
    (isCompact_closedBall (0 : F) _).image F.subtypeL.continuous
  obtain ⟨t, ht, hcover⟩ :=
    Metric.totallyBounded_iff.mp hK.totallyBounded (ε / 2) (half_pos hε)
  refine ⟨t, ht, ?_⟩
  intro x hx
  obtain ⟨y, hy⟩ := happ x hx
  have hyK : (y : H) ∈ K := by
    refine ⟨y, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖(y : H)‖ ≤ _
    have htri := norm_add_le ((y : H) - x) x
    rw [sub_add_cancel] at htri
    rw [dist_comm, dist_eq_norm] at hy
    linarith [hR x hx]
  have hmem := hcover hyK
  simp only [Set.mem_iUnion] at hmem ⊢
  obtain ⟨z, hz, hyz⟩ := hmem
  refine ⟨z, hz, ?_⟩
  rw [Metric.mem_ball] at hyz ⊢
  linarith [dist_triangle x (y : H) z]

theorem weighted_unit_compact {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : Monotone w) (hlim : Tendsto w atTop atTop) (C : ℝ) :
    IsCompact {x : H | ‖x‖ = 1 ∧ ∀ s : Finset ℕ,
      ∑ i ∈ s, w i * ‖(b.repr x) i‖ ^ 2 ≤ C} := by
  classical
  apply compact_of_uniform_prefix_approximation _ (weighted_unit_closed b w C) 1
    (fun x hx => hx.1.le)
  intro δ hδ
  obtain ⟨N, hN⟩ := (hlim.eventually (eventually_gt_atTop (max 0 (C / δ ^ 2)))).exists
  have hpos : 0 < w N := lt_of_le_of_lt (le_max_left _ _) hN
  have hdiv : C / δ ^ 2 < w N := lt_of_le_of_lt (le_max_right _ _) hN
  have hsmall : C / w N < δ ^ 2 := (div_lt_iff₀ hpos).mpr
    (by simpa [mul_comm] using (div_lt_iff₀ (sq_pos_of_pos hδ)).mp hdiv)
  let F := Submodule.span ℂ (b '' (↑(Finset.range N) : Set ℕ))
  refine ⟨F, FiniteDimensional.span_of_finite ℂ ((Finset.range N).finite_toSet.image b), ?_⟩
  intro x hx
  let y := ∑ i ∈ Finset.range N, (b.repr x) i • b i
  have hy : y ∈ F := F.sum_mem fun i hi =>
    F.smul_mem _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  refine ⟨⟨y, hy⟩, ?_⟩
  rw [dist_eq_norm]
  change ‖x - y‖ < δ
  by_contra! hle
  exact (not_le_of_gt ((weighted_prefix_error b x hw hx.2 N hpos).trans_lt hsmall))
    (pow_le_pow_left₀ hδ.le hle 2)



end Problem

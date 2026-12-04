```lean
theorem simultaneous_kernel_compression
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (B : Y →L[ℂ] X) (R : ℕ → Y →L[ℂ] Y)
    (hker : ∀ i y, B y = 0 → B (R i y) = 0) :
    ∃ (Z : Submodule ℂ Y) (Q : Y →L[ℂ] Z) (B' : Z →L[ℂ] X)
        (R' : ℕ → Z →L[ℂ] Z),
      IsClosed (Z : Set Y) ∧ Function.Surjective Q ∧ Function.Injective B' ∧
      (∀ y, B' (Q y) = B y) ∧ (∀ i y, R' i (Q y) = Q (R i y)) ∧
      ∀ i, ‖R' i‖ ≤ ‖Q‖ * ‖R i‖ := by
  let K := LinearMap.ker B.toLinearMap
  haveI : IsClosed (K : Set Y) := B.isClosed_ker
  letI : CompleteSpace K := IsClosed.completeSpace_coe
  let Q : Y →L[ℂ] ↥Kᗮ := Kᗮ.orthogonalProjectionOnto
  let B' : ↥Kᗮ →L[ℂ] X := B.comp Kᗮ.subtypeL
  let R' (i : ℕ) : ↥Kᗮ →L[ℂ] ↥Kᗮ := (Q.comp (R i)).comp Kᗮ.subtypeL
  have resid (y : Y) : y - (Q y : Y) ∈ K := by
    have hm := Submodule.sub_starProjection_mem_orthogonal (K := Kᗮ) y
    change y - (Q y : Y) ∈ Kᗮᗮ at hm
    simpa using hm
  have hsur : Function.Surjective Q := by
    intro z
    refine ⟨z.val, ?_⟩
    change Kᗮ.orthogonalProjectionOnto (z : Y) = z
    first | solve_by_elim | solve | simp | exact?
  have hinj : Function.Injective B' := by
    intro u v huv
    apply Subtype.ext
    apply sub_eq_zero.mp
    change B u.val = B v.val at huv
    have hk : B (u.val - v.val) = 0 := by rw [map_sub, huv, sub_self]
    have hm : u.val - v.val ∈ K ⊓ Kᗮ :=
      ⟨hk, Kᗮ.sub_mem u.property v.property⟩
    rw [K.inf_orthogonal_eq_bot] at hm
    exact hm
  have hBQ (y : Y) : B' (Q y) = B y := by
    have h : B (y - (Q y : Y)) = 0 := resid y
    rw [map_sub, sub_eq_zero] at h
    exact h.symm
  refine ⟨Kᗮ, Q, B', R', K.isClosed_orthogonal, hsur, hinj, hBQ, ?_, ?_⟩
  · intro i y
    apply hinj
    change B' (Q (R i (Q y : Y))) = B' (Q (R i y))
    rw [hBQ, hBQ]
    have h := hker i _ (show B (y - (Q y : Y)) = 0 from resid y)
    rw [map_sub, map_sub, sub_eq_zero] at h
    exact h.symm
  · intro i
    apply (R' i).opNorm_le_bound (M := ‖Q‖ * ‖R i‖)
      (mul_nonneg (norm_nonneg Q) (norm_nonneg (R i)))
    intro z
    calc
      ‖R' i z‖ ≤ ‖Q‖ * ‖R i z.val‖ := Q.le_opNorm _
      _ ≤ ‖Q‖ * (‖R i‖ * ‖z‖) :=
        mul_le_mul_of_nonneg_left ((R i).le_opNorm z.val) (norm_nonneg Q)
      _ = _ := (mul_assoc ..).symm

open Filter Topology in
theorem norm_cauchy_of_dense_core_increments
    {X H : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (J : X →L[ℂ] H) (hJ : DenseRange J) (Q : ℕ → H →L[ℂ] H)
    (b : ℕ → ℝ) (hb : Summable b) (hpos : ∀ n, 0 ≤ b n)
    (hinc : ∀ n x, ‖(Q (n + 1) - Q n) (J x)‖ ≤ b n * ‖J x‖) :
    CauchySeq Q := by
  let D (n : ℕ) := Q (n + 1) - Q n
  have hD (n : ℕ) : ‖D n‖ ≤ b n := by
    apply (D n).opNorm_le_bound (hpos n)
    have hclosed : IsClosed {z : H | ‖D n z‖ ≤ b n * ‖z‖} :=
      isClosed_le (D n).continuous.norm (continuous_const.mul continuous_norm)
    have hr : Set.range J ⊆ {z : H | ‖D n z‖ ≤ b n * ‖z‖} := by
      rintro _ ⟨x, rfl⟩
      exact hinc n x
    exact fun z => closure_minimal hr hclosed (hJ z)
  have hs : Summable D := Summable.of_norm_bounded hb hD
  have htel (n : ℕ) : Q 0 + ∑ i ∈ Finset.range n, D i = Q n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih]
      dsimp [D]
      abel
  have hlim := (tendsto_const_nhds (x := Q 0)).add hs.hasSum.tendsto_sum_nat
  exact (show Tendsto Q atTop (𝓝 (Q 0 + ∑' i, D i)) by
    simpa only [htel] using hlim).cauchySeq
```

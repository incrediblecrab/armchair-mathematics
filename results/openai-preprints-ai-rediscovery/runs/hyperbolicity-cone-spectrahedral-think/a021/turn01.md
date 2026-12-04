```lean
open scoped RealInnerProductSpace BigOperators Topology
open Filter

private theorem profile_norm_expand {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (t : ℝ) (u w : E) :
    ‖t • u + w‖ ^ 2 =
      t ^ 2 * ‖u‖ ^ 2 + (2 * t) * ⟪u, w⟫_ℝ + ‖w‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm w u] <;> ring

private theorem profile_contact {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (B : ι → E →ₗ[ℝ] F) (a : ι → ℝ) (r : ℝ) (u w : E)
    (hl : ∀ v : E, r * ‖v‖ ^ 2 ≤ ∑ i, a i * ‖B i v‖ ^ 2)
    (he : r * ‖u‖ ^ 2 = ∑ i, a i * ‖B i u‖ ^ 2) :
    (∑ i, a i * ⟪B i u, B i w⟫_ℝ) = r * ⟪u, w⟫_ℝ := by
  let b := (∑ i, a i * ⟪B i u, B i w⟫_ℝ) - r * ⟪u, w⟫_ℝ
  let D := (∑ i, a i * ‖B i w‖ ^ 2) - r * ‖w‖ ^ 2
  have alg (t : ℝ) :
      (∑ i, a i * ‖B i (t • u + w)‖ ^ 2) - r * ‖t • u + w‖ ^ 2 =
        t * (2 * b) + D := by
    have term (i : ι) :
        a i * ‖B i (t • u + w)‖ ^ 2 =
          t ^ 2 * (a i * ‖B i u‖ ^ 2) +
          (2 * t) * (a i * ⟪B i u, B i w⟫_ℝ) + a i * ‖B i w‖ ^ 2 := by
      rw [map_add, map_smul, profile_norm_expand]
      ring
    simp only [term, Finset.sum_add_distrib, ← Finset.mul_sum, ← he,
      profile_norm_expand, b, D] <;> ring
  by_contra hn
  have hb : 2 * b ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr hn)
  have h := sub_nonneg.mpr (hl ((-(D + 1) / (2 * b)) • u + w))
  rw [alg, div_mul_cancel₀ _ hb] at h
  linarith

/-- A pencil-size-independent obstruction for the least-root function.
At the sample points `x n`, `d n` is the unique touching linear upper bound.
The uniform two-point gap rules out every finite-dimensional Gram pencil
whose Rayleigh minimum equals the function, even just requiring attainment
at the sample points. -/
theorem rayleigh_profile_packing_obstruction {ι : Type*} [Fintype ι]
    (f : (ι → ℝ) → ℝ) (x d : ℕ → ι → ℝ)
    (hunique : ∀ (n : ℕ) (a : ι → ℝ),
      (∀ y : ι → ℝ, f y ≤ ∑ i, y i * a i) →
      f (x n) = ∑ i, x n i * a i → a = d n)
    (hdist : Function.Injective (fun n => f (x n)))
    {c : ℝ} (hc : c < 1)
    (hgap : ∀ m n : ℕ, m < n →
      (∑ i, |x m i - x n i| * (Real.sqrt (d m i) * Real.sqrt (d n i))) ≤
        c * |f (x m) - f (x n)|)
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (B : ι → E →ₗ[ℝ] F) :
    ¬ ((∀ (y : ι → ℝ) (u : E), f y * ‖u‖ ^ 2 ≤ ∑ i, y i * ‖B i u‖ ^ 2) ∧
       ∀ n : ℕ, ∃ u : E, ‖u‖ = 1 ∧ f (x n) = ∑ i, x n i * ‖B i u‖ ^ 2) := by
  classical
  rintro ⟨hl, hm⟩
  choose v hv he using hm
  have hd (n : ℕ) : (fun i => ‖B i (v n)‖ ^ 2) = d n := by
    refine hunique n _ (fun y => ?_) (he n)
    simpa only [hv n, one_pow, mul_one] using hl y (v n)
  have hsqrt (n : ℕ) (i : ι) : Real.sqrt (d n i) = ‖B i (v n)‖ := by
    rw [← congrFun (hd n) i]
    exact Real.sqrt_sq (norm_nonneg _)
  have contact (m n : ℕ) :
      (∑ i, x m i * ⟪B i (v m), B i (v n)⟫_ℝ) = f (x m) * ⟪v m, v n⟫_ℝ :=
    profile_contact B (x m) (f (x m)) (v m) (v n) (hl (x m))
      (by simpa [hv m] using he m)
  have cross {m n : ℕ} (hmn : m < n) : ⟪v m, v n⟫_ℝ ≤ c := by
    have flip : (∑ i, x n i * ⟪B i (v m), B i (v n)⟫_ℝ) =
        f (x n) * ⟪v m, v n⟫_ℝ := by
      calc
        _ = ∑ i, x n i * ⟪B i (v n), B i (v m)⟫_ℝ := by
          apply Finset.sum_congr rfl
          intro i _
          rw [real_inner_comm (B i (v m)) (B i (v n))]
        _ = f (x n) * ⟪v n, v m⟫_ℝ := contact n m
        _ = _ := by rw [real_inner_comm (v m) (v n)]
    have diff : (f (x m) - f (x n)) * ⟪v m, v n⟫_ℝ =
        ∑ i, (x m i - x n i) * ⟪B i (v m), B i (v n)⟫_ℝ := by
      simp only [sub_mul, Finset.sum_sub_distrib, contact m n, flip]
    have bound :
        |f (x m) - f (x n)| * |⟪v m, v n⟫_ℝ| ≤ c * |f (x m) - f (x n)| := calc
      _ = |∑ i, (x m i - x n i) * ⟪B i (v m), B i (v n)⟫_ℝ| := by
        rw [← abs_mul, diff]
      _ ≤ ∑ i, |(x m i - x n i) * ⟪B i (v m), B i (v n)⟫_ℝ| := by
        simpa only [Real.norm_eq_abs] using norm_sum_le (Finset.univ : Finset ι)
          (fun i => (x m i - x n i) * ⟪B i (v m), B i (v n)⟫_ℝ)
      _ ≤ ∑ i, |x m i - x n i| * (Real.sqrt (d m i) * Real.sqrt (d n i)) := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul, hsqrt, hsqrt]
        exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
      _ ≤ _ := hgap m n hmn
    have hp : 0 < |f (x m) - f (x n)| :=
      abs_pos.mpr (sub_ne_zero.mpr (fun h => hmn.ne (hdist h)))
    apply (le_abs_self _).trans
    by_contra! h
    nlinarith only [bound, mul_pos hp (sub_pos.mpr h)]
  have hS (n : ℕ) : v n ∈ Metric.sphere (0 : E) 1 := by
    simpa [Metric.mem_sphere] using hv n
  obtain ⟨z, hz, φ, hφ, ht⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq hS
  have hz1 : ‖z‖ = 1 := by simpa [Metric.mem_sphere] using hz
  have right (a : E) : Continuous (fun w : E => ⟪a, w⟫_ℝ) := by fun_prop
  have left (a : E) : Continuous (fun w : E => ⟪w, a⟫_ℝ) := by fun_prop
  have hzle (j : ℕ) : ⟪v (φ j), z⟫_ℝ ≤ c := by
    apply le_of_tendsto (((right (v (φ j))).tendsto z).comp ht)
    filter_upwards [Filter.eventually_gt_atTop j] with k hk
    exact cross (hφ hk)
  have hself : ⟪z, z⟫_ℝ ≤ c :=
    le_of_tendsto (((left z).tendsto z).comp ht) (Filter.Eventually.of_forall hzle)
  rw [real_inner_self_eq_norm_sq, hz1, one_pow] at hself
  exact (not_le_of_gt hc) hself
```

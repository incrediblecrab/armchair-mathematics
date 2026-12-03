```lean
open scoped RealInnerProductSpace

/-- A sample test for a lower bound on pencil rank. For a PSD pencil on a
boundary graph, `z s` is the normalized feature vector for the distinguished
coefficient and `g i s` is the feature vector for coefficient `i` on the same
kernel vector. The packing test uses only the sample coordinates, boundary
values and feature norms, not the unknown off-diagonal Gram entries. -/
theorem graph_sample_packing_independent
    {S ι E F : Type} [Fintype S] [DecidableEq S] [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (x : S → ι → ℝ) (f : S → ℝ) (d : S → ι → ℝ)
    (z : S → E) (g : ι → S → F)
    (hz : ∀ s, ‖z s‖ = 1) (hg : ∀ i s, ‖g i s‖ = d s i)
    (hgram : ∀ s t, ∑ i, x s i * ⟪g i s, g i t⟫_ℝ =
      f s * ⟪z s, z t⟫_ℝ)
    (a b : S → S → ℝ)
    (hn : ∀ s t, s ≠ t → a s t * f s + b s t * f t = 1)
    (hpack : ∀ s, (∑ t ∈ Finset.univ.erase s, ∑ i,
      |a s t * x s i + b s t * x t i| * (d s i * d t i)) < 1) :
    LinearIndependent ℝ z := by
  classical
  let C (s t : S) := ∑ i, |a s t * x s i + b s t * x t i| * (d s i * d t i)
  have overlap (s t : S) (hst : s ≠ t) : |⟪z s, z t⟫_ℝ| ≤ C s t := by
    have hrev : ∑ i, x t i * ⟪g i s, g i t⟫_ℝ = f t * ⟪z s, z t⟫_ℝ := by
      calc
        _ = ∑ i, x t i * ⟪g i t, g i s⟫_ℝ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [real_inner_comm (g i s) (g i t)]
        _ = f t * ⟪z t, z s⟫_ℝ := hgram t s
        _ = _ := by rw [real_inner_comm (z t) (z s)]
    have heq : ∑ i, (a s t * x s i + b s t * x t i) * ⟪g i s, g i t⟫_ℝ =
        ⟪z s, z t⟫_ℝ := by
      calc
        _ = a s t * (∑ i, x s i * ⟪g i s, g i t⟫_ℝ) +
            b s t * (∑ i, x t i * ⟪g i s, g i t⟫_ℝ) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        _ = (a s t * f s + b s t * f t) * ⟪z s, z t⟫_ℝ := by
          rw [hgram s t, hrev]
          ring
        _ = _ := by rw [hn s t hst, one_mul]
    rw [← heq]
    calc
      _ ≤ ∑ i, |(a s t * x s i + b s t * x t i) * ⟪g i s, g i t⟫_ℝ| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ C s t := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul, ← hg i s, ← hg i t]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        first
        | exact abs_real_inner_le_norm _ _
        | simpa only [Real.norm_eq_abs] using norm_inner_le_norm (g i s) (g i t)
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  suffices hall : ∀ k, c k = 0 by
    first | exact hall | exact funext hall
  intro k
  by_contra hk
  obtain ⟨s, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset S)
    (fun j => |c j|) ⟨k, Finset.mem_univ _⟩
  have hpos : 0 < |c s| := (abs_pos.mpr hk).trans_le (hmax k (Finset.mem_univ _))
  have hzero : (∑ t, c t * ⟪z s, z t⟫_ℝ) = 0 := by
    have h := congrArg (fun w : E => ⟪z s, w⟫_ℝ) hc
    simpa [inner_sum, real_inner_smul_right, mul_comm] using h
  have hdiag : ⟪z s, z s⟫_ℝ = 1 := by simp [real_inner_self_eq_norm_sq, hz]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ s), hdiag, mul_one] at hzero
  have hneg : c s = -(∑ t ∈ Finset.univ.erase s, c t * ⟪z s, z t⟫_ℝ) := by
    linarith only [hzero]
  have himpossible : |c s| < |c s| := calc
    |c s| = |∑ t ∈ Finset.univ.erase s, c t * ⟪z s, z t⟫_ℝ| :=
      (congrArg abs hneg).trans (abs_neg _)
    _ ≤ ∑ t ∈ Finset.univ.erase s, |c t * ⟪z s, z t⟫_ℝ| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t ∈ Finset.univ.erase s, |c s| * C s t := by
      apply Finset.sum_le_sum
      intro t ht
      rw [abs_mul]
      exact mul_le_mul (hmax t (Finset.mem_univ _))
        (overlap s t (Ne.symm (Finset.ne_of_mem_erase ht))) (abs_nonneg _) (abs_nonneg _)
    _ = |c s| * ∑ t ∈ Finset.univ.erase s, C s t := (Finset.mul_sum ..).symm
    _ < |c s| := by simpa only [C, mul_one] using mul_lt_mul_of_pos_left (hpack s) hpos
  exact (lt_irrefl _ himpossible)
```

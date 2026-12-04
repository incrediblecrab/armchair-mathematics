```lean
open Filter Topology in
theorem common_invariant_of_scaled_adjoint_decay
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : ℕ → H →L[ℂ] H) (u : ℕ → H) (f a : H) (hf : f ≠ 0)
    (C δ : ℝ) (hδ : 0 < δ)
    (hb : ∀ n, ‖A n (u n)‖ ≤ C)
    (ha : ∀ n, δ ≤ ‖inner ℂ a (A n (u n))‖)
    (hdec : Tendsto (fun n => ‖(A n).adjoint f‖ * ‖u n‖) atTop (𝓝 0)) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ T : H →L[ℂ] H, (∀ n x, T (A n x) = A n (T x)) →
        ∀ x ∈ M, T x ∈ M := by
  let good (S : H →L[ℂ] H) : Prop := ∀ n x, S (A n x) = A n (S x)
  let D : Submodule ℂ H :=
    { carrier := {y | ∀ S : H →L[ℂ] H, good S →
          Tendsto (fun n => inner ℂ y (S (A n (u n)))) atTop (𝓝 0)}
      zero_mem' := by
        intro S _
        simpa only [inner_zero_left] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
      add_mem' := by
        intro v w hv hw S hS
        simpa only [inner_add_left, add_zero] using (hv S hS).add (hw S hS)
      smul_mem' := by
        intro c y hy S hS
        simpa only [inner_smul_left, mul_zero] using
          (show Tendsto (fun _ : ℕ => starRingEnd ℂ c) atTop (𝓝 (starRingEnd ℂ c))
            from tendsto_const_nhds).mul (hy S hS) }
  have hfD : f ∈ (D : Set H) := by
    intro S hS
    have hbound (n : ℕ) : ‖inner ℂ f (S (A n (u n)))‖ ≤
        (‖(A n).adjoint f‖ * ‖u n‖) * ‖S‖ := calc
      _ = ‖inner ℂ ((A n).adjoint f) (S (u n))‖ := by
        rw [hS n (u n), (A n).adjoint_inner_left]
      _ ≤ ‖(A n).adjoint f‖ * ‖S (u n)‖ := norm_inner_le_norm _ _
      _ ≤ ‖(A n).adjoint f‖ * (‖S‖ * ‖u n‖) :=
        mul_le_mul_of_nonneg_left (S.le_opNorm _) (norm_nonneg _)
      _ = _ := by ring
    have hzero : Tendsto (fun n => (‖(A n).adjoint f‖ * ‖u n‖) * ‖S‖)
        atTop (𝓝 0) := by
      simpa only [zero_mul] using hdec.mul
        (show Tendsto (fun _ : ℕ => ‖S‖) atTop (𝓝 ‖S‖) from tendsto_const_nhds)
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hzero.eventually (gt_mem_nhds hε)] with n hn
    simpa only [dist_zero_right] using (hbound n).trans_lt hn
  let K := D.topologicalClosure
  have hc : IsClosed (K : Set H) := isClosed_closure
  have hfar : (D : Set H) ⊆ {y : H | δ ≤ ‖a - y‖ * C} := by
    intro y hy
    have ht : Tendsto (fun n => inner ℂ y (A n (u n))) atTop (𝓝 0) :=
      hy (ContinuousLinearMap.id ℂ H) (fun _ _ => rfl)
    have hlim : Tendsto (fun n => ‖a - y‖ * C + ‖inner ℂ y (A n (u n))‖)
        atTop (𝓝 (‖a - y‖ * C)) := by
      simpa only [norm_zero, add_zero] using
        (show Tendsto (fun _ : ℕ => ‖a - y‖ * C) atTop (𝓝 (‖a - y‖ * C))
          from tendsto_const_nhds).add ht.norm
    change δ ≤ ‖a - y‖ * C
    apply ge_of_tendsto hlim
    apply Filter.Eventually.of_forall
    intro n
    calc
      δ ≤ ‖inner ℂ a (A n (u n))‖ := ha n
      _ = ‖inner ℂ (a - y) (A n (u n)) + inner ℂ y (A n (u n))‖ := by
        rw [inner_sub_left, sub_add_cancel]
      _ ≤ ‖inner ℂ (a - y) (A n (u n))‖ + ‖inner ℂ y (A n (u n))‖ := norm_add_le _ _
      _ ≤ _ := add_le_add ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hb n) (norm_nonneg _))) le_rfl
  have hp : K ≠ ⊤ := by
    intro he
    have hm : a ∈ K := by rw [he]; trivial
    have hclosed : IsClosed {y : H | δ ≤ ‖a - y‖ * C} :=
      isClosed_le continuous_const (by fun_prop)
    have hh : δ ≤ ‖a - a‖ * C := closure_minimal hfar hclosed hm
    exact hδ.not_ge (by simpa using hh)
  haveI : IsClosed (K : Set H) := hc
  letI : CompleteSpace K := IsClosed.completeSpace_coe
  refine ⟨Kᗮ, K.isClosed_orthogonal, fun he => hp (Submodule.orthogonal_eq_bot_iff.mp he),
    ?_, ?_⟩
  · intro he
    have hm : f ∈ K := subset_closure hfD
    rw [(K.orthogonal_eq_top_iff).mp he] at hm
    exact hf (by simpa using hm)
  · intro T hT x hx
    have hs : (D : Set H) ⊆ T.adjoint ⁻¹' (K : Set H) := by
      intro y hy
      change T.adjoint y ∈ closure (D : Set H)
      apply subset_closure
      intro S hS
      have hg : good (T.comp S) := by
        intro n v
        change T (S (A n v)) = A n (T (S v))
        rw [hS n v, hT n (S v)]
      simpa only [T.adjoint_inner_left, ContinuousLinearMap.comp_apply] using hy (T.comp S) hg
    have hstable : (K : Set H) ⊆ T.adjoint ⁻¹' (K : Set H) :=
      closure_minimal hs (hc.preimage T.adjoint.continuous)
    apply (K.mem_orthogonal _).mpr
    intro w hw
    rw [← T.adjoint_inner_left]
    exact (K.mem_orthogonal _).mp hx _ (hstable hw)
```

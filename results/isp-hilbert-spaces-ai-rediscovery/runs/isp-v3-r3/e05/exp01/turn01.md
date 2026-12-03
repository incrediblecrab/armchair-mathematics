```lean
open Filter Topology

theorem laurent_norm_bound_of_approx_character
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : ℤ → H →L[ℂ] H) (a χ : ℤ → ℂ) (v : ℕ → H)
    (hv : ∀ j, ‖v j‖ = 1)
    (hχ : ∀ n, Tendsto (fun j => U n (v j) - χ n • v j) atTop (𝓝 0))
    (hA : Summable (fun n => a n • U n))
    (ha : Summable (fun n => a n * χ n)) :
    ‖∑' n, a n * χ n‖ ≤ ‖∑' n, a n • U n‖ := by
  classical
  have hfin (s : Finset ℤ) :
      Tendsto (fun j => (∑ n ∈ s, a n • U n) (v j) -
        (∑ n ∈ s, a n * χ n) • v j) atTop (𝓝 0) := by
    induction s using Finset.induction_on with
    | empty =>
      simpa using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : H)) atTop (𝓝 0))
    | insert n s hn ih =>
      have h := ((tendsto_const_nhds (x := a n)).smul (hχ n)).add ih
      simpa only [Finset.sum_insert hn, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, add_smul, add_sub_add_comm,
        smul_sub, smul_smul, smul_zero, zero_add] using h
  have hbound (s : Finset ℤ) :
      ‖∑ n ∈ s, a n * χ n‖ ≤ ‖∑ n ∈ s, a n • U n‖ := by
    let B := ∑ n ∈ s, a n • U n
    let c := ∑ n ∈ s, a n * χ n
    have hd : Tendsto (fun j => ‖B (v j) - c • v j‖) atTop (𝓝 0) := by
      simpa only [norm_zero] using (hfin s).norm
    have hb : Tendsto (fun j => ‖B‖ + ‖B (v j) - c • v j‖) atTop (𝓝 ‖B‖) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := ‖B‖)).add hd
    apply le_of_tendsto_of_tendsto' (tendsto_const_nhds (x := ‖c‖)) hb
    intro j
    calc
      ‖c‖ = ‖c • v j‖ := by rw [norm_smul, hv, mul_one]
      _ = ‖B (v j) - (B (v j) - c • v j)‖ := by congr 1 <;> abel
      _ ≤ ‖B (v j)‖ + ‖B (v j) - c • v j‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add (by simpa only [hv, mul_one] using B.le_opNorm (v j)) le_rfl
  have hs : Tendsto (fun s : Finset ℤ => ∑ n ∈ s, a n * χ n) atTop
      (𝓝 (∑' n, a n * χ n)) := ha.hasSum
  have hU : Tendsto (fun s : Finset ℤ => ∑ n ∈ s, a n • U n) atTop
      (𝓝 (∑' n, a n • U n)) := hA.hasSum
  exact le_of_tendsto_of_tendsto' hs.norm hU.norm hbound

theorem invariant_kernel_of_disjoint_operators
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T F G : H →L[ℂ] H) (hF : F ≠ 0) (hG : G ≠ 0)
    (hFG : F.comp G = 0) (hc : F.comp T = T.comp F) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ x ∈ M, T x ∈ M := by
  refine ⟨LinearMap.ker F.toLinearMap, F.isClosed_ker, ?_, ?_, ?_⟩
  · intro h
    apply hG
    ext x
    have hx : G x ∈ LinearMap.ker F.toLinearMap := DFunLike.congr_fun hFG x
    rw [h] at hx
    simpa using hx
  · intro h
    apply hF
    ext x
    have hx : x ∈ LinearMap.ker F.toLinearMap := by rw [h]; trivial
    exact hx
  · intro x hx
    change F x = 0 at hx
    change F (T x) = 0
    calc
      F (T x) = T (F x) := DFunLike.congr_fun hc x
      _ = 0 := by rw [hx, map_zero]
```

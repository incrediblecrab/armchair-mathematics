```lean
open Filter Topology

noncomputable def endpointMean {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (E : ℕ → ℕ → H →L[ℂ] H) (L : ℕ → ℕ) (n : ℕ) (x : H) : ℝ :=
  (∑ i ∈ Finset.range (L n), ‖E n i x‖) / (L n : ℝ)

-- Direct two-vector test: no extraction of a weak operator limit is needed.
theorem endpointMean_two_vector {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T A : H →L[ℂ] H)
    (hadj : ∀ x y, inner ℂ (T x) y = inner ℂ x (A y))
    (E : ℕ → ℕ → H →L[ℂ] H) (L : ℕ → ℕ) (hL : ∀ n, 0 < L n)
    (hlim : Tendsto (fun n => (L n : ℝ)⁻¹) atTop (𝓝 0))
    (hcontract : ∀ n i x, ‖E n i x‖ ≤ ‖x‖)
    (hshift : ∀ n i x, ‖E n i (A x)‖ ≤ ‖A‖ * ‖E n (i+1) x‖)
    (v w : H) (hv : v ≠ 0)
    (hv0 : Tendsto (fun n => endpointMean E L n v) atTop (𝓝 0))
    (hw : ¬ Tendsto (fun n => endpointMean E L n w) atTop (𝓝 0)) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ x ∈ M, T x ∈ M := by
  let p := endpointMean E L
  have hpos (n : ℕ) : 0 < (L n : ℝ) := by exact_mod_cast hL n
  have hnn (n : ℕ) (x : H) : 0 ≤ p n x := by dsimp [p, endpointMean]; positivity
  have hb (n : ℕ) (x : H) : p n x ≤ ‖x‖ := by
    apply (div_le_iff₀ (hpos n)).mpr
    calc
      _ ≤ ∑ _i ∈ Finset.range (L n), ‖x‖ := Finset.sum_le_sum fun i _ => hcontract n i x
      _ = _ := by simp [nsmul_eq_mul, mul_comm]
  have htri (n : ℕ) (x y : H) : p n (x+y) ≤ p n x + p n y := by
    dsimp only [p, endpointMean]
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (hpos n).le
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [map_add]
    exact norm_add_le _ _
  have hsc (n : ℕ) (c : ℂ) (x : H) : p n (c • x) = ‖c‖ * p n x := by
    dsimp only [p, endpointMean]
    simp only [map_smul, norm_smul, ← Finset.mul_sum]
    ring
  have hstep (n : ℕ) (x : H) : p n (A x) ≤ ‖A‖ * (p n x + (L n : ℝ)⁻¹ * ‖x‖) := by
    let f (i : ℕ) := ‖E n i x‖
    have tel (m : ℕ) : (∑ i ∈ Finset.range m, f (i+1)) + f 0 =
        (∑ i ∈ Finset.range m, f i) + f m := by
      induction m with
      | zero => simp
      | succ m ih => simp only [Finset.sum_range_succ]; linarith
    have hs : (∑ i ∈ Finset.range (L n), f (i+1)) ≤
        (∑ i ∈ Finset.range (L n), f i) + ‖x‖ := by
      have h0 : 0 ≤ f 0 := norm_nonneg _
      have hlast : f (L n) ≤ ‖x‖ := hcontract _ _ _
      linarith [tel (L n)]
    have hsum : (∑ i ∈ Finset.range (L n), ‖E n i (A x)‖) ≤
        ‖A‖ * ((∑ i ∈ Finset.range (L n), f i) + ‖x‖) := calc
      _ ≤ ∑ i ∈ Finset.range (L n), ‖A‖ * f (i+1) :=
        Finset.sum_le_sum fun i _ => hshift n i x
      _ = _ := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (norm_nonneg _)
    calc
      _ ≤ (‖A‖ * ((∑ i ∈ Finset.range (L n), f i) + ‖x‖)) / (L n : ℝ) :=
        div_le_div_of_nonneg_right hsum (hpos n).le
      _ = _ := by dsimp [p, endpointMean, f]; ring
  let N : Submodule ℂ H :=
    { carrier := {x | Tendsto (fun n => p n x) atTop (𝓝 0)}
      zero_mem' := by simp [p, endpointMean]
      add_mem' := by
        intro x y hx hy
        change Tendsto (fun n => p n x) atTop (𝓝 0) at hx
        change Tendsto (fun n => p n y) atTop (𝓝 0) at hy
        exact squeeze_zero (fun n => hnn n _) (fun n => htri n x y) (by simpa using hx.add hy)
      smul_mem' := by
        intro c x hx
        change Tendsto (fun n => p n x) atTop (𝓝 0) at hx
        change Tendsto (fun n => p n (c • x)) atTop (𝓝 0)
        simpa only [hsc, mul_zero] using (show Tendsto (fun n => p n (c • x)) atTop
          (𝓝 (‖c‖ * 0)) by simpa only [hsc] using hx.const_mul ‖c‖) }
  have hc : IsClosed (N : Set H) := by
    apply closure_eq_iff_isClosed.mp
    apply Set.Subset.antisymm _ subset_closure
    intro x hx
    change Tendsto (fun n => p n x) atTop (𝓝 0)
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx (ε/2) (half_pos hε)
    change Tendsto (fun n => p n y) atTop (𝓝 0) at hy
    filter_upwards [Metric.tendsto_nhds.mp hy (ε/2) (half_pos hε)] with n hn
    have hh := htri n (x-y) y
    rw [sub_add_cancel] at hh
    have hd : ‖x-y‖ < ε/2 := by simpa only [dist_eq_norm] using hxy
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn n y)] at hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn n x)]
    linarith [hb n (x-y)]
  have hi (x : H) (hx : x ∈ N) : A x ∈ N := by
    change Tendsto (fun n => p n x) atTop (𝓝 0) at hx
    exact squeeze_zero (fun n => hnn n _) (fun n => hstep n x)
      (by simpa using (hx.add (hlim.mul_const ‖x‖)).const_mul ‖A‖)
  obtain ⟨f, hfw, hker⟩ := normalized_annihilator_of_notMem N hc w hw
  let k := (InnerProductSpace.toDual ℂ H).symm f
  have hkf : (InnerProductSpace.toDual ℂ H) k = f := (InnerProductSpace.toDual ℂ H).apply_symm_apply f
  have hrepr (x : H) : inner ℂ k x = f x := by
    change ((InnerProductSpace.toDual ℂ H) k) x = f x
    rw [hkf]
  have hk : k ≠ 0 := by
    intro hz
    have h := hrepr w
    simp [hz, hfw] at h
  have hort (n : ℕ) : ∀ y ∈ N, inner ℂ (((T : H → H)^[n]) k) y = 0 := by
    induction n with
    | zero => intro y hy; exact (hrepr y).trans (hker hy)
    | succ n ih =>
      intro y hy
      rw [Function.iterate_succ_apply', hadj]
      exact ih _ (hi y hy)
  apply (exists_invariant_iff_exists_noncyclic T).mpr
  refine ⟨k, hk, fun heq => ?_⟩
  let g := (InnerProductSpace.toDual ℂ H) v
  have hle := orbitClosure_le_of_iterates_mem T k (LinearMap.ker g.toLinearMap) g.isClosed_ker
    (fun n => (inner_eq_zero_symm.mp (hort n v hv0)))
  rw [heq] at hle
  have hz : inner ℂ v v = 0 := hle (show v ∈ (⊤ : Submodule ℂ H) from trivial)
  exact (show inner ℂ v v ≠ 0 by simpa using hv) hz
```

```lean
namespace MovingDeletionProfile
open Filter
open scoped Topology
noncomputable section

-- The frequencies of root types may change with the graph size. Only the
-- weighted mean of their derivatives needs to converge, not each frequency.
theorem finite_step_limit {ι : Type*} (s : Finset ι) (S : ι → ℝ → ℝ) (D : ι → ℝ)
    (w : ℕ → ι → ℝ) (u : ℕ → ℝ) (cost limit : ℝ)
    (hd : ∀ i ∈ s, HasDerivAt (S i) (D i) 0)
    (hw : ∀ j i, i ∈ s → 0 ≤ w j i ∧ w j i ≤ 1)
    (hu : Tendsto u atTop (𝓝 0)) (hp : ∀ j, 0 < u j)
    (hm : Tendsto (fun j => ∑ i ∈ s, w j i * D i) atTop (𝓝 limit))
    (hstep : ∀ᶠ j in atTop,
      (∑ i ∈ s, w j i * S i 0) - cost * u j ≤ ∑ i ∈ s, w j i * S i (u j)) :
    -cost ≤ limit := by
  classical
  let Y (i : ι) (j : ℕ) := (S i (u j) - S i 0) / u j
  have hut : Tendsto u atTop (𝓝[Set.Ioi 0] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu, Eventually.of_forall hp⟩
  have herror (i : ι) (hi : i ∈ s) :
      Tendsto (fun j => |Y i j - D i|) atTop (𝓝 0) := by
    have hy : Tendsto (Y i) atTop (𝓝 (D i)) := by
      simpa only [Y, Function.comp_def, zero_add, smul_eq_mul, div_eq_inv_mul]
        using ((hd i hi).tendsto_slope_zero_right.comp hut)
    have hc : Tendsto (fun _ : ℕ => D i) atTop (𝓝 (D i)) := tendsto_const_nhds
    simpa using (hy.sub hc).abs
  have herr : ∀ t : Finset ι, t ⊆ s →
      Tendsto (fun j => ∑ i ∈ t, |Y i j - D i|) atTop (𝓝 0) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    | @insert i t hi ih =>
      intro ht
      have ha := herror i (ht (Finset.mem_insert_self _ _))
      have hb := ih ((Finset.subset_insert i t).trans ht)
      simpa only [Finset.sum_insert hi, add_zero] using ha.add hb
  have hlim : Tendsto (fun j => (∑ i ∈ s, w j i * D i) +
      ∑ i ∈ s, |Y i j - D i|) atTop (𝓝 limit) := by
    simpa only [add_zero] using hm.add (herr s (by rfl))
  apply ge_of_tendsto hlim
  filter_upwards [hstep] with j hj
  calc
    -cost ≤ (∑ i ∈ s, w j i * (S i (u j) - S i 0)) / u j := by
      apply (le_div_iff₀ (hp j)).mpr
      simp only [mul_sub, Finset.sum_sub_distrib]
      linarith
    _ = ∑ i ∈ s, w j i * Y i j := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by dsimp [Y]; ring
    _ ≤ _ := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨h0,h1⟩ := hw j i hi
      have ha := mul_le_mul_of_nonneg_left (le_abs_self (Y i j - D i)) h0
      have hb := mul_le_mul_of_nonneg_right h1 (abs_nonneg (Y i j - D i))
      linarith

theorem book_barrier {v q f df : ℝ} (hv : 20 ≤ v)
    (hl : -2-5*v/2 ≤ q) (hu : q ≤ -v)
    (hstep : -400*v ≤ q*f - (400*v+1+q)*v*df) (hf : 400 < f) : df < 0 := by
  have hp : 0 < v := by linarith
  have hq : q < 0 := by linarith
  have hbad : q*f < -400*v := calc
    q*f < q*400 := mul_lt_mul_of_neg_left hf hq
    _ ≤ -400*v := by linarith
  by_contra! h
  have ha : 0 ≤ 400*v+1+q := by linarith
  have := mul_nonneg (mul_nonneg ha hp.le) h
  linarith

end
end MovingDeletionProfile
```

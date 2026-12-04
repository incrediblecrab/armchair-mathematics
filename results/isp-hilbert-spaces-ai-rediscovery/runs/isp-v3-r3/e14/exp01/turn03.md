```lean
open Filter Topology in
theorem invariant_of_moving_dual_moments
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (z : ℕ → H) (x u : H) (hx : x ≠ 0)
    (hz : Tendsto z atTop (𝓝 x)) (f : ℕ → H →L[ℂ] ℂ)
    (hf : ∀ n v, ‖f n v‖ ≤ ‖v‖)
    (δ : ℝ) (hδ : 0 < δ) (hu : ∀ n, δ ≤ ‖f n u‖)
    (hm : ∀ k : ℕ, Tendsto (fun n => f n (((T : H → H)^[k]) (z n)))
      atTop (𝓝 0)) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ v ∈ M, T v ∈ M := by
  let D : Submodule ℂ H :=
    { carrier := {v | Tendsto (fun n => f n v) atTop (𝓝 0)}
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb
        change Tendsto (fun n => f n a) atTop (𝓝 0) at ha
        change Tendsto (fun n => f n b) atTop (𝓝 0) at hb
        change Tendsto (fun n => f n (a + b)) atTop (𝓝 0)
        simpa only [map_add, add_zero] using ha.add hb
      smul_mem' := by
        intro c a ha
        change Tendsto (fun n => f n a) atTop (𝓝 0) at ha
        change Tendsto (fun n => f n (c • a)) atTop (𝓝 0)
        simpa only [map_smul, smul_zero] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => c) atTop (𝓝 c)).smul ha }
  have hspan : orbitSpan T x ≤ D := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    let A := (T : H → H)^[k]
    have hAz : Tendsto (fun n => A (z n)) atTop (𝓝 (A x)) :=
      ((T.continuous.iterate k).tendsto x).comp hz
    have herr : Tendsto (fun n => ‖A x - A (z n)‖) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds :
        Tendsto (fun _ : ℕ => A x) atTop (𝓝 (A x))).sub hAz).norm
    change Tendsto (fun n => f n (A x)) atTop (𝓝 0)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun n => norm_nonneg _) ?_
      (show Tendsto (fun n => ‖A x - A (z n)‖ + ‖f n (A (z n))‖) atTop (𝓝 0)
        by simpa using herr.add (hm k).norm)
    intro n
    calc
      ‖f n (A x)‖ = ‖f n (A x - A (z n)) + f n (A (z n))‖ := by
        rw [map_sub, sub_add_cancel]
      _ ≤ ‖A x - A (z n)‖ + ‖f n (A (z n))‖ :=
        (norm_add_le _ _).trans (add_le_add (hf n _) le_rfl)
  have hfar : (orbitSpan T x : Set H) ⊆ {v : H | δ ≤ ‖u - v‖} := by
    intro v hv
    have hfv : Tendsto (fun n => f n v) atTop (𝓝 0) := hspan hv
    have hl : Tendsto (fun n => ‖u - v‖ + ‖f n v‖) atTop (𝓝 ‖u - v‖) := by
      simpa using (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => ‖u - v‖) atTop (𝓝 ‖u - v‖)).add hfv.norm
    apply ge_of_tendsto hl
    apply Eventually.of_forall
    intro n
    calc
      δ ≤ ‖f n u‖ := hu n
      _ = ‖f n (u - v) + f n v‖ := by rw [map_sub, sub_add_cancel]
      _ ≤ ‖u - v‖ + ‖f n v‖ :=
        (norm_add_le _ _).trans (add_le_add (hf n _) le_rfl)
  apply (exists_invariant_iff_exists_noncyclic T).mpr
  refine ⟨x, hx, fun heq => ?_⟩
  have hmemb : u ∈ orbitClosure T x := by rw [heq]; trivial
  have hc : IsClosed {v : H | δ ≤ ‖u - v‖} :=
    isClosed_le continuous_const (by fun_prop)
  have hh : δ ≤ ‖u - u‖ := closure_minimal hfar hc hmemb
  exact hδ.not_ge (by simpa using hh)

open Filter Topology in
theorem invariant_of_compact_dual_budgets
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (K : Set H) (hK : IsCompact K) (h0 : (0 : H) ∉ K)
    (u : H) (ε : ℝ) (hε : 0 < ε)
    (hcert : ∀ n : ℕ, ∃ z ∈ K, ∃ f : H →L[ℂ] ℂ,
      (∀ v, ‖f v‖ ≤ ‖v‖) ∧ ∀ k : ℕ, k ≤ n →
        ε + ((n : ℝ) + 1) * ‖f (((T : H → H)^[k]) z)‖ ≤ (f u).re) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ v ∈ M, T v ∈ M := by
  classical
  choose z hz f hf hcost using hcert
  obtain ⟨x, hx, φ, hφ, hlim⟩ := hK.tendsto_subseq hz
  have hx0 : x ≠ 0 := fun h => h0 (h ▸ hx)
  have hbud (n k : ℕ) (hk : k ≤ n) :
      ε + ((n : ℝ) + 1) * ‖f n (((T : H → H)^[k]) (z n))‖ ≤ ‖f n u‖ :=
    (hcost n k hk).trans (Complex.re_le_norm _)
  apply invariant_of_moving_dual_moments T (z ∘ φ) x u hx0 hlim
    (f ∘ φ) (fun n => hf (φ n)) ε hε
  · intro n
    change ε ≤ ‖f (φ n) u‖
    exact (le_add_of_nonneg_right (mul_nonneg (by positivity) (norm_nonneg _))).trans
      (hbud (φ n) 0 (Nat.zero_le _))
  · intro k
    have hB : Tendsto (fun n : ℕ => ‖u‖ / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, one_mul, mul_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => ‖u‖) atTop (𝓝 ‖u‖)).mul
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hm : Tendsto (fun n : ℕ => f n (((T : H → H)^[k]) (z n))) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply squeeze_zero' (Eventually.of_forall (fun n => norm_nonneg _)) ?_ hB
      filter_upwards [eventually_ge_atTop k] with n hn
      apply (le_div_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
      nlinarith only [(hbud n k hn).trans (hf n u), hε]
    exact hm.comp hφ.tendsto_atTop

#check IsCompact.exists_isMinOn
#check norm_sub_sq
#check inner_sub_right
#check Finset.single_le_sum
#check Complex.mul_conj
```

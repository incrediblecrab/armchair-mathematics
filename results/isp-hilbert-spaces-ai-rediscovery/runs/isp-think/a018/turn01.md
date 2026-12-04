```lean
open Filter Topology in
theorem compression_invariant_of_pairwise_refinement
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (A Q : ℕ → H →L[ℂ] H) (u : H)
    (C δ : ℝ) (hδ : 0 < δ)
    (hA : ∀ z, Tendsto (fun n => A n z) atTop (𝓝 (T.adjoint z)))
    (hQ : ∀ n z, ‖Q n z‖ ≤ ‖z‖)
    (hstep : ∀ n z, ‖Q n (A n z)‖ ≤ C * ‖Q n z‖)
    (hid : ∀ n, Q n (Q n u) = Q n u)
    (hsplit : ∀ n, δ ≤ ‖Q n u‖ ∧ δ ≤ ‖u - Q n u‖)
    (hrefine : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ∃ k : ℕ, m ≤ k ∧ n ≤ k ∧
        ‖Q m u - Q k u‖ ^ 2 + ‖Q m u‖ ^ 2 ≤ ‖Q k u‖ ^ 2 + ε ∧
        ‖Q n u - Q k u‖ ^ 2 + ‖Q n u‖ ^ 2 ≤ ‖Q k u‖ ^ 2 + ε) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ x ∈ M, T x ∈ M := by
  classical
  let v (n : ℕ) := Q n u
  let d (n : ℕ) := (1 / 2 : ℝ) ^ n
  have hd : Tendsto d atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (by norm_num : (1 / 2 : ℝ) < 1)
  -- A near-maximal column has little energy left to gain in any later refinement.
  have pick (n : ℕ) : ∃ i : ℕ, n ≤ i ∧
      ∀ k ≥ n, ‖v k‖ ^ 2 ≤ ‖v i‖ ^ 2 + d n := by
    let s : Set ℝ := {r | ∃ k : ℕ, n ≤ k ∧ ‖v k‖ ^ 2 = r}
    have hs : s.Nonempty := ⟨_, n, le_rfl, rfl⟩
    have hb : BddAbove s := by
      refine ⟨‖u‖ ^ 2, ?_⟩
      rintro r ⟨k, _, rfl⟩
      exact pow_le_pow_left₀ (norm_nonneg _) (hQ k u) 2
    have hpos : 0 < d n := by dsimp [d]; positivity
    obtain ⟨r, hr, hnear⟩ : ∃ r ∈ s, sSup s - d n < r := by
      by_contra! h
      linarith [csSup_le hs h]
    obtain ⟨i, hi, rfl⟩ := hr
    refine ⟨i, hi, fun k hk => ?_⟩
    have hcap := le_csSup hb (show ‖v k‖ ^ 2 ∈ s from ⟨k, hk, rfl⟩)
    linarith
  choose i hi hmax using pick
  have hit : Tendsto i atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    exact hm.trans (hi m)
  have hc : CauchySeq (fun n => v (i n)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    let η : ℝ := (ε / 4) ^ 2
    have hη : 0 < η := by dsimp [η]; positivity
    obtain ⟨N, hN⟩ := hrefine η hη
    have hev : ∀ᶠ t in atTop, d t < η := hd.eventually (gt_mem_nhds hη)
    obtain ⟨L, hL⟩ := eventually_atTop.1 hev
    refine ⟨max N L, ?_⟩
    intro m hm n hn
    obtain ⟨k, hmk, hnk, hkm, hkn⟩ := hN (i m)
      (((le_max_left N L).trans hm).trans (hi m)) (i n)
      (((le_max_left N L).trans hn).trans (hi n))
    have close (t : ℕ) (ht : max N L ≤ t) (hk : i t ≤ k)
        (hh : ‖v (i t) - v k‖ ^ 2 + ‖v (i t)‖ ^ 2 ≤ ‖v k‖ ^ 2 + η) :
        dist (v (i t)) (v k) < ε / 2 := by
      have h₁ := hmax t k ((hi t).trans hk)
      have h₂ : d t < η := hL t ((le_max_right N L).trans ht)
      rw [dist_eq_norm]
      apply lt_of_not_ge
      intro h
      have hsq := pow_le_pow_left₀ (show 0 ≤ ε / 2 by positivity) h 2
      dsimp only [η] at hh h₂
      nlinarith [sq_nonneg ε]
    calc
      dist (v (i m)) (v (i n)) ≤ dist (v (i m)) (v k) + dist (v k) (v (i n)) :=
        dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by
        rw [dist_comm (v k) (v (i n))]
        exact add_lt_add (close m hm hmk hkm) (close n hn hnk hkn)
      _ = ε := by ring
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hc
  have hdiff : Tendsto (fun n => u - v (i n)) atTop (𝓝 (u - w)) :=
    tendsto_const_nhds.sub hw
  have hne : u - w ≠ 0 := by
    have hle : δ ≤ ‖u - w‖ :=
      ge_of_tendsto hdiff.norm (Eventually.of_forall fun n => (hsplit (i n)).2)
    intro hz
    rw [hz, norm_zero] at hle
    exact hδ.not_ge hle
  have hsmall : Tendsto (fun n => Q (i n) (u - w)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have ht : Tendsto (fun n => ‖v (i n) - w‖) atTop (𝓝 0) := by
      simpa only [sub_self, norm_zero] using
        (hw.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => w) atTop (𝓝 w))).norm
    apply squeeze_zero (fun n => norm_nonneg _) ?_ ht
    intro n
    have he : Q (i n) (u - w) = Q (i n) (v (i n) - w) := by
      simp only [map_sub, v, hid]
    rw [he]
    exact hQ _ _
  exact compression_limit_invariant T (fun n => A (i n)) (fun n => Q (i n))
    u (u - w) hne C δ hδ (fun z => (hA z).comp hit)
    (fun n z => hQ (i n) z) (fun n z => hstep (i n) z)
    (fun n => (hsplit (i n)).1) hsmall
```

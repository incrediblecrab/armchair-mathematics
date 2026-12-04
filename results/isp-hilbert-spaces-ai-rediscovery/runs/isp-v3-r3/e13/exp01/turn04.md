```lean
theorem krylov_separated_cut_moment_bound
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (F : ℕ → Submodule ℂ H) (hmono : Monotone F)
    (Pj : ℕ → H →L[ℂ] H)
    (hmem : ∀ j w, Pj j w ∈ F j)
    (hfix : ∀ j w, w ∈ F j → Pj j w = w)
    (hself : ∀ j u w, inner ℂ (Pj j u) w = inner ℂ u (Pj j w))
    (hcontr : ∀ j w, ‖Pj j w‖ ≤ ‖w‖)
    (hstep : ∀ j w, w ∈ F j → T w ∈ F (j + 1))
    (m r N k : ℕ) (hmr : m + k ≤ r) (hrN : r ≤ N)
    (x y v : H) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hzero : inner ℂ y (((((Pj N).comp T : H →L[ℂ] H) : H → H)^[k]) x) = 0) :
    ‖inner ℂ v (((T : H → H)^[k]) x)‖ ≤
      ‖v‖ * (‖T‖ ^ k * ‖x - Pj m x‖) + ‖v - Pj r y‖ * ‖T‖ ^ k +
        ‖T‖ ^ k * ‖x - Pj m x‖ := by
  let B := (Pj N).comp T
  let z := Pj m x
  change inner ℂ y (((B : H → H)^[k]) x) = 0 at hzero
  have hz : ‖z‖ ≤ 1 := (hcontr m x).trans hx
  have hB (w : H) : ‖B w‖ ≤ ‖T‖ * ‖w‖ := (hcontr N (T w)).trans (T.le_opNorm w)
  have lip (A : H →L[ℂ] H) (hA : ∀ w, ‖A w‖ ≤ ‖T‖ * ‖w‖)
      (i : ℕ) (u w : H) :
      ‖((A : H → H)^[i]) u - ((A : H → H)^[i]) w‖ ≤ ‖T‖ ^ i * ‖u - w‖ := by
    induction i with
    | zero => simp
    | succ i ih =>
      calc
        _ = ‖A (((A : H → H)^[i]) u - ((A : H → H)^[i]) w)‖ := by
          simp only [Function.iterate_succ_apply', map_sub]
        _ ≤ ‖T‖ * (‖T‖ ^ i * ‖u - w‖) :=
          (hA _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))
        _ = _ := by rw [pow_succ]; ring
  have hmemi (i : ℕ) : ((T : H → H)^[i]) z ∈ F (m + i) := by
    induction i with
    | zero => exact hmem m x
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact hstep (m + i) _ ih
  have heq (i : ℕ) (hi : m + i ≤ N) :
      ((B : H → H)^[i]) z = ((T : H → H)^[i]) z := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply' (B : H → H), ih (by omega)]
      change Pj N (T (((T : H → H)^[i]) z)) = _
      rw [← Function.iterate_succ_apply' (T : H → H)]
      exact hfix N _ (hmono hi (hmemi (i + 1)))
  have hlink : inner ℂ (Pj r y) (((T : H → H)^[k]) z) =
      inner ℂ y (((T : H → H)^[k]) z) := by
    rw [hself, hfix r _ (hmono hmr (hmemi k))]
  have hiter0 (i : ℕ) : ((T : H → H)^[i]) 0 = 0 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', ih, map_zero]
  have hzn : ‖((T : H → H)^[k]) z‖ ≤ ‖T‖ ^ k := by
    have h := lip T T.le_opNorm k z 0
    rw [hiter0, sub_zero, sub_zero] at h
    simpa using h.trans (mul_le_mul_of_nonneg_left hz (pow_nonneg (norm_nonneg _) k))
  have hlipB : ‖((B : H → H)^[k]) z - ((B : H → H)^[k]) x‖ ≤
      ‖T‖ ^ k * ‖x - z‖ := by
    simpa only [norm_sub_rev z x] using lip B hB k z x
  have hid : inner ℂ v (((T : H → H)^[k]) x) =
      inner ℂ v (((T : H → H)^[k]) x - ((T : H → H)^[k]) z) +
      inner ℂ (v - Pj r y) (((T : H → H)^[k]) z) +
      inner ℂ y (((B : H → H)^[k]) z - ((B : H → H)^[k]) x) := by
    rw [inner_sub_right, inner_sub_left, inner_sub_right, hlink,
      heq k (hmr.trans hrN), hzero]
    ring
  rw [hid]
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ (‖inner ℂ v (((T : H → H)^[k]) x - ((T : H → H)^[k]) z)‖ +
          ‖inner ℂ (v - Pj r y) (((T : H → H)^[k]) z)‖) +
          ‖inner ℂ y (((B : H → H)^[k]) z - ((B : H → H)^[k]) x)‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (‖v‖ * (‖T‖ ^ k * ‖x - z‖) + ‖v - Pj r y‖ * ‖T‖ ^ k) +
          1 * (‖T‖ ^ k * ‖x - z‖) := by
      apply add_le_add
      · apply add_le_add
        · exact (norm_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (lip T T.le_opNorm k x z) (norm_nonneg _))
        · exact (norm_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left hzn (norm_nonneg _))
      · exact (norm_inner_le_norm _ _).trans
          (mul_le_mul hy hlipB (norm_nonneg _) zero_le_one)
    _ = _ := by rw [one_mul]

open Filter Topology in
theorem krylov_separated_cut_moments
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (F : ℕ → Submodule ℂ H) (hmono : Monotone F)
    (Pj : ℕ → H →L[ℂ] H)
    (hmem : ∀ j w, Pj j w ∈ F j)
    (hfix : ∀ j w, w ∈ F j → Pj j w = w)
    (hself : ∀ j u w, inner ℂ (Pj j u) w = inner ℂ u (Pj j w))
    (hcontr : ∀ j w, ‖Pj j w‖ ≤ ‖w‖)
    (hstep : ∀ j w, w ∈ F j → T w ∈ F (j + 1))
    (m r N : ℕ → ℕ) (hgap : ∀ k, ∀ᶠ n in atTop, m n + k ≤ r n)
    (hrN : ∀ n, r n ≤ N n) (x y : ℕ → H) (v : H)
    (hx : ∀ n, ‖x n‖ ≤ 1) (hy : ∀ n, ‖y n‖ ≤ 1)
    (htail : Tendsto (fun n => ‖x n - Pj (m n) (x n)‖) atTop (𝓝 0))
    (htrunc : Tendsto (fun n => Pj (r n) (y n)) atTop (𝓝 v))
    (hzero : ∀ n k : ℕ, inner ℂ (y n)
      (((((Pj (N n)).comp T : H →L[ℂ] H) : H → H)^[k]) (x n)) = 0) :
    ∀ k : ℕ, Tendsto (fun n => inner ℂ v (((T : H → H)^[k]) (x n))) atTop (𝓝 0) := by
  intro k
  have herr : Tendsto (fun n => ‖v - Pj (r n) (y n)‖) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds :
      Tendsto (fun _ : ℕ => v) atTop (𝓝 v)).sub htrunc).norm
  have hpow : Tendsto (fun _ : ℕ => ‖T‖ ^ k) atTop (𝓝 (‖T‖ ^ k)) := tendsto_const_nhds
  have hv : Tendsto (fun _ : ℕ => ‖v‖) atTop (𝓝 ‖v‖) := tendsto_const_nhds
  have hlim := ((hv.mul (hpow.mul htail)).add (herr.mul hpow)).add (hpow.mul htail)
  simp only [mul_zero, zero_mul, add_zero] at hlim
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun n => norm_nonneg _)) ?_ hlim
  filter_upwards [hgap k] with n hn
  exact krylov_separated_cut_moment_bound T F hmono Pj hmem hfix hself hcontr
    hstep (m n) (r n) (N n) k hn (hrN n) (x n) (y n) v (hx n) (hy n) (hzero n k)

#check IsCompact.tendsto_subseq
```

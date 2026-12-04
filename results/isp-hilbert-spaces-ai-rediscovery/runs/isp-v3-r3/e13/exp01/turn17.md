```lean
open Filter Topology

private theorem cut_asymptotic_separator
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (x : ℕ → H) (a v : H) (hv : v ≠ 0)
    (δ : ℝ) (hδ : 0 < δ) (hx : ∀ n, ‖x n‖ ≤ 1)
    (ha : ∀ n, δ ≤ ‖inner ℂ a (x n)‖)
    (hm : ∀ k : ℕ, Tendsto (fun n => inner ℂ v (((T : H → H)^[k]) (x n)))
      atTop (𝓝 0)) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ z ∈ M, T z ∈ M := by
  let D : Submodule ℂ H :=
    { carrier := {z | Tendsto (fun n => inner ℂ z (x n)) atTop (𝓝 0)}
      zero_mem' := by simp
      add_mem' := by
        intro u w hu hw
        change Tendsto (fun n => inner ℂ u (x n)) atTop (𝓝 0) at hu
        change Tendsto (fun n => inner ℂ w (x n)) atTop (𝓝 0) at hw
        change Tendsto (fun n => inner ℂ (u + w) (x n)) atTop (𝓝 0)
        simpa only [inner_add_left, add_zero] using hu.add hw
      smul_mem' := by
        intro c u hu
        change Tendsto (fun n => inner ℂ u (x n)) atTop (𝓝 0) at hu
        change Tendsto (fun n => inner ℂ (c • u) (x n)) atTop (𝓝 0)
        simpa only [inner_smul_left, mul_zero] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (starRingEnd ℂ) c)
            atTop (𝓝 ((starRingEnd ℂ) c))).mul hu }
  have hpair (k : ℕ) (z : H) : inner ℂ (((T.adjoint : H → H)^[k]) v) z =
      inner ℂ v (((T : H → H)^[k]) z) := by
    induction k generalizing z with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply' (T.adjoint : H → H),
        T.adjoint_inner_left, ih, Function.iterate_succ_apply]
  have hspan : orbitSpan T.adjoint v ≤ D := by
    apply Submodule.span_le.mpr
    rintro z ⟨k, rfl⟩
    change Tendsto (fun n => inner ℂ (((T.adjoint : H → H)^[k]) v) (x n)) atTop (𝓝 0)
    simpa only [hpair] using hm k
  have hgap (w : H) (hw : w ∈ D) : δ ≤ ‖a - w‖ := by
    change Tendsto (fun n => inner ℂ w (x n)) atTop (𝓝 0) at hw
    have hl : Tendsto (fun n => ‖a - w‖ + ‖inner ℂ w (x n)‖) atTop (𝓝 ‖a - w‖) := by
      simpa using (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => ‖a - w‖) atTop (𝓝 ‖a - w‖)).add hw.norm
    apply ge_of_tendsto hl
    apply Eventually.of_forall
    intro n
    have h : ‖inner ℂ (a - w) (x n)‖ ≤ ‖a - w‖ * 1 :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hx n) (norm_nonneg _))
    rw [mul_one] at h
    calc
      δ ≤ ‖inner ℂ a (x n)‖ := ha n
      _ = ‖inner ℂ (a - w) (x n) + inner ℂ w (x n)‖ := by
        rw [inner_sub_left, sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add h le_rfl)
  let K := orbitClosure T.adjoint v
  have hproper : K ≠ ⊤ := by
    intro heq
    have hm' : a ∈ K := by rw [heq]; trivial
    have hs : (orbitSpan T.adjoint v : Set H) ⊆ {z : H | δ ≤ ‖a - z‖} :=
      fun z hz => hgap z (hspan hz)
    have hc : IsClosed {z : H | δ ≤ ‖a - z‖} := isClosed_le continuous_const (by fun_prop)
    have hh : δ ≤ ‖a - a‖ := closure_minimal hs hc hm'
    exact hδ.not_ge (by simpa using hh)
  haveI : IsClosed (K : Set H) := orbitClosure_closed _ _
  letI : CompleteSpace K := IsClosed.completeSpace_coe
  refine ⟨Kᗮ, K.isClosed_orthogonal,
    fun h => hproper (Submodule.orthogonal_eq_bot_iff.mp h), ?_, ?_⟩
  · intro h
    have ht : v ∈ K := iterate_mem_orbitClosure T.adjoint v 0
    rw [(K.orthogonal_eq_top_iff).mp h] at ht
    exact hv (by simpa using ht)
  · intro z hz
    apply (K.mem_orthogonal _).mpr
    intro w hw
    rw [← T.adjoint_inner_left]
    exact (K.mem_orthogonal _).mp hz _ (orbitClosure_invariant T.adjoint v hw)

private theorem cut_moment_bound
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

theorem krylov_separated_tail_invariant
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (F : ℕ → Submodule ℂ H) (hmono : Monotone F)
    (Pj : ℕ → H →L[ℂ] H)
    (hmem : ∀ j w, Pj j w ∈ F j)
    (hfix : ∀ j w, w ∈ F j → Pj j w = w)
    (hself : ∀ j u w, inner ℂ (Pj j u) w = inner ℂ u (Pj j w))
    (hcontr : ∀ j w, ‖Pj j w‖ ≤ ‖w‖)
    (hstep : ∀ j w, w ∈ F j → T w ∈ F (j + 1))
    (m r N : ℕ → ℕ) (hgap : ∀ k, ∀ᶠ n in atTop, m n + k ≤ r n)
    (hrN : ∀ n, r n ≤ N n)
    (S : ℕ → Submodule ℂ H) (hinv : ∀ n, ∀ w ∈ S n, Pj (N n) (T w) ∈ S n)
    (x y : ℕ → H) (hx : ∀ n, ‖x n‖ ≤ 1) (hy : ∀ n, ‖y n‖ ≤ 1)
    (hxS : ∀ n, x n ∈ S n) (hyS : ∀ n, ∀ w ∈ S n, inner ℂ (y n) w = 0)
    (a b : H) (j : ℕ) (hb : b ∈ F j) (δ : ℝ) (hδ : 0 < δ)
    (hax : ∀ n, δ ≤ ‖inner ℂ a (x n)‖) (hby : ∀ n, δ ≤ ‖inner ℂ b (y n)‖)
    (htail : Tendsto (fun n => ‖x n - Pj (m n) (x n)‖) atTop (𝓝 0))
    (hcompact : IsCompact (closure (Set.range fun n => Pj (r n) (y n)))) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ z ∈ M, T z ∈ M := by
  let z (n : ℕ) := Pj (r n) (y n)
  obtain ⟨v, _, φ, hφ, hlim⟩ :=
    hcompact.tendsto_subseq (x := z) (fun n => subset_closure ⟨n, rfl⟩)
  have hc : Continuous (fun w : H => ‖inner ℂ b w‖) := by fun_prop
  have hv : δ ≤ ‖inner ℂ b v‖ := by
    apply ge_of_tendsto ((hc.tendsto v).comp hlim)
    filter_upwards [hφ.tendsto_atTop (hgap j)] with n hn
    change δ ≤ ‖inner ℂ b (Pj (r (φ n)) (y (φ n)))‖
    have hj : j ≤ r (φ n) := by
      change m (φ n) + j ≤ r (φ n) at hn
      omega
    rw [← hself, hfix _ b (hmono hj hb)]
    exact hby (φ n)
  have hne : v ≠ 0 := by
    rintro rfl
    exact hδ.not_ge (by simpa using hv)
  apply cut_asymptotic_separator T (fun n => x (φ n)) a v hne δ hδ
    (fun n => hx (φ n)) (fun n => hax (φ n))
  intro k
  have he : Tendsto (fun n => ‖v - Pj (r (φ n)) (y (φ n))‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, z, sub_self, norm_zero] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => v) atTop (𝓝 v)).sub hlim).norm
  have ht := htail.comp hφ.tendsto_atTop
  have hpow : Tendsto (fun _ : ℕ => ‖T‖ ^ k) atTop (𝓝 (‖T‖ ^ k)) := tendsto_const_nhds
  have hv' : Tendsto (fun _ : ℕ => ‖v‖) atTop (𝓝 ‖v‖) := tendsto_const_nhds
  have hl := ((hv'.mul (hpow.mul ht)).add (he.mul hpow)).add (hpow.mul ht)
  simp only [mul_zero, zero_mul, add_zero] at hl
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun n => norm_nonneg _)) ?_ hl
  filter_upwards [hφ.tendsto_atTop (hgap k)] with n hn
  apply cut_moment_bound T F hmono Pj hmem hfix hself hcontr hstep
    (m (φ n)) (r (φ n)) (N (φ n)) k hn (hrN _) (x (φ n)) (y (φ n)) v (hx _) (hy _)
  apply hyS (φ n)
  have hi (l : ℕ) :
      (((((Pj (N (φ n))).comp T : H →L[ℂ] H) : H → H)^[l]) (x (φ n))) ∈ S (φ n) := by
    induction l with
    | zero => exact hxS _
    | succ l ih =>
      rw [Function.iterate_succ_apply']
      exact hinv _ _ ih
  exact hi k
```

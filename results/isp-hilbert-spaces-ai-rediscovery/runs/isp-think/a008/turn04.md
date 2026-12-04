```lean
open Filter Topology in
theorem invariant_of_bounded_gap_word_decay
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T C : H →L[ℂ] H) (hC : C ≠ 0)
    (hcompact : ∀ R : ℝ, IsCompact (closure (C '' Metric.closedBall (0 : H) R)))
    (hthin : ∀ N : ℕ, ∃ k : ℕ, ∀ l : List ℕ, l.length = k →
      (∀ n ∈ l, n ≤ N) → ∀ x : H,
      ‖l.foldr (fun n z => (T ^ n) (C z)) x‖ ≤
        (‖x‖ / 2) / ((N : ℝ) + 1) ^ k) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ x ∈ M, T x ∈ M := by
  classical
  by_contra hnone
  have hall := (no_invariant_iff_all_nonzero_cyclic T).mp hnone
  obtain ⟨u, hu⟩ : ∃ u : H, C u ≠ 0 := by
    by_contra! h
    exact hC (by ext x; exact h x)
  have hcu := norm_pos_iff.mpr hu
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr (fun he => hu (by rw [he, map_zero]))
  let U : Set H := {w | ‖u‖ / 2 < ‖w‖ ∧ ‖w‖ < ‖u‖ + 1 ∧ ‖C u‖ / 2 < ‖C w‖}
  have ho : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter
      ((isOpen_lt continuous_norm continuous_const).inter
        (isOpen_lt continuous_const C.continuous.norm))
  have huU : u ∈ U := ⟨by linarith, by linarith, by linarith⟩

  let ctrl (N : ℕ) (L : ℝ) (A : H →L[ℂ] H) : Prop :=
    ∀ (B : H →L[ℂ] H) (x : H) (q : ℝ), 0 ≤ q →
      (∀ n : ℕ, n ≤ N → ‖B ((T ^ n) x)‖ ≤ q) → ‖B (A x)‖ ≤ L * q
  have hp (n : ℕ) (x : H) : (T ^ n) x = ((T : H → H)^[n]) x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Function.iterate_succ_apply' (T : H → H) n x]
      exact congrArg T ih
  have decode (v : H) (hv : v ≠ 0) :
      ∃ (A : H →L[ℂ] H) (N : ℕ) (L : ℝ), 0 ≤ L ∧ ctrl N L A ∧ A v ∈ U := by
    let D : Submodule ℂ H :=
      { carrier := {z | ∃ (A : H →L[ℂ] H) (N : ℕ) (L : ℝ),
            0 ≤ L ∧ ctrl N L A ∧ A v = z}
        zero_mem' := ⟨0, 0, 0, le_rfl, fun B x q _ _ => by simp, rfl⟩
        add_mem' := by
          rintro _ _ ⟨A, i, L, hL, hA, rfl⟩ ⟨E, j, R, hR, hE, rfl⟩
          refine ⟨A + E, max i j, L + R, add_nonneg hL hR, ?_, rfl⟩
          intro B x q hq h
          change ‖B (A x + E x)‖ ≤ _
          rw [map_add, add_mul]
          exact (norm_add_le _ _).trans (add_le_add
            (hA B x q hq (fun n hn => h n (hn.trans (le_max_left i j))))
            (hE B x q hq (fun n hn => h n (hn.trans (le_max_right i j)))))
        smul_mem' := by
          rintro a _ ⟨A, i, L, hL, hA, rfl⟩
          refine ⟨a • A, i, ‖a‖ * L, mul_nonneg (norm_nonneg _) hL, ?_, rfl⟩
          intro B x q hq h
          change ‖B (a • A x)‖ ≤ _
          rw [map_smul, norm_smul, mul_assoc]
          exact mul_le_mul_of_nonneg_left (hA B x q hq h) (norm_nonneg _) }
    have hit (n : ℕ) : ((T : H → H)^[n]) v ∈ D := by
      refine ⟨T ^ n, n, 1, zero_le_one, ?_, hp n v⟩
      intro B x q _ h
      simpa using h n le_rfl
    have hle : orbitClosure T v ≤ D.topologicalClosure :=
      orbitClosure_le_of_iterates_mem T v _ isClosed_closure (fun n =>
        subset_closure (show ((T : H → H)^[n]) v ∈ (D : Set H) from hit n))
    rw [hall v hv] at hle
    have hcl : u ∈ closure (D : Set H) := hle (show u ∈ (⊤ : Submodule ℂ H) from trivial)
    obtain ⟨y, hyD, hyU⟩ : ∃ y ∈ D, y ∈ U := by
      by_contra! hh
      exact (closure_minimal (show (D : Set H) ⊆ Uᶜ from hh) ho.isClosed_compl hcl) huU
    obtain ⟨A, N, L, hL, hA, he⟩ := hyD
    exact ⟨A, N, L, hL, hA, he.symm ▸ hyU⟩

  have uniform : ∃ N : ℕ, ∀ z ∈ U, ∃ A : H →L[ℂ] H,
      ctrl N ((N : ℝ) + 1) A ∧ A (C z) ∈ U := by
    by_contra hn
    have bad (m : ℕ) : ∃ z ∈ U, ¬ ∃ A : H →L[ℂ] H,
        ctrl m ((m : ℝ) + 1) A ∧ A (C z) ∈ U := by
      by_contra h
      exact hn ⟨m, fun z hz => Classical.byContradiction (fun hno => h ⟨z, hz, hno⟩)⟩
    choose z hz hbad using bad
    have hmem (j : ℕ) :
        C (z j) ∈ closure (C '' Metric.closedBall (0 : H) (‖u‖ + 1)) := by
      apply subset_closure
      refine ⟨z j, Metric.mem_closedBall.mpr ?_, rfl⟩
      simpa using (hz j).2.1.le
    obtain ⟨v, _, s, hs, hvlim⟩ := (hcompact (‖u‖ + 1)).tendsto_subseq hmem
    have hcv : ‖C u‖ / 2 ≤ ‖v‖ :=
      ge_of_tendsto hvlim.norm (Eventually.of_forall (fun i => (hz (s i)).2.2.le))
    have hv : v ≠ 0 := by
      intro he
      rw [he, norm_zero] at hcv
      linarith
    obtain ⟨A, N, L, _, hA, hAv⟩ := decode v hv
    have hnear : ∀ᶠ i in atTop, A (C (z (s i))) ∈ U :=
      ((A.continuous.tendsto v).comp hvlim).eventually (ho.mem_nhds hAv)
    obtain ⟨p, hpL⟩ := exists_nat_ge L
    have ht : ∀ᶠ i : ℕ in atTop, max N p ≤ s i :=
      hs.tendsto_atTop.eventually (eventually_ge_atTop _)
    obtain ⟨i, hi, hlarge⟩ := (hnear.and ht).exists
    apply hbad (s i)
    refine ⟨A, ?_, hi⟩
    intro B x q hq h
    have hN := (le_max_left N p).trans hlarge
    have hp' : (p : ℝ) ≤ (s i : ℝ) := by exact_mod_cast (le_max_right N p).trans hlarge
    exact (hA B x q hq (fun n hn' => h n (hn'.trans hN))).trans
      (mul_le_mul_of_nonneg_right (by linarith) hq)

  obtain ⟨N, hN⟩ := uniform
  let c : ℝ := (N : ℝ) + 1
  have hc : 0 < c := by dsimp [c]; positivity
  let word (l : List ℕ) (x : H) := l.foldr (fun n z => (T ^ n) (C z)) x
  have run (k : ℕ) : ∃ A : H →L[ℂ] H, A u ∈ U ∧
      ∀ (B : H →L[ℂ] H) (x : H) (q : ℝ), 0 ≤ q →
        (∀ l : List ℕ, l.length = k → (∀ n ∈ l, n ≤ N) → ‖B (word l x)‖ ≤ q) →
        ‖B (A x)‖ ≤ c ^ k * q := by
    induction k with
    | zero =>
      refine ⟨ContinuousLinearMap.id ℂ H, huU, ?_⟩
      intro B x q _ h
      simpa [word] using h [] rfl (by simp)
    | succ k ih =>
      obtain ⟨A, hAu, hA⟩ := ih
      obtain ⟨D, hD, hd⟩ := hN (A u) hAu
      refine ⟨D.comp (C.comp A), hd, ?_⟩
      intro B x q hq h
      change ‖B (D (C (A x)))‖ ≤ c ^ (k + 1) * q
      rw [pow_succ', mul_assoc]
      apply hD B (C (A x)) (c ^ k * q) (mul_nonneg (pow_nonneg hc.le _) hq)
      intro n hn
      let F := (B.comp (T ^ n)).comp C
      change ‖F (A x)‖ ≤ _
      apply hA F x q hq
      intro l hl hns
      apply h (n :: l) (by simp [hl])
      intro j hj
      rcases List.mem_cons.mp hj with he | hj
      · exact he ▸ hn
      · exact hns j hj

  obtain ⟨k, hk⟩ := hthin N
  obtain ⟨A, hAu, hA⟩ := run k
  have hh := hA (ContinuousLinearMap.id ℂ H) u ((‖u‖ / 2) / c ^ k) (by positivity)
    (fun l hl hns => hk l hl hns u)
  change ‖A u‖ ≤ c ^ k * ((‖u‖ / 2) / c ^ k) at hh
  rw [mul_comm (c ^ k), div_mul_cancel₀ _ (pow_ne_zero _ hc.ne')] at hh
  exact (not_lt_of_ge hh) hAu.1
```

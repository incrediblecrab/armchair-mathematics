```lean
open Filter Topology in
/-- For a cyclic anchor `e`, a counterexample operator is equivalent to the
absence of an infinite branch in a countable search. At level `n` only the
first `n + 1` decoders are tested. The term `‖A j‖ * r n` accounts for the
error from testing a decoder at the sampled seed rather than the limiting seed. -/
theorem no_invariant_iff_no_decoder_branch
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (e : H) (he : orbitClosure T e = ⊤)
    (d : ℕ → H) (hd : DenseRange d)
    (A : ℕ → H →L[ℂ] H)
    (hA : ∀ x : H, closure (Set.range fun j : ℕ => A j x) = (orbitClosure T x : Set H))
    (r : ℕ → ℝ) (hpos : ∀ n, 0 < r n) (hr : Tendsto r atTop (𝓝 0)) :
    (¬ ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ x ∈ M, T x ∈ M) ↔
    ¬ ∃ (b t : ℕ) (s : ℕ → ℕ),
      r b < ‖d (s b)‖ ∧
      (∀ n m : ℕ, dist (d (s n)) (d (s m)) ≤ r n + r m) ∧
      ∀ n j : ℕ, j ≤ n →
        r t ≤ dist (A j (d (s n))) e + ‖A j‖ * r n := by
  rw [no_invariant_iff_all_nonzero_cyclic T]
  have small (δ : ℝ) (hδ : 0 < δ) : ∃ n, r n < δ :=
    ((tendsto_order.mp hr).2 δ hδ).exists
  constructor
  · intro hall
    rintro ⟨b, t, s, hpin, hcoh, hmiss⟩
    let u : ℕ → H := fun n => d (s n)
    change r b < ‖u b‖ at hpin
    change ∀ n m : ℕ, dist (u n) (u m) ≤ r n + r m at hcoh
    change ∀ n j : ℕ, j ≤ n → r t ≤ dist (A j (u n)) e + ‖A j‖ * r n at hmiss
    have hu : CauchySeq u := by
      apply Metric.cauchySeq_iff.mpr
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        ((tendsto_order.mp hr).2 (ε / 2) (half_pos hε))
      refine ⟨N, ?_⟩
      intros
      apply lt_of_le_of_lt (hcoh _ _)
      calc
        _ < ε / 2 + ε / 2 := add_lt_add (hN _ (by assumption)) (hN _ (by assumption))
        _ = ε := by ring
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hu
    have hdist : Tendsto (fun n => dist (u b) (u n)) atTop (𝓝 (dist (u b) x)) :=
      tendsto_const_nhds.dist hx
    have hconst : Tendsto (fun _ : ℕ => r b) atTop (𝓝 (r b)) := tendsto_const_nhds
    have hrad : Tendsto (fun n => r b + r n) atTop (𝓝 (r b)) := by
      simpa only [add_zero] using hconst.add hr
    have hclose : dist (u b) x ≤ r b :=
      le_of_tendsto_of_tendsto hdist hrad (Eventually.of_forall (hcoh b))
    have hne : x ≠ 0 := by
      intro hz
      rw [hz, dist_zero_right] at hclose
      exact hpin.not_ge hclose
    have hfar (j : ℕ) : r t ≤ dist (A j x) e := by
      have h₁ : Tendsto (fun n => dist (A j (u n)) e) atTop (𝓝 (dist (A j x) e)) :=
        (((A j).continuous.tendsto x).comp hx).dist tendsto_const_nhds
      have h₂ : Tendsto (fun n => ‖A j‖ * r n) atTop (𝓝 (‖A j‖ * 0)) :=
        tendsto_const_nhds.mul hr
      have hlim : Tendsto (fun n => dist (A j (u n)) e + ‖A j‖ * r n)
          atTop (𝓝 (dist (A j x) e)) := by
        simpa only [mul_zero, add_zero] using h₁.add h₂
      apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
      filter_upwards [eventually_ge_atTop j] with n hn
      exact hmiss n j hn
    have hmem : e ∈ closure (Set.range fun j : ℕ => A j x) := by
      rw [hA x, hall x hne]
      trivial
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := Metric.mem_closure_iff.mp hmem (r t) (hpos t)
    exact (hfar j).not_gt (by simpa only [dist_comm] using hj)
  · intro hnone x hx
    by_contra htop
    have hout : e ∉ orbitClosure T x := by
      intro hm
      have hle := orbitClosure_le_of_invariant T e (orbitClosure T x)
        (orbitClosure_closed T x) (fun z hz => orbitClosure_invariant T x hz) hm
      rw [he] at hle
      exact htop (le_antisymm le_top hle)
    have hnot : e ∉ closure (Set.range fun j : ℕ => A j x) := by
      rw [hA x]
      exact hout
    have hgap : ∃ δ : ℝ, 0 < δ ∧ ∀ j : ℕ, δ ≤ dist (A j x) e := by
      by_contra! h
      apply hnot
      apply Metric.mem_closure_iff.mpr
      intro δ hδ
      obtain ⟨j, hj⟩ := h δ hδ
      exact ⟨A j x, ⟨j, rfl⟩, by simpa only [dist_comm] using hj⟩
    obtain ⟨δ, hδ, hfar⟩ := hgap
    have approx (n : ℕ) : ∃ i : ℕ, dist x (d i) < r n := by
      obtain ⟨_, ⟨i, rfl⟩, hi⟩ := Metric.mem_closure_iff.mp (hd x) (r n) (hpos n)
      exact ⟨i, by simpa only [dist_comm] using hi⟩
    choose s hs using approx
    obtain ⟨b, hb⟩ := small (‖x‖ / 2) (half_pos (norm_pos_iff.mpr hx))
    obtain ⟨t, ht⟩ := small δ hδ
    apply hnone
    refine ⟨b, t, s, ?_, ?_, ?_⟩
    · have htri := dist_triangle x (d (s b)) 0
      simp only [dist_zero_right] at htri
      linarith [hs b]
    · intro n m
      calc
        dist (d (s n)) (d (s m)) ≤ dist (d (s n)) x + dist x (d (s m)) :=
          dist_triangle _ _ _
        _ ≤ r n + r m :=
          add_le_add (by simpa only [dist_comm] using (hs n).le) (hs m).le
    · intro n j _
      have hop : dist (A j x) (A j (d (s n))) ≤ ‖A j‖ * r n := by
        rw [dist_eq_norm, ← map_sub]
        exact ((A j).le_opNorm _).trans (mul_le_mul_of_nonneg_left
          (by simpa only [dist_eq_norm] using (hs n).le) (norm_nonneg _))
      calc
        r t ≤ dist (A j x) e := ht.le.trans (hfar j)
        _ ≤ dist (A j x) (A j (d (s n))) + dist (A j (d (s n))) e :=
          dist_triangle _ _ _
        _ ≤ _ := by linarith
```

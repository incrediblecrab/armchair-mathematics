```lean
open Filter Topology

theorem bilateral_filter_no_annihilator
    (b : ℤ → ℕ → ℂ) (z : ℤ → ℂ)
    (hb : BddAbove (Set.range fun j => ‖z j‖))
    (q : ℝ) (hq : q < 1)
    (hrow : ∀ᶠ j in atTop, ∀ n : ℕ, ∑ k ∈ Finset.range n, ‖b j k‖ ≤ q)
    (horth : ∀ j : ℤ, Tendsto
      (fun n => ∑ k ∈ Finset.range n, b j k * z (j + (k : ℤ) + 1))
      atTop (𝓝 (-z j))) :
    ∀ j, z j = 0 := by
  obtain ⟨J, hJ⟩ := eventually_atTop.1 hrow
  let s := (fun j => ‖z j‖) '' Set.Ici J
  have hbs : BddAbove s := by
    apply hb.mono
    rintro _ ⟨j, _, rfl⟩
    exact ⟨j, rfl⟩
  have hz (j : ℤ) (hj : J ≤ j) : ‖z j‖ ≤ sSup s :=
    le_csSup hbs ⟨j, hj, rfl⟩
  have hS : 0 ≤ sSup s := (norm_nonneg _).trans (hz J le_rfl)
  have hc : sSup s ≤ q * sSup s := by
    apply csSup_le ⟨_, J, le_rfl, rfl⟩
    rintro _ ⟨j, hj, rfl⟩
    change J ≤ j at hj
    have ht := (horth j).norm
    rw [norm_neg] at ht
    apply le_of_tendsto ht
    apply Filter.Eventually.of_forall
    intro n
    calc
      _ ≤ ∑ k ∈ Finset.range n, ‖b j k * z (j + (k : ℤ) + 1)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range n, ‖b j k‖ * sSup s := by
        apply Finset.sum_le_sum
        intro k _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hz _ (by omega)) (norm_nonneg _)
      _ = (∑ k ∈ Finset.range n, ‖b j k‖) * sSup s := (Finset.sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (hJ j hj n) hS
  have hzero : sSup s ≤ 0 := by
    by_contra! h
    exact (not_lt_of_ge hc) (by simpa using mul_lt_mul_of_pos_right hq h)
  have hdown (n : ℕ) : ∀ j : ℤ, J - (n : ℤ) ≤ j → z j = 0 := by
    induction n with
    | zero =>
      intro j hj
      exact norm_eq_zero.mp (le_antisymm ((hz j (by simpa using hj)).trans hzero)
        (norm_nonneg _))
    | succ n ih =>
      intro j hj
      have hh (k : ℕ) : z (j + (k : ℤ) + 1) = 0 := ih _ (by omega)
      have ht : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 (-z j)) := by
        simpa [hh] using horth j
      have he : -z j = 0 := tendsto_nhds_unique ht tendsto_const_nhds
      simpa using he
  exact fun j => hdown (J - j).toNat j (by omega)
```

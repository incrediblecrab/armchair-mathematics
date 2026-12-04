```lean
namespace HalvingAction

/-- If backward paths stop at time zero or at the boundary of the ball of
radius `n`, a uniform stopped-action bound forces almost every terminal label
to reach time zero for arbitrarily large `n`. The truncated paths need not
agree with one another. -/
theorem initial_time_reached_of_stopped_action
    {A : Type*} [MeasurableSpace A] (μ : Measure A)
    {T : ℝ} (hT : 0 ≤ T) {C : ENNReal} (hC : C ≠ ⊤)
    (Y : A → X) (x : ℕ → A → ℝ → X) (σ : ℕ → A → ℝ)
    (mY : Measurable Y) (mσ : ∀ n, Measurable (σ n))
    (stops : ∀ n : ℕ, ∀ᵐ y ∂μ,
      σ n y ∈ Icc 0 T ∧ x n y T = Y y ∧
        (0 < σ n y → (n : ℝ) ≤ ‖x n y (σ n y)‖))
    (action : ∀ n : ℕ, (∫⁻ y, ENNReal.ofReal
      (‖x n y T - x n y (σ n y)‖ ^ 2 / (T - σ n y)) ∂μ) ≤ C) :
    ∀ᵐ y ∂μ, ∀ N : ℕ, ∃ n ≥ N, σ n y = 0 := by
  classical
  have local_claim (k N : ℕ) :
      ∀ᵐ y ∂μ, ‖Y y‖ ≤ (k : ℝ) → ∃ j : ℕ, σ (N + j) y = 0 := by
    let D : Set A := {y | ‖Y y‖ ≤ (k : ℝ)} ∩
      ⋂ j : ℕ, {y | σ (N + j) y ≠ 0}
    have mD : MeasurableSet D :=
      (measurableSet_le mY.norm measurable_const).inter
        (MeasurableSet.iInter fun j =>
          ((mσ (N + j)) (measurableSet_singleton (0 : ℝ))).compl)
    have charge (q : ℕ) : ENNReal.ofReal ((q : ℝ) + 1) * μ D ≤ C := by
      let l : ℝ := (q : ℝ) + 1
      have hl : 0 ≤ l := by dsimp [l]; positivity
      obtain ⟨j, hj⟩ := exists_nat_gt ((k : ℝ) + 1 + l * T)
      let n := N + j
      have hjn : (j : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (show j ≤ n by dsimp only [n]; omega)
      have hn := hj.trans_le hjn
      calc
        ENNReal.ofReal l * μ D =
            ∫⁻ y, D.indicator (fun _ : A => ENNReal.ofReal l) y ∂μ := by
          rw [lintegral_indicator mD] <;> simp [mD, mul_comm]
        _ ≤ ∫⁻ y, ENNReal.ofReal
            (‖x n y T - x n y (σ n y)‖ ^ 2 / (T - σ n y)) ∂μ := by
          apply lintegral_mono_ae
          filter_upwards [stops n] with y hy
          by_cases hmem : y ∈ D
          · rw [Set.indicator_of_mem hmem]
            apply ENNReal.ofReal_le_ofReal
            obtain ⟨htime, hend, hwall⟩ := hy
            have hk : ‖Y y‖ ≤ (k : ℝ) := hmem.1
            have htail : y ∈ ⋂ i : ℕ, {a | σ (N + i) a ≠ 0} := hmem.2
            have hnz : σ n y ≠ 0 := Set.mem_iInter.mp htail j
            have hfar := hwall (lt_of_le_of_ne htime.1 hnz.symm)
            let d := ‖x n y T - x n y (σ n y)‖
            have tri : ‖x n y (σ n y)‖ ≤ d + ‖Y y‖ := by
              calc
                _ = ‖(x n y (σ n y) - x n y T) + x n y T‖ := by
                  rw [sub_add_cancel]
                _ ≤ ‖x n y (σ n y) - x n y T‖ + ‖x n y T‖ := norm_add_le _ _
                _ = _ := by
                  rw [show ‖x n y (σ n y) - x n y T‖ = d from norm_sub_rev _ _, hend]
            have hd : 1 + l * T < d := by linarith only [hn, hfar, tri, hk]
            have hd₁ : 1 ≤ d := by linarith only [hd, mul_nonneg hl hT]
            have ht : σ n y < T := lt_of_le_of_ne htime.2 (by
              intro he
              have dz : d = 0 := by simp [d, he]
              linarith only [hd₁, dz])
            apply (le_div_iff₀ (sub_pos.mpr ht)).2
            change l * (T - σ n y) ≤ d ^ 2
            nlinarith only [hd, mul_nonneg hl htime.1,
              mul_nonneg (sub_nonneg.mpr hd₁) (show 0 ≤ d from norm_nonneg _)]
          · simp [hmem]
        _ ≤ C := action n
    have hDC : μ D ≤ C := by simpa using charge 0
    have hfin : μ D ≠ ⊤ := fun he => hC (le_antisymm le_top (he ▸ hDC))
    have hnull : μ D = 0 := by
      by_contra hne
      have hp : 0 < (μ D).toReal := ENNReal.toReal_pos hne hfin
      obtain ⟨q, hq⟩ := exists_nat_gt (C.toReal / (μ D).toReal)
      have hu := ENNReal.toReal_mono hC (charge q)
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ (q : ℝ) + 1)] at hu
      nlinarith only [hu, (div_lt_iff₀ hp).1 hq, hp]
    have hout : ∀ᵐ y ∂μ, y ∉ D := by
      rw [ae_iff]
      simpa using hnull
    filter_upwards [hout] with y hy
    intro hk
    by_contra h
    exact hy ⟨hk, Set.mem_iInter.mpr (fun j hj => h ⟨j, hj⟩)⟩
  have hall : ∀ᵐ y ∂μ, ∀ k N : ℕ, ‖Y y‖ ≤ (k : ℝ) →
      ∃ j : ℕ, σ (N + j) y = 0 :=
    ae_all_iff.mpr (fun k => ae_all_iff.mpr (fun N => local_claim k N))
  filter_upwards [hall] with y hy
  intro N
  obtain ⟨k, hk⟩ := exists_nat_gt ‖Y y‖
  obtain ⟨j, hj⟩ := hy k N hk.le
  exact ⟨N + j, by omega, hj⟩

end HalvingAction
```

```lean
open CircleCascade (X)
open scoped ENNReal

theorem EulerGlobalSol.ae_frequently_full_stops_of_length_budget
    {u₀ : X → X} {v : X → ℝ → X} {p : X → ℝ → ℝ}
    (hs : EulerGlobalSol u₀ v p) {T C : ℝ}
    {Φ : ℕ → X × ℝ → X} {σ : ℕ → X → ℝ}
    (hΦ : ∀ n, Continuous (Φ n)) (hσ : ∀ n, Measurable (σ n))
    (hstop : ∀ n x, σ n x ∈ Icc 0 T)
    (hinit : ∀ n x, Φ n (x, 0) = x)
    (hflow : ∀ n x t, t ∈ Ioo 0 (σ n x) →
      HasDerivAt (fun s => Φ n (x, s)) (v (Φ n (x, t)) t) t)
    (hexit : ∀ n x, σ n x < T → (n : ℝ) ≤ ‖Φ n (x, σ n x)‖)
    (hbudget : ∀ n, (∫⁻ x : X, ENNReal.ofReal
      ((∫ t in (0 : ℝ)..σ n x, ‖v (Φ n (x, t)) t‖) ^ 2)) ≤ ENNReal.ofReal C) :
    ∀ᵐ x : X, ∃ᶠ n : ℕ in Filter.atTop, σ n x = T := by
  classical
  let L (n : ℕ) (x : X) := ∫ t in (0 : ℝ)..σ n x, ‖v (Φ n (x, t)) t‖
  have displacement (n : ℕ) (x : X) : ‖Φ n (x, σ n x) - x‖ ≤ L n x := by
    have h0 := (hstop n x).1
    have hc : Continuous (fun t : ℝ => Φ n (x, t)) :=
      (hΦ n).comp (continuous_const.prodMk continuous_id)
    have hv : ContinuousOn (fun t : ℝ => v (Φ n (x, t)) t) (uIcc 0 (σ n x)) := by
      rw [uIcc_of_le h0]
      exact hs.v_smooth.continuousOn.comp (hc.prodMk continuous_id).continuousOn
        (fun t ht => ⟨mem_univ _, show 0 ≤ t from ht.1⟩)
    have hi : IntervalIntegrable (fun t => v (Φ n (x, t)) t) volume 0 (σ n x) :=
      hv.intervalIntegrable
    have he : (∫ t in (0 : ℝ)..σ n x, v (Φ n (x, t)) t) =
        Φ n (x, σ n x) - Φ n (x, 0) := by
      first
      | exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h0 hc.continuousOn
          (hflow n x) hi
      | exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le h0 hc.continuousOn
          (fun t ht => (hflow n x t ht).hasDerivWithinAt) hi
    rw [hinit n x] at he
    dsimp only [L]
    rw [← he, intervalIntegral.integral_of_le h0, intervalIntegral.integral_of_le h0]
    exact norm_integral_le_integral_norm _

  let B (k : ℕ) : Set X :=
    {x | ‖x‖ ≤ (k : ℝ)} ∩ ⋂ j : ℕ, {x | σ (k + j) x < T}
  have hB (k : ℕ) : MeasurableSet (B k) :=
    (measurableSet_le continuous_norm.measurable measurable_const).inter
      (MeasurableSet.iInter fun j => measurableSet_lt (hσ (k + j)) measurable_const)
  have lower (k n : ℕ) (x : X) (hx : x ∈ B k) : (n : ℝ) ≤ L (k + n) x := by
    have hx₀ : ‖x‖ ≤ (k : ℝ) := hx.1
    have ht : σ (k + n) x < T := mem_iInter.mp hx.2 n
    have hr := hexit (k + n) x ht
    rw [Nat.cast_add] at hr
    have htri := norm_add_le (Φ (k + n) (x, σ (k + n) x) - x) x
    rw [sub_add_cancel] at htri
    linarith only [hx₀, hr, htri, displacement (k + n) x]

  have bound (k n : ℕ) :
      ENNReal.ofReal ((n : ℝ) ^ 2) * volume (B k) ≤ ENNReal.ofReal C := by
    calc
      _ = ∫⁻ _x in B k, ENNReal.ofReal ((n : ℝ) ^ 2) := by simp
      _ ≤ ∫⁻ x in B k, ENNReal.ofReal (L (k + n) x ^ 2) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := volume) (hB k)] with x hx
        exact ENNReal.ofReal_le_ofReal
          (pow_le_pow_left₀ (Nat.cast_nonneg n) (lower k n x hx) 2)
      _ ≤ ∫⁻ x : X, ENNReal.ofReal (L (k + n) x ^ 2) :=
        lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)
      _ ≤ _ := hbudget (k + n)

  have null (k : ℕ) : volume (B k) = 0 := by
    have hfinite : volume (B k) ≠ ⊤ := by
      apply ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C))
      simpa using bound k 1
    by_contra hnz
    have hp : 0 < (volume (B k)).toReal := ENNReal.toReal_pos hnz hfinite
    obtain ⟨n, hn⟩ := exists_nat_gt ((ENNReal.ofReal C).toReal / (volume (B k)).toReal + 1)
    have hn' : (ENNReal.ofReal C).toReal / (volume (B k)).toReal < (n : ℝ) ^ 2 := by
      nlinarith only [hn, sq_nonneg ((n : ℝ) - 1 / 2)]
    have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top (bound k n)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at hb
    exact (not_lt_of_ge hb) ((div_lt_iff₀ hp).mp hn')

  have good (k : ℕ) : ∀ᵐ x : X, x ∉ B k := by
    apply ae_iff.mpr
    simpa using null k
  have allgood : ∀ᵐ x : X, ∀ k : ℕ, x ∉ B k := ae_all_iff.2 good
  filter_upwards [allgood] with x hx
  apply Filter.frequently_atTop.2
  intro N
  obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
  let k := N + m
  have hk : ‖x‖ ≤ (k : ℝ) := by
    dsimp [k]
    rw [Nat.cast_add]
    linarith only [hm, Nat.cast_nonneg (α := ℝ) N]
  by_contra hnone
  apply hx k
  refine ⟨hk, mem_iInter.mpr fun j => ?_⟩
  exact lt_of_le_of_ne (hstop (k + j) x).2
    (fun he => hnone ⟨k + j, by dsimp [k]; omega, he⟩)
```

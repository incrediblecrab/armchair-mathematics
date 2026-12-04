```lean
open scoped ENNReal

set_option maxHeartbeats 2000000 in
theorem opposite_edge_transverse_repair_profile (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1/2) :
    (∫⁻ t : ℝ in Icc (0 : ℝ) 1,
      min (ENNReal.ofReal (min t (1-t)))
        (ENNReal.ofReal (s*(1-s)) / ENNReal.ofReal (max t (1-t)))) =
      ENNReal.ofReal (s^2 + 2*(s*(1-s))*(Real.log (1-s) - Real.log (1/2))) := by
  let q := s*(1-s)
  let G (t : ℝ) := min (min t (1-t)) (q / max t (1-t))
  have hq : 0 ≤ q := mul_nonneg hs (by linarith)
  have hp (t : ℝ) : 0 < max t (1-t) := by
    linarith [le_max_left t (1-t), le_max_right t (1-t)]
  have hc : Continuous G :=
    (continuous_id.min (continuous_const.sub continuous_id)).min
      (continuous_const.div (continuous_id.max (continuous_const.sub continuous_id))
        (fun t => (hp t).ne'))
  have hsym (t : ℝ) : G (1-t) = G t := by
    dsimp only [G]
    rw [show 1-(1-t) = t by ring, min_comm (1-t) t, max_comm (1-t) t]
  have houter (t : ℝ) (ht : t ∈ Icc 0 s) : G t = t := by
    have ht' : t ≤ 1-t := by linarith [ht.2]
    simp only [G, min_eq_left ht', max_eq_right ht']
    apply min_eq_left
    apply (le_div_iff₀ (by linarith [ht.2] : 0 < 1-t)).2
    dsimp only [q]
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2)
      (show 0 ≤ 1-s-t by linarith [ht.2])]
  have hinner (t : ℝ) (ht : t ∈ Icc s (1/2)) : G t = q/(1-t) := by
    have ht' : t ≤ 1-t := by linarith [ht.2]
    simp only [G, min_eq_left ht', max_eq_right ht']
    apply min_eq_right
    apply (div_le_iff₀ (by linarith [ht.2] : 0 < 1-t)).2
    dsimp only [q]
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht.1)
      (show 0 ≤ 1-s-t by linarith [ht.2])]
  have congI {a b : ℝ} {F H : ℝ → ℝ} (hab : a ≤ b)
      (h : ∀ t ∈ Icc a b, F t = H t) :
      (∫ t in a..b, F t) = ∫ t in a..b, H t := by
    apply intervalIntegral.integral_congr
    rwa [uIcc_of_le hab]
  have e₁ : (∫ t : ℝ in 0..s, G t) = ∫ t : ℝ in 0..s, t :=
    congI hs houter
  have e₂ : (∫ t : ℝ in s..(1/2), G t) = ∫ t : ℝ in s..(1/2), q/(1-t) :=
    congI hs' hinner
  have e₃ : (∫ t : ℝ in (1/2)..(1-s), G t) = ∫ t : ℝ in (1/2)..(1-s), q/t := by
    apply congI (by linarith)
    intro t ht
    rw [← hsym t, hinner (1-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩,
      show 1-(1-t) = t by ring]
  have e₄ : (∫ t : ℝ in (1-s)..1, G t) = ∫ t : ℝ in (1-s)..1, 1-t := by
    apply congI (by linarith)
    intro t ht
    rw [← hsym t, houter (1-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩]
  have intlog (a b d k : ℝ) (hab : a ≤ b) (hk : k ≠ 0)
      (hpos : ∀ t ∈ Icc a b, 0 < d+k*t) :
      (∫ t : ℝ in a..b, q/(d+k*t)) =
        (q/k)*(Real.log (d+k*b) - Real.log (d+k*a)) := by
    rw [mul_sub]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => (q/k)*Real.log (d+k*t))
    · intro t ht
      rw [uIcc_of_le hab] at ht
      have hd : HasDerivAt (fun z : ℝ => d+k*z) k t := by
        simpa [add_comm] using (((hasDerivAt_id t).const_mul k).const_add d)
      have H := (((Real.hasDerivAt_log (hpos t ht).ne').comp t hd).const_mul (q/k))
      convert H using 1 <;> first | rfl | (field_simp [hk, (hpos t ht).ne'] <;> ring)
    · have hden : Continuous (fun t : ℝ => d+k*t) :=
        continuous_const.add (continuous_const.mul continuous_id)
      have hne : ∀ t ∈ uIcc a b, d+k*t ≠ 0 := by
        rw [uIcc_of_le hab]
        exact fun t ht => (hpos t ht).ne'
      have hnum : ContinuousOn (fun _ : ℝ => q) (uIcc a b) := continuousOn_const
      exact (hnum.div hden.continuousOn hne).intervalIntegrable
  have l₂ : (∫ t : ℝ in s..(1/2), q/(1-t)) =
      (-q)*(Real.log (1/2) - Real.log (1-s)) := by
    have h := intlog s (1/2) 1 (-1) hs' (by norm_num)
      (fun t ht => by linarith [ht.2])
    norm_num [sub_eq_add_neg] at h ⊢
    exact h
  have l₃ : (∫ t : ℝ in (1/2)..(1-s), q/t) =
      q*(Real.log (1-s) - Real.log (1/2)) := by
    simpa using intlog (1/2) (1-s) 0 1 (by linarith) one_ne_zero
      (fun t ht => by linarith [ht.1])
  have hid (a b : ℝ) : (∫ t : ℝ in a..b, t) = (b^2-a^2)/2 := by
    calc
      _ = ∫ t : ℝ in a..b, t^1 := by simp
      _ = _ := by rw [integral_pow]; norm_num
  have tail : (∫ t : ℝ in (1-s)..1, 1-t) =
      (∫ _t : ℝ in (1-s)..1, (1 : ℝ)) - (∫ t : ℝ in (1-s)..1, t) :=
    intervalIntegral.integral_sub
      (show IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume (1-s) 1 from
        continuous_const.intervalIntegrable _ _)
      (show IntervalIntegrable (fun t : ℝ => t) volume (1-s) 1 from
        continuous_id.intervalIntegrable _ _)
  have heval : (∫ t : ℝ in 0..1, G t) =
      s^2 + 2*q*(Real.log (1-s) - Real.log (1/2)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable 0 (1-s)) (hc.intervalIntegrable (1-s) 1),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable 0 (1/2)) (hc.intervalIntegrable (1/2) (1-s)),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable 0 s) (hc.intervalIntegrable s (1/2)),
        e₁,e₂,e₃,e₄,l₂,l₃,tail,intervalIntegral.integral_const,hid,hid]
    simp only [smul_eq_mul]
    ring
  have hi : IntegrableOn G (Icc (0 : ℝ) 1) volume := hc.continuousOn.integrableOn_Icc
  have hn : 0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)] G := by
    filter_upwards [ae_restrict_mem (μ := volume)
      (show MeasurableSet (Icc (0 : ℝ) 1) from measurableSet_Icc)] with t ht
    exact le_min (le_min ht.1 (sub_nonneg.mpr ht.2)) (div_nonneg hq (hp t).le)
  calc
    _ = ∫⁻ t : ℝ in Icc (0 : ℝ) 1, ENNReal.ofReal (G t) := by
      apply lintegral_congr
      intro t
      have hdiv : ENNReal.ofReal (q / max t (1-t)) =
          ENNReal.ofReal q / ENNReal.ofReal (max t (1-t)) := by
        rw [ENNReal.ofReal_div_of_pos] <;> exact hp t
      change min _ (ENNReal.ofReal q / _) = _
      rw [← hdiv]
      rcases le_total (min t (1-t)) (q / max t (1-t)) with h | h
      · simp only [G, min_eq_left h, min_eq_left (ENNReal.ofReal_le_ofReal h)]
      · simp only [G, min_eq_right h, min_eq_right (ENNReal.ofReal_le_ofReal h)]
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi hn, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), heval]
```

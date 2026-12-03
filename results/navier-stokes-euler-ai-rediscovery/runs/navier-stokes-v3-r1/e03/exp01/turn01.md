```lean
open Filter Set
open scoped Topology

namespace ProfileEnergy

theorem small_power {q : ℝ} (hq : 0 < q) :
    Tendsto (fun s : ℝ => s ^ q) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hc : ContinuousAt (fun s : ℝ => s ^ q) 0 :=
    continuousAt_id.rpow_const (Or.inr hq.le)
  simpa [Real.zero_rpow hq.ne'] using hc.continuousWithinAt (s := Ioi (0 : ℝ))

theorem power_rigidity {k r L : ℝ} (hL : L ≠ 0)
    (h : Tendsto (fun s : ℝ => k * s ^ r) (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    r = 0 ∧ k = L := by
  have hr : r = 0 := by
    rcases lt_trichotomy r 0 with hn | hz | hp
    · have hprod := h.mul (small_power (neg_pos.mpr hn))
      have hc : Tendsto (fun _ : ℝ => k) (𝓝[>] (0 : ℝ)) (𝓝 (L * 0)) := by
        apply hprod.congr'
        filter_upwards [self_mem_nhdsWithin] with s hs
        change k * s ^ r * s ^ (-r) = k
        rw [mul_assoc, ← Real.rpow_add (show 0 < s from hs), add_neg_cancel,
          Real.rpow_zero, mul_one]
      have hk : k = L * 0 := tendsto_nhds_unique tendsto_const_nhds hc
      have hk' : k = 0 := by simpa using hk
      subst k
      have hh : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
        simpa using h
      exact (hL (tendsto_nhds_unique hh tendsto_const_nhds)).elim
    · exact hz
    · have hh : Tendsto (fun s : ℝ => k * s ^ r) (𝓝[>] (0 : ℝ)) (𝓝 (k * 0)) :=
        tendsto_const_nhds.mul (small_power hp)
      exact (hL (by simpa using tendsto_nhds_unique h hh)).elim
  subst r
  have hh : Tendsto (fun _ : ℝ => k) (𝓝[>] (0 : ℝ)) (𝓝 L) := by simpa using h
  exact ⟨rfl, tendsto_nhds_unique tendsto_const_nhds hh⟩

theorem select_rate {a b E D C : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hE : 0 < E) (hD : 0 < D)
    (hbal : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      |(3*b - 2*a)*E * s^(2*b - 1) - 2*D| ≤ C * s^(a + 2*b)) :
    b = 1/2 ∧ a < 3/4 ∧ (3*b - 2*a)*E = 2*D := by
  have herr : Tendsto (fun s : ℝ => C * s ^ (a + 2*b)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul (small_power (show 0 < a + 2*b by linarith))
  have hlo : Tendsto (fun s : ℝ => 2*D - C*s^(a+2*b)) (𝓝[>] (0 : ℝ)) (𝓝 (2*D)) := by
    simpa using (tendsto_const_nhds (x := 2*D)).sub herr
  have hhi : Tendsto (fun s : ℝ => 2*D + C*s^(a+2*b)) (𝓝[>] (0 : ℝ)) (𝓝 (2*D)) := by
    simpa using (tendsto_const_nhds (x := 2*D)).add herr
  have hlim : Tendsto (fun s : ℝ => (3*b-2*a)*E*s^(2*b-1)) (𝓝[>] (0 : ℝ)) (𝓝 (2*D)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    · filter_upwards [hbal] with s hs
      linarith only [(abs_le.mp hs).1]
    · filter_upwards [hbal] with s hs
      linarith only [(abs_le.mp hs).2]
  obtain ⟨hr, hk⟩ := power_rigidity (show 2*D ≠ 0 by positivity) hlim
  have hb' : b = 1/2 := by linarith
  have hpos : 0 < (3*b-2*a)*E := by rw [hk]; positivity
  have hcoef := (mul_pos_iff_of_pos_right hE).mp hpos
  exact ⟨hb', by linarith, hk⟩

end ProfileEnergy
```

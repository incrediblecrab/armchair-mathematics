```lean
open Filter Set
open scoped Topology

namespace ProfileEnergy

theorem small_power {q : ℝ} (hq : 0 < q) :
    Tendsto (fun s : ℝ => s ^ q) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hc : ContinuousAt (fun s : ℝ => s ^ q) 0 :=
    continuousAt_id.rpow_const (Or.inr hq.le)
  have h := hc.continuousWithinAt (s := Ioi (0 : ℝ))
  change Tendsto (fun s : ℝ => s ^ q) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) ^ q)) at h
  rwa [Real.zero_rpow hq.ne'] at h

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

theorem normalize_energy_identity {a b E D C : ℝ} {work : ℝ → ℝ}
    (hid : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      (3*b-2*a)*E*s^(3*b-2*a-1) = 2*D*s^(b-2*a) - 2*work s)
    (hw : ∀ᶠ s in 𝓝[>] (0 : ℝ), |work s| ≤ C*s^(3*b-a)) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      |(3*b-2*a)*E*s^(2*b-1) - 2*D| ≤ (2*C)*s^(a+2*b) := by
  filter_upwards [hid, hw, self_mem_nhdsWithin] with s hi hw' hs'
  have hs : 0 < s := hs'
  have hp (u : ℝ) : s^u * s^(2*a-b) = s^(u+(2*a-b)) :=
    (Real.rpow_add hs _ _).symm
  have hm :
      ((3*b-2*a)*E*s^(3*b-2*a-1))*s^(2*a-b) =
        (2*D*s^(b-2*a) - 2*work s)*s^(2*a-b) :=
    congrArg (fun z : ℝ => z * s^(2*a-b)) hi
  rw [mul_assoc ((3*b-2*a)*E), hp, show 3*b-2*a-1+(2*a-b) = 2*b-1 by ring,
    sub_mul (2*D*s^(b-2*a)) (2*work s), mul_assoc (2*D), hp,
    show b-2*a+(2*a-b) = 0 by ring, Real.rpow_zero, mul_one] at hm
  have hd : (3*b-2*a)*E*s^(2*b-1) - 2*D = -(2*work s*s^(2*a-b)) := by
    linarith only [hm]
  calc
    |(3*b-2*a)*E*s^(2*b-1) - 2*D| = 2 * |work s| * s^(2*a-b) := by
      rw [hd, abs_neg, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
        abs_of_nonneg (Real.rpow_nonneg hs.le _)]
    _ ≤ 2*(C*s^(3*b-a))*s^(2*a-b) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw' (by norm_num))
        (Real.rpow_nonneg hs.le _)
    _ = (2*C)*(s^(3*b-a)*s^(2*a-b)) := by ring
    _ = (2*C)*s^(a+2*b) := by rw [hp, show 3*b-a+(2*a-b) = a+2*b by ring]

theorem restart_lower {a W c : ℝ} (hc : 0 < c)
    (hr : ∀ᶠ s in 𝓝[>] (0 : ℝ), c ≤ s^(1/2 : ℝ) * (s^(-a)*W)) :
    1/2 ≤ a := by
  by_contra! ha
  have hz : Tendsto (fun s : ℝ => s^((1/2 : ℝ)-a)*W) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (small_power (sub_pos.mpr ha)).mul (tendsto_const_nhds (x := W))
  have hn : c ≤ 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hz
    filter_upwards [hr, self_mem_nhdsWithin] with s hs hp
    rwa [← mul_assoc, ← Real.rpow_add (show 0 < s from hp), ← sub_eq_add_neg] at hs
  exact hc.not_ge hn

theorem energy_restart_screen {a b E D ν C W c : ℝ} {work : ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hE : 0 < E) (hD : 0 < D) (hν : 0 < ν)
    (hid : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      (3*b-2*a)*E*s^(3*b-2*a-1) = 2*(ν*D)*s^(b-2*a) - 2*work s)
    (hw : ∀ᶠ s in 𝓝[>] (0 : ℝ), |work s| ≤ C*s^(3*b-a))
    (hc : 0 < c)
    (hr : ∀ᶠ s in 𝓝[>] (0 : ℝ), c ≤ s^(1/2 : ℝ) * (s^(-a)*W)) :
    b = 1/2 ∧ 1/2 ≤ a ∧ a < 3/4 ∧ ν*D = (3/4-a)*E ∧ 4*(ν*D) ≤ E ∧
      (∀ᶠ s in 𝓝[>] (0 : ℝ), work s = 0) := by
  obtain ⟨hb', ha', hk⟩ := select_rate ha hb hE (mul_pos hν hD)
    (normalize_energy_identity hid hw)
  have hlo := restart_lower hc hr
  have hexp : 3*b-2*a-1 = b-2*a := by linarith only [hb']
  have hzero : ∀ᶠ s in 𝓝[>] (0 : ℝ), work s = 0 := by
    filter_upwards [hid] with s hs
    rw [hexp, hk] at hs
    linarith only [hs]
  rw [hb'] at hk
  have hDE : ν*D = (3/4-a)*E := by linarith only [hk]
  refine ⟨hb', hlo, ha', hDE, ?_, hzero⟩
  nlinarith only [hDE, mul_nonneg (sub_nonneg.mpr hlo) hE.le]

private abbrev X := EuclideanSpace ℝ (Fin 3)

theorem uniform_force_bound {f : X → ℝ → X} (hf : AdmissibleForce f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x t, 0 ≤ t → ‖f x t‖ ≤ M := by
  obtain ⟨C, hC⟩ := hf.decay 0 0
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x t ht
  have hh : ‖(↿f) (x,t)‖ ≤ C := by simpa using hC x t ht
  exact hh.trans (le_max_left _ _)

end ProfileEnergy
```

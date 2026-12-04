```lean
namespace EtaCrossings

open Complex Set Metric

private theorem weighted_jensen_disk {f : ℂ → ℂ} {c : ℂ} {M : ℝ}
    (hM : 1 ≤ M) (hf : AnalyticOnNhd ℂ f (closedBall c (5 / 2)))
    (hc : 1 / 4 ≤ ‖f c‖) (ho : ∀ z ∈ sphere c (5 / 2), ‖f z‖ ≤ M)
    (S : Finset ℂ) (hS : ∀ z ∈ S, z ∈ closedBall c (9 / 4)) :
    (∑ z ∈ S, ((analyticOrderAt f z).toNat : ℝ)) * Real.log (10 / 9) ≤
      Real.log (4 * M) := by
  classical
  let R : ℝ := 5 / 2
  have hR : 0 ≤ R := by norm_num [R]
  have ha : |R| = R := abs_of_nonneg hR
  have hcR : c ∈ closedBall c R := mem_closedBall_self hR
  have hc' : f c ≠ 0 := by
    intro he
    rw [he, norm_zero] at hc
    norm_num at hc
  let D := MeromorphicOn.divisor f (closedBall c R)
  let w := fun z : ℂ => (D z : ℝ) * Real.log (R * ‖c - z‖⁻¹)
  have horder (z : ℂ) (hz : z ∈ closedBall c R) :
      D z = ((analyticOrderAt f z).toNat : ℤ) := by
    have hn : analyticOrderAt f z ≠ ⊤ := by
      intro ht
      exact hc' (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_closedBall hz (analyticOrderAt_eq_top.mp ht) hcR)
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℕ∞) = analyticOrderAt f z :=
      WithTop.ne_top_iff_exists.mp hn
    change MeromorphicOn.divisor f (closedBall c R) z = _
    rw [hf.meromorphicOn.divisor_apply hz, (hf z hz).meromorphicOrderAt_eq, ← hk] <;> rfl
  have hd {z : ℂ} {a : ℝ} (hz : z ∈ closedBall c a) : ‖c - z‖ ≤ a := by
    rw [← dist_eq_norm, dist_comm]
    exact hz
  have hr {z : ℂ} (hne : z ≠ c) {L : ℝ} (h : L * ‖c - z‖ ≤ R) :
      L ≤ R * ‖c - z‖⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))).mpr h
  have hnon (z : ℂ) : 0 ≤ w z := by
    by_cases hz : D z = 0
    · simp [w, hz]
    by_cases he : z = c
    · simp [w, he]
    have hb : z ∈ closedBall c R := D.supportWithinDomain hz
    have hDz : 0 ≤ (D z : ℝ) := by rw [horder z hb]; positivity
    exact mul_nonneg hDz (Real.log_nonneg (hr he (by simpa using hd hb)))
  have hlow (z : ℂ) (hz : z ∈ S) :
      ((analyticOrderAt f z).toNat : ℝ) * Real.log (10 / 9) ≤ w z := by
    have hi := hS z hz
    have hb : z ∈ closedBall c R :=
      closedBall_subset_closedBall (by norm_num [R] : (9 / 4 : ℝ) ≤ R) hi
    by_cases he : z = c
    · subst z
      have h0 : analyticOrderAt f c = 0 := analyticOrderAt_eq_zero.mpr (Or.inr hc')
      simp [w, h0]
    have hrat : 10 / 9 ≤ R * ‖c - z‖⁻¹ :=
      hr he (by dsimp [R]; linarith [hd hi])
    simpa only [w, horder z hb, Int.cast_natCast] using
      mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num : (0 : ℝ) < 10 / 9) hrat)
        (Nat.cast_nonneg (α := ℝ) (analyticOrderAt f z).toNat)
  have hfin := D.finiteSupport (isCompact_closedBall c R)
  let F := hfin.toFinset ∪ S
  have hsup : Function.support w ⊆ (↑F : Set ℂ) := by
    intro z hz
    have hn : D z ≠ 0 := fun he => hz (by simp [w, he])
    exact Finset.mem_union.mpr (Or.inl (hfin.mem_toFinset.mpr hn))
  have hcount :
      (∑ z ∈ S, ((analyticOrderAt f z).toNat : ℝ)) * Real.log (10 / 9) ≤
        ∑ᶠ z, w z := by
    rw [Finset.sum_mul, finsum_eq_sum_of_support_subset w (s := F) hsup]
    exact (Finset.sum_le_sum hlow).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (show S ⊆ F from fun _ hz => Finset.mem_union.mpr (Or.inr hz))
      (fun z _ _ => hnon z))
  have hf' : AnalyticOnNhd ℂ f (closedBall c |R|) := by simpa only [ha] using hf
  have hj := hf'.circleAverage_log_norm (R := R) hc'
  rw [ha] at hj
  change Real.circleAverage (fun z => Real.log ‖f z‖) c R =
    (∑ᶠ z, w z) + Real.log ‖f c‖ at hj
  have hi : CircleIntegrable (fun z => Real.log ‖f z‖) c R := by
    apply MeromorphicOn.circleIntegrable_log_norm
    rw [ha]
    intro z hz
    exact hf.meromorphicOn z (mem_sphere.mp hz).le
  have hu : Real.circleAverage (fun z => Real.log ‖f z‖) c R ≤ Real.log M := by
    rw [← Real.circleAverage_const (Real.log M) c R]
    apply Real.circleAverage_mono hi (ContinuousOn.circleIntegrable hR continuousOn_const)
    intro z hz
    rw [ha] at hz
    by_cases he : f z = 0
    · simpa [he] using Real.log_nonneg hM
    · exact Real.log_le_log (norm_pos_iff.mpr he) (ho z hz)
  rw [hj] at hu
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 4) hc
  calc
    _ ≤ Real.log M - Real.log (1 / 4) := by linarith only [hcount, hu, hl]
    _ = _ := by
      rw [← Real.log_div (by linarith : M ≠ 0) (by norm_num)]
      congr 1
      ring

/-- Each unit-height cell fits in an inner disk, including the part of the strip
left of the critical line. The Jensen bound counts orders, not distinct zeros. -/
theorem zeroCount_le_disk_majorant {T M : ℝ} {f : ℂ → ℂ} (hM : 1 ≤ M)
    (hord : ∀ z ∈ nontrivialZerosUpTo T, zetaZeroOrder z ≤ (analyticOrderAt f z).toNat)
    (hdisk : ∀ j : ℕ, j ≤ ⌊T⌋₊ →
      let c : ℂ := 2 + (j : ℂ) * I
      AnalyticOnNhd ℂ f (closedBall c (5 / 2)) ∧ 1 / 4 ≤ ‖f c‖ ∧
        ∀ z ∈ sphere c (5 / 2), ‖f z‖ ≤ M) :
    (zeroCount T : ℝ) * Real.log (10 / 9) ≤
      ((⌊T⌋₊ : ℝ) + 1) * Real.log (4 * M) := by
  classical
  let g := (nontrivialZerosUpTo T).indicator zetaZeroOrder
  have hzero : zeroCount T = ∑ᶠ z, g z := by rw [zeroCount, finsum_mem_def]
  by_cases hfin : (Function.support g).Finite
  case neg =>
    rw [hzero, finsum_of_not_hasFiniteSupport hfin, Nat.cast_zero, zero_mul]
    exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  let F := hfin.toFinset
  have hF (z : ℂ) : z ∈ F ↔ g z ≠ 0 := hfin.mem_toFinset
  have hZ (z : ℂ) (hz : z ∈ F) : z ∈ nontrivialZerosUpTo T := by
    by_contra hn
    exact (hF z).mp hz (by simp [g, hn])
  let c := fun j : ℕ => (2 : ℂ) + (j : ℂ) * I
  let K := Finset.range (⌊T⌋₊ + 1)
  let cell := fun j : ℕ => F.filter (fun z => ⌊z.im⌋₊ = j)
  let w := fun z : ℂ => (g z : ℝ) * Real.log (10 / 9)
  have hball (j : ℕ) (z : ℂ) (hz : z ∈ cell j) : z ∈ closedBall (c j) (9 / 4) := by
    obtain ⟨hzF, hj⟩ := Finset.mem_filter.mp hz
    obtain ⟨⟨_, hβ, hβ'⟩, hγ, _⟩ := hZ z hzF
    have h₁ : (⌊z.im⌋₊ : ℝ) ≤ z.im := Nat.floor_le hγ.le
    have h₂ : z.im < (⌊z.im⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    change ⌊z.im⌋₊ = j at hj
    rw [hj] at h₁ h₂
    have hre : (z - c j).re = z.re - 2 := by simp [c, Complex.sub_re]
    have him : (z - c j).im = z.im - (j : ℝ) := by simp [c, Complex.sub_im]
    have hsq : ‖z - c j‖ ^ 2 = (z.re - 2)^2 + (z.im - (j : ℝ))^2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him] <;> ring
    have hβsq : (z.re - 2)^2 ≤ 4 := by
      nlinarith only [mul_nonneg hβ.le (show 0 ≤ 4 - z.re by linarith)]
    have hγsq : (z.im - (j : ℝ))^2 ≤ 1 := by
      nlinarith only [mul_nonneg (show 0 ≤ 1 - (z.im - (j : ℝ)) by linarith)
        (show 0 ≤ 1 + (z.im - (j : ℝ)) by linarith)]
    rw [Metric.mem_closedBall, dist_eq_norm]
    nlinarith only [hsq, hβsq, hγsq, sq_nonneg (‖z - c j‖ - 9 / 4)]
  have hsum : ∑ j ∈ K, ∑ z ∈ cell j, w z = ∑ z ∈ F, w z := by
    simp only [cell, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z hz
    have hk : ⌊z.im⌋₊ ∈ K :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (hZ z hz).2.2))
    simp [hk]
  have hlocal (j : ℕ) (hj : j ∈ K) : ∑ z ∈ cell j, w z ≤ Real.log (4 * M) := by
    obtain ⟨ha, hc, ho⟩ := hdisk j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    calc
      _ ≤ ∑ z ∈ cell j, ((analyticOrderAt f z).toNat : ℝ) * Real.log (10 / 9) := by
        apply Finset.sum_le_sum
        intro z hz
        have hm := hZ z (Finset.mem_filter.mp hz).1
        have he : g z = zetaZeroOrder z := Set.indicator_of_mem hm _
        dsimp only [w]
        rw [he]
        apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by norm_num))
        exact_mod_cast hord z hm
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact weighted_jensen_disk hM ha hc ho (cell j) (hball j)
  have hn : zeroCount T = ∑ z ∈ F, g z :=
    hzero.trans (finsum_eq_sum_of_support_subset g (s := F)
      (fun z hz => (hF z).mpr hz))
  calc
    _ = ∑ z ∈ F, w z := by rw [hn, Nat.cast_sum, Finset.sum_mul]
    _ = ∑ j ∈ K, ∑ z ∈ cell j, w z := hsum.symm
    _ ≤ ∑ _j ∈ K, Real.log (4 * M) := Finset.sum_le_sum hlocal
    _ = _ := by simp [K, nsmul_eq_mul]

end EtaCrossings
```

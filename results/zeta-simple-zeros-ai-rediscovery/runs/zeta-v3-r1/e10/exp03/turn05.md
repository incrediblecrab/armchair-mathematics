```lean
namespace EtaCrossings

open Complex Set Filter Metric MeasureTheory
open scoped Topology

theorem divisor_nat_on_disk {f : ℂ → ℂ} {c z : ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hcR : c ∈ closedBall c R)
    (hc : f c ≠ 0) (hz : z ∈ closedBall c R) :
    ∃ k : ℕ, MeromorphicOn.divisor f (closedBall c R) z = (k : ℤ) ∧
      (f z = 0 → 1 ≤ k) := by
  have hnt : analyticOrderAt f z ≠ ⊤ := by
    intro ht
    exact hc (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_closedBall hz (analyticOrderAt_eq_top.mp ht) hcR)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ENat) = analyticOrderAt f z :=
    WithTop.ne_top_iff_exists.mp hnt
  refine ⟨k, ?_, ?_⟩
  · rw [hf.meromorphicOn.divisor_apply hz, (hf z hz).meromorphicOrderAt_eq, ← hk]
    rfl
  · intro hzero
    by_contra! hbad
    have hk0 : k = 0 := by omega
    have ha0 : analyticOrderAt f z = 0 := by simp [← hk, hk0]
    exact (analyticOrderAt_eq_zero.mp ha0).elim (fun h => h (hf z hz)) (fun h => h hzero)

theorem disk_crossing_bound {f : ℂ → ℂ} {c : ℂ} (t : ℝ)
    (hf : AnalyticOnNhd ℂ f (closedBall c (7 / 4)))
    (hcenter : 1 / 4 ≤ ‖f c‖)
    (houter : ∀ z ∈ sphere c (7 / 4), ‖f z‖ ≤ 4 * (|t| + 4))
    (S : Finset ℂ) (hS : ∀ z ∈ S, z ∈ closedBall c (3 / 2) ∧ f z = 0) :
    (S.card : ℝ) * Real.log (7 / 6) ≤ Real.log (16 * (|t| + 4)) := by
  classical
  let R : ℝ := 7 / 4
  let M : ℝ := 4 * (|t| + 4)
  have hR : 0 ≤ R := by norm_num [R]
  have ha := abs_of_nonneg hR
  have hM : 1 ≤ M := by dsimp [M]; linarith [abs_nonneg t]
  have hc : f c ≠ 0 := by
    intro he
    rw [he, norm_zero] at hcenter
    norm_num at hcenter
  have hcR : c ∈ closedBall c R := mem_closedBall_self hR
  let D := MeromorphicOn.divisor f (closedBall c R)
  let w := fun z : ℂ => (D z : ℝ) * Real.log (R * ‖c - z‖⁻¹)
  have hfin := D.finiteSupport (isCompact_closedBall c R)
  let F := hfin.toFinset
  have hF (z : ℂ) : z ∈ F ↔ D z ≠ 0 := hfin.mem_toFinset
  have hb (z : ℂ) (hz : z ∈ F) : z ∈ closedBall c R :=
    D.supportWithinDomain ((hF z).mp hz)
  have hd {z : ℂ} {a : ℝ} (hz : z ∈ closedBall c a) : ‖c - z‖ ≤ a := by
    rw [← dist_eq_norm, dist_comm]
    exact hz
  have hratio {z : ℂ} (hz : z ≠ c) {L : ℝ} (h : L * ‖c-z‖ ≤ R) :
      L ≤ R * ‖c-z‖⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hz.symm))).mpr h
  have hposz (z : ℂ) (hz : z ∈ S) : 1 ≤ D z := by
    obtain ⟨hzi, hz0⟩ := hS z hz
    have hzR : z ∈ closedBall c R :=
      closedBall_subset_closedBall (by norm_num [R] : (3 / 2 : ℝ) ≤ R) hzi
    obtain ⟨k, hk, hpos⟩ := divisor_nat_on_disk hf hcR hc hzR
    change (1 : ℤ) ≤ MeromorphicOn.divisor f (closedBall c R) z
    rw [hk]
    exact_mod_cast hpos hz0
  have hsub : S ⊆ F := by
    intro z hz
    exact (hF z).mpr (by have := hposz z hz; omega)
  have hlow (z : ℂ) (hz : z ∈ S) : Real.log (7/6) ≤ w z := by
    obtain ⟨hzi, hz0⟩ := hS z hz
    have hne : z ≠ c := fun he => hc (he ▸ hz0)
    have hr : 7/6 ≤ R * ‖c-z‖⁻¹ := hratio hne (by dsimp [R]; linarith [hd hzi])
    have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 7/6) hr
    have h1 : (1 : ℝ) ≤ (D z : ℝ) := by exact_mod_cast hposz z hz
    exact hl.trans (le_mul_of_one_le_left
      ((Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 7/6)).trans hl) h1)
  have hnon (z : ℂ) (hz : z ∈ F) : 0 ≤ w z := by
    by_cases he : z = c
    · simp [w, he]
    obtain ⟨k, hk, _⟩ := divisor_nat_on_disk hf hcR hc (hb z hz)
    have hD : 0 ≤ D z := by change 0 ≤ MeromorphicOn.divisor _ _ _; rw [hk]; positivity
    exact mul_nonneg (by exact_mod_cast hD)
      (Real.log_nonneg (hratio he (by simpa using hd (hb z hz))))
  have hcount : (S.card : ℝ) * Real.log (7/6) ≤ ∑ᶠ z, w z := by
    rw [finsum_eq_sum_of_support_subset w (s := F) (by
      intro z hz
      apply (hF z).mpr
      intro he
      exact hz (by simp [w, he]))]
    calc
      _ = ∑ z ∈ S, Real.log (7/6) := by simp [nsmul_eq_mul]
      _ ≤ ∑ z ∈ S, w z := Finset.sum_le_sum hlow
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z hz _ => hnon z hz)
  have hf' : AnalyticOnNhd ℂ f (closedBall c |R|) := by rwa [ha]
  have hj := hf'.circleAverage_log_norm (R := R) hc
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
    · exact Real.log_le_log (norm_pos_iff.mpr he) (houter z hz)
  rw [hj] at hu
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 4) hcenter
  calc
    _ ≤ Real.log M - Real.log (1/4) := by linarith
    _ = _ := by
      rw [← Real.log_div (by linarith : M ≠ 0) (by norm_num)]
      congr 1
      dsimp [M]
      ring

theorem horizontal_crossings_of_eta_bounds (η : ℂ → ℂ) (t : ℝ)
    (ha : ∀ s : ℂ, 0 < s.re → AnalyticAt ℂ η s)
    (hb : ∀ s : ℂ, 0 < s.re → ‖η s‖ ≤ ‖s‖ / s.re)
    (hconj : ∀ x : ℝ, η ((x : ℂ) - (t : ℂ) * I) =
      (starRingEnd ℂ) (η ((x : ℂ) + (t : ℂ) * I)))
    (hbase : 1 / 4 ≤ (η (2 + (t : ℂ) * I)).re)
    (S : Finset ℝ) (hS : ∀ x ∈ S, x ∈ Icc (1 / 2 : ℝ) 2 ∧
      (η ((x : ℂ) + (t : ℂ) * I)).re = 0) :
    (S.card : ℝ) * Real.log (7 / 6) ≤ Real.log (16 * (|t| + 4)) := by
  classical
  let u := (t : ℂ) * I
  let F := fun z : ℂ => (η (z + u) + η (z - u)) / 2
  have hreal (x : ℝ) : F (x : ℂ) = ((η ((x : ℂ) + u)).re : ℂ) := by
    dsimp only [F]
    rw [hconj x]
    apply (div_eq_iff (by norm_num : (2 : ℂ) ≠ 0)).mpr
    apply Complex.ext <;> simp <;> ring
  have hgeom (z : ℂ) (hz : z ∈ closedBall (2 : ℂ) (7 / 4)) :
      1 / 4 ≤ z.re ∧ ‖z‖ ≤ 15 / 4 := by
    have hd : ‖z - 2‖ ≤ 7 / 4 := by simpa only [mem_closedBall, dist_eq_norm] using hz
    have hr := (abs_le.mp ((Complex.abs_re_le_norm (z-2)).trans hd)).1
    have hn := norm_add_le (z-2) (2 : ℂ)
    norm_num at hr hn
    constructor <;> linarith
  have hf : AnalyticOnNhd ℂ F (closedBall 2 (7 / 4)) := by
    intro z hz
    have hp : 0 < z.re := by linarith [(hgeom z hz).1]
    have ap : AnalyticAt ℂ (fun w : ℂ => w + u) z := analyticAt_id.add analyticAt_const
    have am : AnalyticAt ℂ (fun w : ℂ => w - u) z := analyticAt_id.sub analyticAt_const
    have hap : AnalyticAt ℂ (fun w : ℂ => η (w+u)) z :=
      (ha (z+u) (by simpa [u] using hp)).comp ap
    have ham : AnalyticAt ℂ (fun w : ℂ => η (w-u)) z :=
      (ha (z-u) (by simpa [u] using hp)).comp am
    exact (hap.add ham).div analyticAt_const (by norm_num : (2 : ℂ) ≠ 0)
  have hc : 1 / 4 ≤ ‖F 2‖ := by
    have hh : F 2 = ((η (2+u)).re : ℂ) := by simpa using hreal 2
    have hn : 0 ≤ (η (2+u)).re := (by norm_num : (0 : ℝ) ≤ 1/4).trans hbase
    rw [hh]
    simpa [abs_of_nonneg hn] using hbase
  have ho (z : ℂ) (hz : z ∈ sphere (2 : ℂ) (7/4)) : ‖F z‖ ≤ 4 * (|t| + 4) := by
    obtain ⟨hr, hn⟩ := hgeom z (mem_sphere.mp hz).le
    have hu : ‖u‖ = |t| := by simp [u]
    have hpos : 0 ≤ |t| + 4 := by positivity
    have aux (v : ℂ) (hv : v.re = z.re) (hnv : ‖v‖ ≤ |t| + 4) :
        ‖η v‖ ≤ 4 * (|t| + 4) := by
      have hp : 0 < v.re := by linarith
      apply (hb v hp).trans
      apply (div_le_iff₀ hp).mpr
      rw [hv]
      nlinarith only [hnv, mul_nonneg (sub_nonneg.mpr hr) hpos]
    have hp := aux (z+u) (by simp [u]) (by linarith [norm_add_le z u])
    have hm := aux (z-u) (by simp [u]) (by linarith [norm_sub_le z u])
    calc
      ‖F z‖ = ‖η (z+u) + η (z-u)‖ / 2 := by simp [F]
      _ ≤ _ := by linarith [norm_add_le (η (z+u)) (η (z-u))]
  let e : ℝ ↪ ℂ := ⟨Complex.ofReal, Complex.ofReal_injective⟩
  have hc' := disk_crossing_bound t hf hc ho (S.map e) (by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨⟨hx₁, hx₂⟩, hzero⟩ := hS x hx
    change (x : ℂ) ∈ closedBall 2 (3 / 2) ∧ F (x : ℂ) = 0
    constructor
    · have hxabs : |x - 2| ≤ 3 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hxnorm : ‖((x - 2 : ℝ) : ℂ)‖ ≤ 3 / 2 := by
        first
        | simpa only [Complex.norm_real, Real.norm_eq_abs] using hxabs
        | simpa [-Complex.ofReal_sub] using hxabs
      simpa [mem_closedBall, dist_eq_norm, Complex.ofReal_sub] using hxnorm
    · rw [hreal, hzero, Complex.ofReal_zero])
  simpa using hc'

theorem paired_term_bound {s : ℂ} (hs : 0 < s.re) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    ‖(a : ℂ) ^ (-s) - (b : ℂ) ^ (-s)‖ ≤
      ‖s‖ / s.re * (a ^ (-s.re) - b ^ (-s.re)) := by
  have hxpos (x : ℝ) (hx : x ∈ uIcc a b) : 0 < x := by
    rw [uIcc_of_le hab] at hx
    exact ha.trans_le hx.1
  have hns : -s ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  have hns' : -s - 1 ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  let g := fun x : ℝ => -s * (x : ℂ) ^ (-s - 1)
  have hcont : ContinuousOn g (uIcc a b) := by
    intro x hx
    exact (continuousAt_const.mul
      (hasDerivAt_ofReal_cpow_const (hxpos x hx).ne' hns').continuousAt).continuousWithinAt
  have dC (x : ℝ) (hx : x ∈ uIcc a b) :
      HasDerivAt (fun y : ℝ => (y : ℂ) ^ (-s)) (g x) x :=
    hasDerivAt_ofReal_cpow_const (hxpos x hx).ne' hns
  have dR (x : ℝ) (hx : x ∈ uIcc a b) :
      HasDerivAt (fun y : ℝ => -(‖s‖ / s.re) * y ^ (-s.re)) ‖g x‖ x := by
    have hn : ‖g x‖ = ‖s‖ * x ^ (-s.re - 1) := by
      simp only [g, norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos (hxpos x hx),
        Complex.sub_re, Complex.neg_re, Complex.one_re]
    rw [hn]
    have hp : HasDerivAt (fun y : ℝ => y ^ (-s.re)) ((-s.re) * x ^ (-s.re - 1)) x := by
      first
      | exact Real.hasDerivAt_rpow_const (Or.inl (hxpos x hx).ne')
      | exact Real.hasDerivAt_rpow_const (hxpos x hx).ne'
      | simpa using (hasDerivAt_id x).rpow_const (p := -s.re) (Or.inl (hxpos x hx).ne')
    convert hp.const_mul (-(‖s‖ / s.re)) using 1 <;> field_simp [hs.ne'] <;> ring
  have hC := intervalIntegral.integral_eq_sub_of_hasDerivAt dC hcont.intervalIntegrable
  have hR := intervalIntegral.integral_eq_sub_of_hasDerivAt dR hcont.norm.intervalIntegrable
  calc
    ‖(a : ℂ) ^ (-s) - (b : ℂ) ^ (-s)‖ = ‖(b : ℂ) ^ (-s) - (a : ℂ) ^ (-s)‖ :=
      norm_sub_rev _ _
    _ = ‖∫ x in a..b, g x‖ := by rw [hC]
    _ ≤ ∫ x in a..b, ‖g x‖ := intervalIntegral.norm_integral_le_integral_norm hab
    _ = _ := by rw [hR]; ring

theorem paired_partial_bound {s : ℂ} (hs : 0 < s.re) (N : ℕ) :
    (∑ j ∈ Finset.range N,
      ‖((2 * (j : ℝ) + 1 : ℝ) : ℂ) ^ (-s) - ((2 * (j : ℝ) + 2 : ℝ) : ℂ) ^ (-s)‖) ≤
      ‖s‖ / s.re * (1 - (2 * (N : ℝ) + 1) ^ (-s.re)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ,
      show 2 * ((n : ℝ) + 1) + 1 = 2 * (n : ℝ) + 3 by ring]
    have hterm := paired_term_bound hs (a := 2 * (n : ℝ) + 1) (b := 2 * (n : ℝ) + 2)
      (by positivity) (by linarith)
    have htail : (2 * (n : ℝ) + 3) ^ (-s.re) ≤ (2 * (n : ℝ) + 2) ^ (-s.re) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.mpr hs.le)
    have hm := mul_le_mul_of_nonneg_left htail (div_nonneg (norm_nonneg s) hs.le)
    nlinarith only [ih, hterm, hm]

end EtaCrossings
```

```lean
open MeasureTheory Complex
open scoped BigOperators Interval

set_option maxHeartbeats 1600000 in
private theorem strip_euler_tail {s : ℂ} (hs : 0 < s.re)
    {N M : ℕ} (hN : 0 < N) (hNM : N ≤ M) :
    ‖(s - 1) * (∑ n ∈ Finset.Ico N M, (n : ℂ) ^ (-s)) +
        (M : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)‖ ≤
      (‖s - 1‖ * ‖s‖ / s.re) *
        ((N : ℝ) ^ (-s.re) - (M : ℝ) ^ (-s.re)) := by
  let H : ℝ → ℂ := fun x => (x : ℂ) ^ (1 - s)
  let F : ℝ → ℂ := fun x => (1 - s) * (x : ℂ) ^ (-s)
  let D : ℝ → ℂ := fun x => (1 - s) * ((-s) * (x : ℂ) ^ (-s - 1))
  let B : ℝ → ℝ := fun x => -(‖s - 1‖ * ‖s‖ / s.re) * x ^ (-s.re)
  have hp (z : ℂ) {x : ℝ} (hx : 0 < x) :
      HasDerivAt (fun y : ℝ => (y : ℂ) ^ z) (z * (x : ℂ) ^ (z - 1)) x := by
    have hx₀ : x ≠ 0 := hx.ne'
    have hxℂ : (x : ℂ) ≠ 0 := by exact_mod_cast hx₀
    have hsl : (x : ℂ) ∈ Complex.slitPlane := Or.inl hx
    have hz : HasDerivAt (fun w : ℂ => w ^ z)
        (z * (x : ℂ) ^ (z - 1)) (x : ℂ) := by
      apply HasStrictDerivAt.hasDerivAt
      apply hasStrictDerivAt_cpow_const <;> solve_by_elim [Or.inl, Or.inr]
    exact hz.comp_ofReal
  have hH {x : ℝ} (hx : 0 < x) : HasDerivAt H (F x) x := by
    simpa only [H, F, show (1 - s) - 1 = -s by ring] using hp (1 - s) hx
  have hF {x : ℝ} (hx : 0 < x) : HasDerivAt F (D x) x :=
    (hp (-s) hx).const_mul (1 - s)
  have hB {x : ℝ} (hx : 0 < x) : HasDerivAt B ‖D x‖ x := by
    have hr : HasDerivAt (fun y : ℝ => y ^ (-s.re))
        ((-s.re) * x ^ (-s.re - 1)) x := by
      apply Real.hasDerivAt_rpow_const
      exact Or.inl hx.ne'
    have hn : ‖(x : ℂ) ^ (-s - 1)‖ = x ^ (-s.re - 1) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx] <;> simp
    have hv : ‖D x‖ = (-(‖s - 1‖ * ‖s‖ / s.re)) *
        ((-s.re) * x ^ (-s.re - 1)) := by
      simp only [D, norm_mul, norm_neg, norm_sub_rev (1 : ℂ) s, hn]
      field_simp [hs.ne'] <;> ring
    rw [hv]
    exact hr.const_mul _
  have hpos {a b x : ℝ} (ha : 0 < a) (hab : a ≤ b) (hx : x ∈ Set.uIcc a b) :
      0 < x := by
    rw [Set.uIcc_of_le hab] at hx
    exact ha.trans_le hx.1
  have hnormInt (g : ℝ → ℂ) {a b : ℝ} (hab : a ≤ b) :
      ‖∫ x in a..b, g x‖ ≤ ∫ x in a..b, ‖g x‖ := by
    simp only [intervalIntegral.integral_of_le hab]
    exact norm_integral_le_integral_norm _
  have hosc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
      ‖F b - F a‖ ≤ B b - B a := by
    have hc : ContinuousOn D (Set.uIcc a b) := by
      intro x hx
      exact (continuousAt_const.mul (continuousAt_const.mul
        (hp (-s - 1) (hpos ha hab hx)).continuousAt)).continuousWithinAt
    have hi : IntervalIntegrable D volume a b := hc.intervalIntegrable
    have hf : (∫ x in a..b, D x) = F b - F a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx => hF (hpos ha hab hx)) hi
    have hb : (∫ x in a..b, ‖D x‖) = B b - B a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx => hB (hpos ha hab hx)) hi.norm
    rw [← hf, ← hb]
    exact hnormInt D hab
  have hcell (a : ℝ) (ha : 0 < a) :
      ‖H (a + 1) - H a - F a‖ ≤ B (a + 1) - B a := by
    have hab : a ≤ a + 1 := by linarith
    have hc : ContinuousOn F (Set.uIcc a (a + 1)) :=
      fun x hx => (hF (hpos ha hab hx)).continuousAt.continuousWithinAt
    have hi : IntervalIntegrable F volume a (a + 1) := hc.intervalIntegrable
    have he : (∫ x in a..a + 1, F x) = H (a + 1) - H a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx => hH (hpos ha hab hx)) hi
    have herr : (∫ x in a..a + 1, F x - F a) = H (a + 1) - H a - F a := by
      rw [intervalIntegral.integral_sub hi intervalIntegrable_const, he,
        intervalIntegral.integral_const, show a + 1 - a = 1 by ring, one_smul]
    rw [← herr]
    calc
      _ ≤ ∫ x in a..a + 1, ‖F x - F a‖ := hnormInt _ hab
      _ ≤ ∫ _ in a..a + 1, (B (a + 1) - B a) := by
        apply intervalIntegral.integral_mono_on hab
          (hi.sub intervalIntegrable_const).norm intervalIntegrable_const
        intro x hx
        have h₁ := hosc ha hx.1
        have h₂ := hosc (ha.trans_le hx.1) hx.2
        linarith only [h₁, h₂, norm_nonneg (F (a + 1) - F x)]
      _ = _ := by simp [intervalIntegral.integral_const]
  have hsum :
      ‖H M - H N - ∑ n ∈ Finset.Ico N M, F n‖ ≤ B M - B N := by
    induction M, hNM using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hm' : 0 < (m : ℝ) := by exact_mod_cast hN.trans_le hm
      rw [Finset.sum_Ico_succ_top hm, Nat.cast_succ]
      calc
        _ = ‖(H m - H N - ∑ n ∈ Finset.Ico N m, F n) +
              (H ((m : ℝ) + 1) - H m - F m)‖ := by congr 1 <;> abel
        _ ≤ _ := norm_add_le _ _
        _ ≤ (B m - B N) + (B ((m : ℝ) + 1) - B m) :=
          add_le_add ih (hcell _ hm')
        _ = _ := by ring
  calc
    _ = ‖H M - H N - ∑ n ∈ Finset.Ico N M, F n‖ := by
      simp only [H, F, Complex.ofReal_natCast, ← Finset.mul_sum]
      congr 1 <;> ring
    _ ≤ _ := hsum
    _ = _ := by dsimp [B]; ring

open Filter Set
open scoped Topology

set_option maxHeartbeats 3000000 in
theorem zeta_strip_truncation_error
    {s : ℂ} (hs : 0 < s.re) (htop : s.re < 1) {N : ℕ} (hN : 0 < N) :
    ‖(s - 1) * riemannZeta s -
        ((s - 1) * (∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-s)) +
          (N : ℂ) ^ (1 - s))‖ ≤
      (‖s - 1‖ * ‖s‖ / s.re) * (N : ℝ) ^ (-s.re) := by
  classical
  let A (n : ℕ) (z : ℂ) : ℂ := if n = 0 then 1 else
    (z - 1) * (∑ k ∈ Finset.Ico 1 n, (k : ℂ) ^ (-z)) + (n : ℂ) ^ (1 - z)
  let C (z : ℂ) : ℝ := ‖z - 1‖ * ‖z‖ / z.re
  have hA {n : ℕ} (hn : 0 < n) (z : ℂ) : A n z =
      (z - 1) * (∑ k ∈ Finset.Ico 1 n, (k : ℂ) ^ (-z)) +
        (n : ℂ) ^ (1 - z) := if_neg hn.ne'
  have hC {z : ℂ} (hz : 0 < z.re) : 0 ≤ C z :=
    div_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hz.le
  have step {z : ℂ} (hz : 0 < z.re) {n m : ℕ} (hn : 0 < n) (hm : n ≤ m) :
      dist (A m z) (A n z) ≤ C z * (n : ℝ) ^ (-z.re) := by
    have hadd :
        (∑ k ∈ Finset.Ico 1 n, (k : ℂ) ^ (-z)) +
        (∑ k ∈ Finset.Ico n m, (k : ℂ) ^ (-z)) =
        ∑ k ∈ Finset.Ico 1 m, (k : ℂ) ^ (-z) := by
      first
      | exact Finset.sum_Ico_consecutive _ hn hm
      | exact Finset.sum_Ico_consecutive hn hm _
      | exact?
    rw [dist_eq_norm, hA (hn.trans_le hm), hA hn]
    calc
      _ = ‖(z - 1) * (∑ k ∈ Finset.Ico n m, (k : ℂ) ^ (-z)) +
            (m : ℂ) ^ (1 - z) - (n : ℂ) ^ (1 - z)‖ := by
              rw [← hadd]; congr 1; ring
      _ ≤ _ := strip_euler_tail hz hn hm
      _ ≤ C z * (n : ℝ) ^ (-z.re) :=
        mul_le_mul_of_nonneg_left
          (sub_le_self _ (Real.rpow_nonneg (Nat.cast_nonneg m) _)) (hC hz)
  have decay (a : ℝ) (ha : 0 < a) :
      Tendsto (fun n : ℕ => (n : ℝ) ^ (-a)) atTop (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => t ^ (-a)) atTop (𝓝 0) := by
      first | exact tendsto_rpow_neg_atTop ha | exact?
    exact h.comp tendsto_natCast_atTop_atTop
  have decay' (b a : ℝ) (ha : 0 < a) :
      Tendsto (fun n : ℕ => b * (n : ℝ) ^ (-a)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (decay a ha).const_mul b
  have hex (z : ℂ) : ∃ w : ℂ, 0 < z.re →
      Tendsto (fun n => A n z) atTop (𝓝 w) := by
    by_cases hz : 0 < z.re
    · have hc : CauchySeq (fun n => A n z) := by
        apply Metric.cauchySeq_iff'.mpr
        intro ε hε
        obtain ⟨k, hk⟩ := eventually_atTop.1
          ((decay' (C z) z.re hz).eventually (gt_mem_nhds hε))
        refine ⟨max 1 k, fun m hm => ?_⟩
        have hpos : 0 < max 1 k := Nat.zero_lt_one.trans_le (le_max_left 1 k)
        have h := (step hz hpos hm).trans_lt (hk _ (le_max_right 1 k))
        first | exact h | simpa only [dist_comm] using h
      obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hc
      exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun h => (hz h).elim⟩
  choose f hf using hex
  have err {z : ℂ} (hz : 0 < z.re) {n : ℕ} (hn : 0 < n) :
      dist (f z) (A n z) ≤ C z * (n : ℝ) ^ (-z.re) := by
    apply le_of_tendsto ((hf z hz).dist tendsto_const_nhds)
    filter_upwards [eventually_ge_atTop n] with m hm using step hz hn hm
  have hdA (n : ℕ) : Differentiable ℂ (A n) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa only [A, if_true] using
        (differentiable_const (c := (1 : ℂ)) : Differentiable ℂ (fun _ : ℂ => (1 : ℂ)))
    have hdterm (k : ℕ) (hk : k ∈ Finset.Ico 1 n) :
        Differentiable ℂ (fun z : ℂ => (k : ℂ) ^ (-z)) := by
      have hk' : 0 < k := (Finset.mem_Ico.mp hk).1
      have hk₀ : (k : ℂ) ≠ 0 := by exact_mod_cast hk'.ne'
      simp only [Complex.cpow_def_of_ne_zero hk₀]
      fun_prop
    have hds : Differentiable ℂ
        (fun z : ℂ => ∑ k ∈ Finset.Ico 1 n, (k : ℂ) ^ (-z)) := by
      first
      | exact Differentiable.fun_sum hdterm
      | exact Differentiable.sum hdterm
      | exact?
    have hn₀ : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have hdp : Differentiable ℂ (fun z : ℂ => (n : ℂ) ^ (1 - z)) := by
      simp only [Complex.cpow_def_of_ne_zero hn₀]
      fun_prop
    have hsub : Differentiable ℂ (fun z : ℂ => z - 1) := by fun_prop
    simp only [A, if_neg hn.ne']
    first
    | exact fun z => ((hsub z).mul (hds z)).add (hdp z)
    | exact Differentiable.fun_add (Differentiable.fun_mul hsub hds) hdp
    | fun_prop (disch := assumption)
    | convert (hsub.mul hds).add hdp using 1 <;> rfl
  have hdf (z : ℂ) (hz : 0 < z.re) : DifferentiableAt ℂ f z := by
    let a := z.re / 2
    let L := C z + 1
    let V : Set ℂ := {w | a < w.re} ∩ {w | ‖w - 1‖ * ‖w‖ < L * w.re}
    have ha : 0 < a := half_pos hz
    have hL : 0 ≤ L := by dsimp [L]; linarith [hC hz]
    have ho : IsOpen V := by
      apply IsOpen.inter
      · exact isOpen_lt continuous_const Complex.continuous_re
      · apply isOpen_lt <;> fun_prop
    have hzV : z ∈ V := by
      refine ⟨by dsimp [a]; linarith, ?_⟩
      exact (div_lt_iff₀ hz).mp (show C z < L by dsimp [L]; linarith)
    have hu : TendstoUniformlyOn A f atTop V := by
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      filter_upwards [eventually_ge_atTop (1 : ℕ),
        (decay' L a ha).eventually (gt_mem_nhds hε)] with n hn hnε
      intro w hw
      have hw₁ : a < w.re := hw.1
      have hw₂ : 0 < w.re := ha.trans hw₁
      have hc : C w ≤ L := ((div_lt_iff₀ hw₂).2 hw.2).le
      have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hp := Real.rpow_le_rpow_of_exponent_le hn₁ (neg_le_neg hw₁.le)
      have h := (err hw₂ hn).trans_lt
        ((mul_le_mul hc hp (Real.rpow_nonneg (Nat.cast_nonneg n) _) hL).trans_lt hnε)
      first | exact h | simpa only [dist_comm] using h
    have hloc : TendstoLocallyUniformlyOn A f atTop V := hu.tendstoLocallyUniformlyOn
    have hall (n : ℕ) : DifferentiableOn ℂ (A n) V := (hdA n).differentiableOn
    have hev : ∀ᶠ n : ℕ in atTop, DifferentiableOn ℂ (A n) V :=
      Eventually.of_forall hall
    have hdiff : DifferentiableOn ℂ f V := by
      first | apply hloc.differentiableOn <;> assumption | exact?
    exact hdiff.differentiableAt (ho.mem_nhds hzV)
  have hagree (z : ℂ) (hz : 1 < z.re) : f z = (z - 1) * riemannZeta z := by
    let g : ℕ → ℂ := fun k => 1 / ((k : ℂ) + 1) ^ z
    have he : riemannZeta z = ∑' k : ℕ, g k := by
      dsimp only [g]
      first
      | exact zeta_eq_tsum_one_div_nat_add_one_cpow hz
      | simpa only [Nat.cast_add, Nat.cast_one] using zeta_eq_tsum_one_div_nat_add_one_cpow hz
      | exact?
    have hg : Summable g := by
      by_contra hb
      exact riemannZeta_ne_zero_of_one_le_re hz.le (he.trans (tsum_eq_zero_of_not_summable hb))
    have ht : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, g k) atTop (𝓝 (riemannZeta z)) := by
      rw [he]
      exact hg.hasSum.tendsto_sum_nat
    have hsum (n : ℕ) :
        (∑ k ∈ Finset.Ico 1 (n + 1), (k : ℂ) ^ (-z)) = ∑ k ∈ Finset.range n, g k := by
      rw [Finset.sum_Ico_eq_sum_range]
      simp [g, add_comm, Complex.cpow_neg, one_div]
    have hpow : Tendsto (fun n : ℕ => (n : ℂ) ^ (1 - z)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply (decay (z.re - 1) (sub_pos.mpr hz)).congr'
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
      simp only [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn',
        Complex.sub_re, Complex.one_re, neg_sub]
    have hshift : Tendsto (fun n : ℕ => n + 1) atTop atTop := by
      first | exact tendsto_add_atTop_nat 1 | exact tendsto_nat_add_atTop_atTop 1 | exact?
    apply tendsto_nhds_unique ((hf z (by linarith)).comp hshift)
    change Tendsto (fun n : ℕ => A (n + 1) z) atTop (𝓝 _)
    simp_rw [hA (Nat.succ_pos _), hsum]
    simpa only [Function.comp_def, add_zero] using
      (ht.const_mul (z - 1)).add (hpow.comp hshift)
  let d : ℝ := if 0 ≤ s.im then 1 else -1
  let U : Set ℂ := {z | 0 < z.re} ∩ {z | z.re - d * z.im < 1}
  let w : ℂ := ⟨2, 2 * d⟩
  have hopen : IsOpen U := by
    apply IsOpen.inter
    · exact isOpen_lt continuous_const Complex.continuous_re
    · apply isOpen_lt <;> fun_prop
  have hconv : Convex ℝ U := by
    apply Convex.inter
    · apply convex_halfSpace_gt (f := Complex.re)
      constructor <;> intros <;> simp
    · apply convex_halfSpace_lt (f := fun z : ℂ => z.re - d * z.im)
      constructor <;> intros <;> simp [mul_add, smul_eq_mul] <;> ring
  have hsU : s ∈ U := by
    refine ⟨hs, ?_⟩
    change s.re - d * s.im < 1
    dsimp [d]; split_ifs <;> linarith
  have hwU : w ∈ U := by
    change 0 < (2 : ℝ) ∧ 2 - d * (2 * d) < 1
    dsimp [d]; split_ifs <;> norm_num
  have hfa : AnalyticOnNhd ℂ f U :=
    (show DifferentiableOn ℂ f U from
      fun x hx => (hdf x hx.1).differentiableWithinAt).analyticOnNhd hopen
  have hza : AnalyticOnNhd ℂ (fun x : ℂ => (x - 1) * riemannZeta x) U := by
    apply DifferentiableOn.analyticOnNhd _ hopen
    intro x hx
    have hx₁ : x ≠ 1 := by
      rintro rfl
      simpa [U] using hx
    exact (((differentiableAt_id.sub_const (1 : ℂ)).mul
      (differentiableAt_riemannZeta hx₁))).differentiableWithinAt
  have hnear : f =ᶠ[𝓝 w] (fun x : ℂ => (x - 1) * riemannZeta x) := by
    have ho : IsOpen {x : ℂ | 1 < x.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [ho.mem_nhds (show w ∈ {x : ℂ | 1 < x.re} by norm_num [w])]
      with x hx using hagree x hx
  have heq := hfa.eqOn_of_preconnected_of_eventuallyEq hza hconv.isPreconnected hwU hnear
  have h := err hs hN
  rw [heq hsU, hA hN, dist_eq_norm] at h
  exact h
```

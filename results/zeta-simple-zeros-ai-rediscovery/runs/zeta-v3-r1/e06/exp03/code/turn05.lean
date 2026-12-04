import Mathlib

namespace Problem

open Complex Set

noncomputable section

def IsNontrivialZero (ρ : ℂ) : Prop := riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1

def zetaZeroOrder (ρ : ℂ) : ℕ := (analyticOrderAt riemannZeta ρ).toNat

def nontrivialZerosUpTo (T : ℝ) : Set ℂ := {ρ | IsNontrivialZero ρ ∧ 0 < ρ.im ∧ ρ.im ≤ T}

def zeroCount (T : ℝ) : ℕ := ∑ᶠ ρ ∈ nontrivialZerosUpTo T, zetaZeroOrder ρ

def simpleCriticalZeroCount (T : ℝ) : ℕ :=
  {ρ : ℂ | IsNontrivialZero ρ ∧ ρ.re = 1 / 2 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ analyticOrderAt riemannZeta ρ = 1}.ncard

def SimpleCriticalLowerDensityAtLeast (κ : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ T in Filter.atTop, (κ - ε) * (zeroCount T : ℝ) ≤ simpleCriticalZeroCount T

end


-- from e01/library/l00
theorem density_of_nonpos {κ : ℝ} (hκ : κ ≤ 0) : SimpleCriticalLowerDensityAtLeast κ := by
  intro ε hε
  apply Filter.Eventually.of_forall
  intro T
  have hmul : (κ - ε) * (zeroCount T : ℝ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hκ.trans hε.le)) (Nat.cast_nonneg _)
  exact hmul.trans (Nat.cast_nonneg _)

-- from e02/library/l00
theorem singleton_zero_of_reflection (Z : Multiset ℂ) (hone : Z.card = 1)
    (hreflect : ∀ ρ ∈ Z, 1 - (starRingEnd ℂ) ρ ∈ Z) :
    ∃ ρ : ℂ, Z = {ρ} ∧ ρ.re = 1 / 2 ∧ Z.count ρ = 1 := by
  classical
  obtain ⟨ρ, rfl⟩ : ∃ ρ : ℂ, Z = {ρ} := Multiset.card_eq_one.mp hone
  have hfix : 1 - (starRingEnd ℂ) ρ = ρ := by
    simpa using hreflect ρ (by simp)
  have hre := congrArg Complex.re hfix
  simp at hre
  exact ⟨ρ, rfl, by linarith, by simp⟩

-- from e02/library/l01
theorem certified_family_le_simpleCriticalZeroCount {T : ℝ} {k : ℕ}
    (hN : 0 < zeroCount T) (D : Fin k → Set ℂ) (Z : Fin k → Multiset ℂ)
    (hdisj : Pairwise fun i j => Disjoint (D i) (D j))
    (hone : ∀ i, (Z i).card = 1)
    (hreflect : ∀ i, ∀ ρ ∈ Z i, 1 - (starRingEnd ℂ) ρ ∈ Z i)
    (hlisted : ∀ i, ∀ ρ ∈ Z i, ρ ∈ D i ∧ ρ ∈ nontrivialZerosUpTo T ∧
      analyticOrderAt riemannZeta ρ = (Z i).count ρ) :
    k ≤ simpleCriticalZeroCount T := by
  classical
  let S : Set ℂ := {ρ : ℂ | IsNontrivialZero ρ ∧ ρ.re = 1 / 2 ∧
    0 < ρ.im ∧ ρ.im ≤ T ∧ analyticOrderAt riemannZeta ρ = 1}
  change k ≤ S.ncard
  rw [zeroCount, finsum_mem_def] at hN
  have hfin : (Function.support ((nontrivialZerosUpTo T).indicator zetaZeroOrder)).Finite := by
    by_contra hinf
    exact (ne_of_gt hN) (finsum_of_not_hasFiniteSupport hinf)
  have hS : S.Finite := hfin.subset (by
    rintro ρ ⟨hz, _, hpos, hle, hord⟩
    have hm : ρ ∈ nontrivialZerosUpTo T := ⟨hz, hpos, hle⟩
    change (nontrivialZerosUpTo T).indicator zetaZeroOrder ρ ≠ 0
    rw [Set.indicator_of_mem hm]
    simp [zetaZeroOrder, hord])
  have hw (i : Fin k) : ∃ ρ ∈ D i, ρ ∈ S := by
    obtain ⟨ρ, heq⟩ := Multiset.card_eq_one.mp (hone i)
    have hm : ρ ∈ Z i := by simp [heq]
    have hfix : 1 - (starRingEnd ℂ) ρ = ρ := by
      simpa [heq] using hreflect i ρ hm
    have hre := congrArg Complex.re hfix
    simp at hre
    obtain ⟨hd, hz, hord⟩ := hlisted i ρ hm
    exact ⟨ρ, hd, hz.1, by linarith, hz.2.1, hz.2.2, by simpa [heq] using hord⟩
  choose x hxD hxS using hw
  have hinj : Function.Injective x := by
    intro i j heq
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) (hxD i) (heq.symm ▸ hxD j)
  calc
    k = (Set.range x).ncard := by
      simpa using (Set.ncard_range_of_injective hinj).symm
    _ ≤ S.ncard := Set.ncard_le_ncard (by rintro _ ⟨i, rfl⟩; exact hxS i) hS

-- from e04/library/l00
theorem answer (κ : ℝ) (hκ : κ = 0) : SimpleCriticalLowerDensityAtLeast κ :=
  density_of_nonpos (le_of_eq hκ)

open Complex Set Filter Topology MeasureTheory

theorem slab_dist_le {u : ℝ} {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hu : |ρ.im - u| ≤ 1) : dist ρ (2 + (u : ℂ) * I) ≤ 5 / 2 := by
  obtain ⟨_, hβ, hβ'⟩ := hz
  obtain ⟨hl, hr⟩ := abs_le.mp hu
  rw [dist_eq_norm]
  have hs := Complex.sq_norm (ρ - (2 + (u : ℂ) * I))
  simp [Complex.normSq_apply, pow_two] at hs
  nlinarith [mul_nonneg (show 0 ≤ ρ.re by linarith) (show 0 ≤ 4 - ρ.re by linarith),
    mul_nonneg (show 0 ≤ 1 + (ρ.im - u) by linarith) (show 0 ≤ 1 - (ρ.im - u) by linarith)]

theorem slab_disk_avoids_pole {u : ℝ} (hu : 4 ≤ u) :
    (1 : ℂ) ∉ Metric.closedBall (2 + (u : ℂ) * I) 3 := by
  intro h
  change dist (1 : ℂ) (2 + (u : ℂ) * I) ≤ 3 at h
  rw [dist_eq_norm] at h
  have hi := Complex.abs_im_le_norm (1 - (2 + (u : ℂ) * I))
  simp at hi
  linarith [le_abs_self u]

theorem slab_telescope :
    HasSum (fun n : ℕ => 1 / ((n : ℝ) + 2) - 1 / ((n : ℝ) + 3)) (1 / 2 : ℝ) := by
  have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have H := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    convert H using 1 <;> ext n <;> simp <;> ring_nf
  have heq (k : ℕ) : ∑ i ∈ Finset.range k, (1 / ((i : ℝ) + 2) - 1 / ((i : ℝ) + 3)) =
      1 / 2 - 1 / ((k : ℝ) + 2) := by
    simpa [Nat.cast_add, add_assoc, show (1 : ℝ) + 2 = 3 by norm_num] using
      Finset.sum_range_sub' (fun n : ℕ => 1 / ((n : ℝ) + 2)) k
  rw [hasSum_iff_tendsto_nat_of_nonneg (by
    intro i
    apply sub_nonneg.mpr
    apply one_div_le_one_div_of_le <;> linarith [Nat.cast_nonneg (α := ℝ) i])]
  simpa only [heq, sub_zero] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub hlim

theorem slab_center_term (u : ℝ) (n : ℕ) :
    ‖1 / ((n : ℂ) + 1) ^ (2 + (u : ℂ) * I)‖ = 1 / ((n : ℝ) + 1)^2 := by
  have hcast : (((n : ℝ) + 1 : ℝ) : ℂ) = (n : ℂ) + 1 := by simp
  rw [norm_div, norm_one, ← hcast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
  norm_num

theorem slab_center_near_one (u : ℝ) : ‖riemannZeta (2 + (u : ℂ) * I) - 1‖ ≤ 3 / 4 := by
  let p := fun n : ℕ => 1 / ((n : ℂ) + 1) ^ (2 + (u : ℂ) * I)
  have hmaj (n : ℕ) : ‖p (n + 2)‖ ≤ 1 / ((n : ℝ) + 2) - 1 / ((n : ℝ) + 3) := by
    rw [show ‖p (n + 2)‖ = _ from slab_center_term u (n + 2)]
    push_cast
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    field_simp
    nlinarith [sq_nonneg (n : ℝ)]
  have ht : Summable (fun n : ℕ => ‖p (n + 2)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hmaj slab_telescope.summable
  have hall : Summable p := (summable_nat_add_iff 2).mp ht.of_norm
  have htail : ‖∑' n : ℕ, p (n + 2)‖ ≤ 1 / 2 :=
    (norm_tsum_le_tsum_norm ht).trans ((ht.tsum_le_tsum hmaj slab_telescope.summable).trans_eq slab_telescope.tsum_eq)
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num : 1 < (2 + (u : ℂ) * I).re)]
  change ‖(∑' n, p n) - 1‖ ≤ 3 / 4
  have h0 : p 0 = 1 := by simp [p]
  have h1 : ‖p 1‖ = 1 / 4 := by
    convert slab_center_term u 1 using 1 <;> norm_num
  have hshift := ((summable_nat_add_iff 1).mpr hall).tsum_eq_zero_add
  rw [hall.tsum_eq_zero_add, hshift, h0, add_sub_cancel_left]
  calc
    _ ≤ ‖p 1‖ + ‖∑' n : ℕ, p (n + 2)‖ := norm_add_le _ _
    _ ≤ 3 / 4 := by linarith

theorem slab_center_lower (u : ℝ) : 1 / 4 ≤ ‖riemannZeta (2 + (u : ℂ) * I)‖ := by
  have H := norm_sub_norm_le (1 : ℂ) (riemannZeta (2 + (u : ℂ) * I))
  rw [norm_one, norm_sub_rev] at H
  linarith [slab_center_near_one u]

theorem slab_center_ne_zero (u : ℝ) : riemannZeta (2 + (u : ℂ) * I) ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) (slab_center_lower u))

theorem slab_analytic_zeta {c : ℂ} (h : (1 : ℂ) ∉ Metric.closedBall c 3) :
    AnalyticOnNhd ℂ riemannZeta (Metric.closedBall c 3) := by
  have hd : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) := by
    intro z hz
    exact (differentiableAt_riemannZeta hz).differentiableWithinAt
  apply (hd.analyticOnNhd isClosed_singleton.isOpen_compl).mono
  intro z hz
  change z ≠ 1
  rintro rfl
  exact h hz

theorem slab_divisor_order {K : Set ℂ} {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f K)
    {z : ℂ} (hz : z ∈ K) :
    MeromorphicOn.divisor f K z = ((analyticOrderAt f z).toNat : ℤ) := by
  rw [MeromorphicOn.divisor_apply hf.meromorphicOn hz, (hf z hz).meromorphicOrderAt_eq]
  generalize analyticOrderAt f z = m
  cases m using WithTop.recTopCoe <;> rfl

theorem slab_log_weight {z c : ℂ} {r : ℝ} (hz : z ≠ c) (hd : dist z c ≤ r) (hr : 0 < r) :
    Real.log (3 / r) ≤ Real.log (3 * ‖c - z‖⁻¹) := by
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hz.symm)
  rw [dist_comm, dist_eq_norm] at hd
  rw [← div_eq_mul_inv]
  exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by norm_num) hp hd)

theorem slab_jensen_finset {c : ℂ} {f : ℂ → ℂ} (s : Finset ℂ)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall c 3)) (hc : f c ≠ 0)
    (hs : ∀ z ∈ s, z ≠ c ∧ dist z c ≤ 5 / 2) :
    (∑ z ∈ s, ((analyticOrderAt f z).toNat : ℝ)) * Real.log (6 / 5) ≤
      Real.circleAverage (fun z => Real.log ‖f z‖) c 3 - Real.log ‖f c‖ := by
  classical
  let K := Metric.closedBall c (3 : ℝ)
  let d := MeromorphicOn.divisor f K
  let g := fun z : ℂ => (d z : ℝ) * Real.log (3 * ‖c - z‖⁻¹)
  have hsub : Function.support (d : ℂ → ℤ) ⊆ K := d.supportWithinDomain
  have hfin : (Function.support (d : ℂ → ℤ)).Finite := d.finiteSupport (isCompact_closedBall c 3)
  have horder {z : ℂ} (hz : z ∈ K) : d z = ((analyticOrderAt f z).toNat : ℤ) :=
    slab_divisor_order hf hz
  have hg (z : ℂ) : 0 ≤ g z := by
    by_cases hd : d z = 0
    · simp [g, hd]
    by_cases he : z = c
    · simp [g, he]
    have hz : z ∈ K := hsub hd
    have hlog := slab_log_weight he (show dist z c ≤ 3 from hz) (by norm_num)
    have hl : 0 ≤ Real.log (3 * ‖c - z‖⁻¹) := by simpa using hlog
    have hpos : 0 ≤ d z := by rw [horder hz]; positivity
    have hpos' : (0 : ℝ) ≤ (d z : ℝ) := by exact_mod_cast hpos
    exact mul_nonneg hpos' hl
  let F := s ∪ hfin.toFinset
  have hsup : Function.support g ⊆ (↑F : Set ℂ) := by
    intro z hz
    have h : d z ≠ 0 := fun he => hz (by simp [g, he])
    exact Finset.mem_union.mpr (.inr (hfin.mem_toFinset.mpr h))
  have hrad : |(3 : ℝ)| = 3 := by norm_num
  have hf' : AnalyticOnNhd ℂ f (Metric.closedBall c |(3 : ℝ)|) := by rwa [hrad]
  have hj : Real.circleAverage (fun z => Real.log ‖f z‖) c 3 =
      (∑ᶠ z, g z) + Real.log ‖f c‖ := by
    have H := hf'.circleAverage_log_norm (R := 3) hc
    rw [hrad] at H
    exact H
  rw [hj, add_sub_cancel_right, finsum_eq_sum_of_support_subset g hsup, Finset.sum_mul]
  calc
    _ ≤ ∑ z ∈ s, g z := by
      apply Finset.sum_le_sum
      intro z hz
      obtain ⟨hne, hdist⟩ := hs z hz
      have hK : z ∈ K := show dist z c ≤ 3 by linarith
      have hl := slab_log_weight hne hdist (by norm_num)
      rw [show (3 : ℝ) / (5 / 2) = 6 / 5 by norm_num] at hl
      dsimp only [g]
      rw [horder hK, Int.cast_natCast]
      exact mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)
    _ ≤ ∑ z ∈ F, g z :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun z _ _ => hg z)

theorem slab_circle_upper {f : ℂ → ℂ} {c : ℂ} {M : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall c 3))
    (hM : 1 ≤ M) (hbound : ∀ z ∈ Metric.sphere c 3, ‖f z‖ ≤ M) :
    Real.circleAverage (fun z => Real.log ‖f z‖) c 3 ≤ Real.log M := by
  have hm : MeromorphicOn f (Metric.sphere c 3) :=
    fun z hz => hf.meromorphicOn z (Metric.sphere_subset_closedBall hz)
  have hint : CircleIntegrable (fun z => Real.log ‖f z‖) c 3 :=
    MeromorphicOn.circleIntegrable_log_norm_of_nonneg hm (by norm_num)
  apply Real.circleAverage_mono_on_of_le_circle hint
  intro z hz
  have hz' : z ∈ Metric.sphere c 3 := by simpa using hz
  by_cases he : f z = 0
  · simpa [he] using Real.log_nonneg hM
  exact Real.log_le_log (norm_pos_iff.mpr he) (hbound z hz')

theorem slab_count_rep {u : ℝ} (hu : 4 ≤ u) :
    ∃ s : Finset ℂ, (∀ z ∈ s, z ≠ 2 + (u : ℂ) * I ∧ dist z (2 + (u : ℂ) * I) ≤ 5 / 2) ∧
      (∑ᶠ z ∈ {z : ℂ | IsNontrivialZero z ∧ |z.im - u| ≤ 1}, zetaZeroOrder z) =
        ∑ z ∈ s, zetaZeroOrder z := by
  classical
  let c : ℂ := 2 + (u : ℂ) * I
  let S := {z : ℂ | IsNontrivialZero z ∧ |z.im - u| ≤ 1}
  let K := Metric.closedBall c (3 : ℝ)
  let d := MeromorphicOn.divisor riemannZeta K
  let v := S.indicator zetaZeroOrder
  have ha : AnalyticOnNhd ℂ riemannZeta K := slab_analytic_zeta (slab_disk_avoids_pole hu)
  have hdist {z : ℂ} (hz : z ∈ S) : dist z c ≤ 5 / 2 := slab_dist_le hz.1 hz.2
  have hK {z : ℂ} (hz : z ∈ S) : z ∈ K := show dist z c ≤ 3 by linarith [hdist hz]
  have hmem {z : ℂ} (hz : z ∈ Function.support v) : z ∈ S := by
    by_contra hn
    exact hz (by simp [v, hn])
  have hfin : (Function.support v).Finite := (d.finiteSupport (isCompact_closedBall c 3)).subset (by
    intro z hz
    have hs := hmem hz
    have hv : zetaZeroOrder z ≠ 0 := by
      simpa only [v, Set.indicator_of_mem hs] using (show v z ≠ 0 from hz)
    change d z ≠ 0
    rw [show d z = (zetaZeroOrder z : ℤ) from slab_divisor_order ha (hK hs)]
    exact_mod_cast hv)
  let s := hfin.toFinset
  have hs {z : ℂ} (hz : z ∈ s) : z ∈ S := hmem (hfin.mem_toFinset.mp hz)
  refine ⟨s, ?_, ?_⟩
  · intro z hz
    have hzs := hs hz
    refine ⟨?_, hdist hzs⟩
    rintro rfl
    exact slab_center_ne_zero u hzs.1.1
  · change (∑ᶠ z ∈ S, zetaZeroOrder z) = _
    rw [finsum_mem_def]
    change (∑ᶠ z, v z) = _
    rw [finsum_eq_sum_of_support_subset v (s := s) (by intro z hz; exact hfin.mem_toFinset.mpr hz)]
    exact Finset.sum_congr rfl (fun z hz => Set.indicator_of_mem (hs hz) _)

theorem slab_count_jensen {u : ℝ} (hu : 4 ≤ u) :
    (((∑ᶠ z ∈ {z : ℂ | IsNontrivialZero z ∧ |z.im - u| ≤ 1}, zetaZeroOrder z) : ℕ) : ℝ) *
      Real.log (6 / 5) ≤ Real.circleAverage (fun z => Real.log ‖riemannZeta z‖)
        (2 + (u : ℂ) * I) 3 - Real.log ‖riemannZeta (2 + (u : ℂ) * I)‖ := by
  obtain ⟨s, hs, heq⟩ := slab_count_rep hu
  rw [heq, Nat.cast_sum]
  exact slab_jensen_finset s (slab_analytic_zeta (slab_disk_avoids_pole hu)) (slab_center_ne_zero u) hs

theorem slab_scaled_finset {f : ℂ → ℂ} {c : ℂ} {M : ℝ} (s : Finset ℂ)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall c 3)) (hc : f c ≠ 0)
    (hs : ∀ z ∈ s, z ≠ c ∧ dist z c ≤ 5 / 2) (hM : 0 < M)
    (hbound : ∀ z ∈ Metric.sphere c 3, ‖f z‖ ≤ M) :
    (∑ z ∈ s, ((analyticOrderAt f z).toNat : ℝ)) * Real.log (6 / 5) ≤
      Real.log M - Real.log ‖f c‖ := by
  classical
  let a : ℂ := (M : ℂ)⁻¹
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have ha : a ≠ 0 := inv_ne_zero hM0
  have hn : ‖a‖ = M⁻¹ := by simp [a, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM]
  let F : ℂ → ℂ := fun z => a * f z
  have hF : AnalyticOnNhd ℂ F (Metric.closedBall c 3) :=
    fun z hz => analyticAt_const.mul (hf z hz)
  have hbound' (z : ℂ) (hz : z ∈ Metric.sphere c 3) : ‖F z‖ ≤ 1 := by
    calc
      ‖F z‖ = M⁻¹ * ‖f z‖ := by rw [show F z = a * f z from rfl, norm_mul, hn]
      _ ≤ M⁻¹ * M := mul_le_mul_of_nonneg_left (hbound z hz) (inv_nonneg.mpr hM.le)
      _ = 1 := by field_simp
  have hj := slab_jensen_finset s hF (show F c ≠ 0 from mul_ne_zero ha hc) hs
  have hu := slab_circle_upper hF (M := 1) le_rfl hbound'
  have hord (z : ℂ) (hz : z ∈ s) : analyticOrderAt F z = analyticOrderAt f z := by
    have hz' : z ∈ Metric.closedBall c 3 := show dist z c ≤ 3 by linarith [(hs z hz).2]
    change analyticOrderAt ((fun _ : ℂ => a) * f) z = _
    rw [analyticOrderAt_mul analyticAt_const (hf z hz'), analyticOrderAt_const, if_neg ha, zero_add]
  have hsum : (∑ z ∈ s, ((analyticOrderAt F z).toNat : ℝ)) =
      ∑ z ∈ s, ((analyticOrderAt f z).toNat : ℝ) :=
    Finset.sum_congr rfl (fun z hz => by rw [hord z hz])
  have hlog : Real.log ‖F c‖ = -Real.log M + Real.log ‖f c‖ := by
    change Real.log ‖a * f c‖ = _
    rw [norm_mul, hn, Real.log_mul (inv_ne_zero hM.ne') (norm_pos_iff.mpr hc).ne', Real.log_inv]
  rw [hsum, hlog] at hj
  rw [Real.log_one] at hu
  linarith

theorem slab_count_bound {u M : ℝ} (hu : 4 ≤ u) (hM : 0 < M)
    (hbound : ∀ z ∈ Metric.sphere (2 + (u : ℂ) * I) 3, ‖riemannZeta z‖ ≤ M) :
    (((∑ᶠ z ∈ {z : ℂ | IsNontrivialZero z ∧ |z.im - u| ≤ 1}, zetaZeroOrder z) : ℕ) : ℝ) *
      Real.log (6 / 5) ≤ Real.log (4 * M) := by
  obtain ⟨s, hs, heq⟩ := slab_count_rep hu
  have hj := slab_scaled_finset s (slab_analytic_zeta (slab_disk_avoids_pole hu))
    (slab_center_ne_zero u) hs hM hbound
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 4) (slab_center_lower u)
  rw [show Real.log (1 / 4 : ℝ) = -Real.log 4 by rw [one_div, Real.log_inv]] at hl
  rw [heq, Nat.cast_sum, Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hM.ne']
  change (∑ z ∈ s, ((analyticOrderAt riemannZeta z).toNat : ℝ)) * Real.log (6 / 5) ≤ _
  linarith

example (κ : ℝ) (hκ : κ = 0) : SimpleCriticalLowerDensityAtLeast κ :=
  density_of_nonpos (le_of_eq hκ)



end Problem

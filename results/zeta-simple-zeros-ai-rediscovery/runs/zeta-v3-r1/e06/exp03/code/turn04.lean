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

open Complex Set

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
  rw [MeromorphicOn.divisor_apply hf.meromorphicOn hz]
  have ha := hf z hz
  have h : meromorphicOrderAt f z = ENat.map (Nat.cast : ℕ → ℤ) (analyticOrderAt f z) := by
    exact?
  rw [h]
  generalize analyticOrderAt f z = m
  cases m using WithTop.recTopCoe <;> rfl

theorem slab_log_weight {z c : ℂ} {r : ℝ} (hz : z ≠ c) (hd : dist z c ≤ r) (hr : 0 < r) :
    Real.log (3 / r) ≤ Real.log (3 * ‖c - z‖⁻¹) := by
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hz.symm)
  rw [dist_comm, dist_eq_norm] at hd
  rw [← div_eq_mul_inv]
  exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by norm_num) hp hd)

set_option maxHeartbeats 1000000 in
theorem slab_jensen_finset {c : ℂ} {f : ℂ → ℂ} (s : Finset ℂ)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall c 3)) (hc : f c ≠ 0)
    (hs : ∀ z ∈ s, z ≠ c ∧ dist z c ≤ 5 / 2) :
    (∑ z ∈ s, ((analyticOrderAt f z).toNat : ℝ)) * Real.log (6 / 5) ≤
      Real.circleAverage (fun z => Real.log ‖f z‖) c 3 - Real.log ‖f c‖ := by
  classical
  let K := Metric.closedBall c (3 : ℝ)
  let d := MeromorphicOn.divisor f K
  let g := fun z : ℂ => (d z : ℝ) * Real.log (3 * ‖c - z‖⁻¹)
  have hcompact : IsCompact K := isCompact_closedBall c 3
  have hsub : Function.support (d : ℂ → ℤ) ⊆ K := by exact?
  have hfin : (Function.support (d : ℂ → ℤ)).Finite := by exact?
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
    exact mul_nonneg (Int.cast_nonneg.mpr hpos) hl
  let F := s ∪ hfin.toFinset
  have hsup : Function.support g ⊆ (↑F : Set ℂ) := by
    intro z hz
    have h : d z ≠ 0 := fun he => hz (by simp [g, he])
    exact Finset.mem_union.mpr (.inr (hfin.mem_toFinset.mpr h))
  have hf' : AnalyticOnNhd ℂ f (Metric.closedBall c |(3 : ℝ)|) := by simpa using hf
  have hj : Real.circleAverage (fun z => Real.log ‖f z‖) c 3 =
      (∑ᶠ z, g z) + Real.log ‖f c‖ := by
    simpa [g, d, K] using hf'.circleAverage_log_norm (R := 3) hc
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
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left) (fun z _ _ => hg z)

theorem slab_circle_upper {f : ℂ → ℂ} {c : ℂ} {M : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall c 3))
    (hM : 1 ≤ M) (hbound : ∀ z ∈ Metric.sphere c 3, ‖f z‖ ≤ M) :
    Real.circleAverage (fun z => Real.log ‖f z‖) c 3 ≤ Real.log M := by
  have hint : CircleIntegrable (fun z => Real.log ‖f z‖) c 3 :=
    MeromorphicOn.circleIntegrable_log_norm_of_nonneg
      (hf.meromorphicOn.mono Metric.sphere_subset_closedBall) (by norm_num)
  apply Real.circleAverage_mono_on_of_le_circle hint
  intro z hz
  have hz' : z ∈ Metric.sphere c 3 := by simpa using hz
  by_cases he : f z = 0
  · simpa [he] using Real.log_nonneg hM
  exact Real.log_le_log (norm_pos_iff.mpr he) (hbound z hz')

#find IsCompact _ → Function.HasFiniteSupport (⇑(_ : Function.locallyFinsuppWithin (_ : Set ℂ) ℤ))
#find Function.support (⇑(_ : Function.locallyFinsuppWithin (_ : Set ℂ) ℤ)) ⊆ _
#find AnalyticAt ℂ _ _ → meromorphicOrderAt _ _ = ENat.map _ _
#check analyticOrderAt_mul
#check analyticOrderAt_const
#check analyticOrderAt_eq_zero
#check ENat.recTopCoe
#check Function.locallyFinsuppWithin.finiteSupport
#check Function.locallyFinsuppWithin.supportWithinDomain



end Problem

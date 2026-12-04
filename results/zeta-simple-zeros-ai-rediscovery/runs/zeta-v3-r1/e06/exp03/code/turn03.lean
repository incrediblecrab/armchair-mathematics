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

#find DifferentiableAt ℂ riemannZeta _
#check DifferentiableOn.analyticOnNhd
#find meromorphicOrderAt _ _ = _
#find (Function.support (⇑(_ : Function.locallyFinsuppWithin (_ : Set ℂ) ℤ))).Finite
#find Real.circleAverage _ _ _ ≤ Real.circleAverage _ _ _
#find Real.circleAverage _ _ _ ≤ _
#find CircleIntegrable (fun z : ℂ => Real.log ‖_‖) _ _
#find _ ∉ _ → MeromorphicOn.divisor _ _ _ = 0
#check finsum_eq_sum_of_support_subset
#check Finset.sum_le_sum_of_subset_of_nonneg



end Problem

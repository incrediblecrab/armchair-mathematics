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

-- library carried over from zeta-v3-r1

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

open Complex Set Filter
open scoped Topology Filter

theorem nontrivialZerosUpTo_finite (T : ℝ) : (nontrivialZerosUpTo T).Finite := by
  classical
  by_contra hn
  have hi : (nontrivialZerosUpTo T).Infinite := hn
  have hsub : nontrivialZerosUpTo T ⊆ Metric.closedBall (0 : ℂ) (1 + |T|) := by
    rintro z ⟨⟨_, hr, hr'⟩, hj, hj'⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    calc
      ‖z‖ ≤ |z.re| + |z.im| := by
        first
        | exact Complex.norm_le_abs_re_add_abs_im z
        | calc
            ‖z‖ = ‖(z.re : ℂ) + (z.im : ℂ) * I‖ := by rw [Complex.re_add_im]
            _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * I‖ := norm_add_le _ _
            _ = _ := by simp [norm_mul, Real.norm_eq_abs]
      _ ≤ 1 + |T| := by
        rw [abs_of_pos hr, abs_of_pos hj]
        linarith [le_abs_self T]
  have hK := isCompact_closedBall (0 : ℂ) (1 + |T|)
  obtain ⟨a, _, ha⟩ :
      ∃ a ∈ Metric.closedBall (0 : ℂ) (1 + |T|),
        AccPt a (𝓟 (nontrivialZerosUpTo T)) := by
    first
    | exact hK.exists_accPt_of_infinite hi hsub
    | exact hK.exists_accPt_of_infinite hsub hi
    | exact?
  have hf : ∃ᶠ z in 𝓝[≠] a, z ∈ nontrivialZerosUpTo T := by
    first
    | exact accPt_principal_iff.mp ha
    | exact frequently_iff_neBot.mpr ha
    | simpa [AccPt, frequently_iff_neBot, inf_comm] using ha
    | exact?
  have hz : ∃ᶠ z in 𝓝[≠] a, riemannZeta z = 0 := by
    apply hf.mono
    intro z h
    exact h.1.1
  by_cases ha1 : a = 1
  · subst a
    have hlim : Tendsto (fun z : ℂ => (z - 1) * riemannZeta z)
        (𝓝[≠] 1) (𝓝 1) := by
      first
      | exact riemannZeta_residue_one
      | simpa only [mul_comm] using riemannZeta_residue_one
      | exact?
    have hne : ∀ᶠ z in 𝓝[≠] (1 : ℂ), (z - 1) * riemannZeta z ≠ 0 :=
      hlim.eventually (isOpen_compl_singleton.mem_nhds
        (by simp : (1 : ℂ) ∈ ({0} : Set ℂ)ᶜ))
    apply hz
    filter_upwards [hne] with z h e
    exact h (by simp [e])
  · have hd : DifferentiableOn ℂ riemannZeta (({1} : Set ℂ)ᶜ) := by
      intro z h
      exact (differentiableAt_riemannZeta (by simpa using h)).differentiableWithinAt
    have hA := hd.analyticOnNhd isOpen_compl_singleton
    have haa : AnalyticAt ℂ riemannZeta a := hA a (by simpa using ha1)
    have hv : riemannZeta =ᶠ[𝓝 a] (fun _ => 0) := by
      first
      | exact haa.eventually_eq_zero_or_eventually_ne_zero.resolve_right hz
      | exact haa.frequently_zero_iff_eventually_zero.mp hz
      | exact?
    have hv' : ∀ᶠ b in 𝓝 a, riemannZeta =ᶠ[𝓝 b] (fun _ => 0) :=
      eventually_eventually_nhds.mpr hv
    obtain ⟨b, hb, hbv⟩ := (hf.and_eventually (hv'.filter_mono nhdsWithin_le_nhds)).exists
    let U : Set ℂ := {z | z.re < 1}
    have hU : Convex ℝ U := by
      change Convex ℝ (Complex.reCLM.toLinearMap ⁻¹' Set.Iio (1 : ℝ))
      first
      | exact (convex_Iio _ _).linear_preimage _
      | exact (convex_Iio _).linear_preimage _
      | exact convex_halfSpace_lt _ _
    have hAU : AnalyticOnNhd ℂ riemannZeta U := by
      intro z hzU
      apply hA
      change z ≠ 1
      rintro rfl
      norm_num [U] at hzU
    have h0U : AnalyticOnNhd ℂ (fun _ : ℂ => (0 : ℂ)) U := analyticOnNhd_const
    have hbU : b ∈ U := hb.1.2.2
    have heq : Set.EqOn riemannZeta (fun _ => (0 : ℂ)) U :=
      hAU.eqOn_of_preconnected_of_eventuallyEq h0U hU.isPreconnected hbU hbv
    have hbad : riemannZeta 0 = 0 := heq (by norm_num [U] : (0 : ℂ) ∈ U)
    norm_num [riemannZeta_zero] at hbad



end Problem

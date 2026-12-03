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

local notation "σ" => (starRingEnd ℂ)

theorem nontrivialZerosUpTo_reflection {T : ℝ} {ρ : ℂ}
    (hρ : ρ ∈ nontrivialZerosUpTo T) :
    1 - σ ρ ∈ nontrivialZerosUpTo T := by
  obtain ⟨⟨hzρ, hr, hr'⟩, hi, hi'⟩ := hρ
  let U : Set ℂ := {z | 0 < z.im}
  let G : ℂ → ℂ := fun z => σ (riemannZeta (σ z))
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hconv : Convex ℝ U := by
    change Convex ℝ (Complex.imCLM.toLinearMap ⁻¹' Set.Ioi (0 : ℝ))
    exact (convex_Ioi _).linear_preimage _
  have hne (z : ℂ) (hz : z ∈ U) : z ≠ 1 := by
    rintro rfl
    norm_num [U] at hz
  have hA : AnalyticOnNhd ℂ riemannZeta U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    exact (differentiableAt_riemannZeta (hne z hz)).differentiableWithinAt
  have hB : AnalyticOnNhd ℂ G U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    have hc : σ z ≠ 1 := by
      intro e
      exact hne z hz (by simpa using congrArg σ e)
    have hd := differentiableAt_riemannZeta hc
    apply DifferentiableAt.differentiableWithinAt
    change DifferentiableAt ℂ (fun v : ℂ => σ (riemannZeta (σ v))) z
    first
    | exact hd.conj_conj
    | exact differentiableAt_conj_conj.mpr hd
    | suffices H : HasDerivAt (fun v : ℂ => σ (riemannZeta (σ v)))
          (σ (deriv riemannZeta (σ z))) z from H.differentiableAt
      have H := hd.hasDerivAt
      first
      | exact H.conj_conj
      | exact hasDerivAt_conj_conj H
      | exact hasDerivAt_conj_conj_iff.mpr H
      | apply hasDerivAt_iff_tendsto_slope.mpr
        have hh : Tendsto σ (𝓝[≠] z) (𝓝[≠] (σ z)) := by
          apply tendsto_nhdsWithin_iff.mpr
          refine ⟨Complex.continuous_conj.continuousAt.continuousWithinAt, ?_⟩
          filter_upwards [self_mem_nhdsWithin] with v hv
          change σ v ≠ σ z
          exact fun e => hv (by simpa using congrArg σ e)
        have L := (Complex.continuous_conj.tendsto (deriv riemannZeta (σ z))).comp
          ((hasDerivAt_iff_tendsto_slope.mp H).comp hh)
        simpa [Function.comp_def, slope_def_field] using L
  have hpow (n : ℕ) (w : ℂ) : σ ((n : ℂ) ^ w) = (n : ℂ) ^ (σ w) := by
    by_cases hn : n = 0
    · subst n
      by_cases hw : w = 0
      · simp [hw]
      · have hw' : σ w ≠ 0 := by simpa using hw
        simp [Complex.zero_cpow hw, Complex.zero_cpow hw']
    · have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      have hl : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) :=
        (Complex.ofReal_log (Nat.cast_nonneg n)).symm
      simp only [Complex.cpow_def_of_ne_zero hn', ← Complex.exp_conj, map_mul, hl,
        Complex.conj_ofReal]
  have hsum (f : ℕ → ℂ) : σ (∑' n, f n) = ∑' n, σ (f n) := by
    first
    | exact Complex.conjCLE.map_tsum f
    | exact Complex.conj_tsum f
    | exact?
  have hright (z : ℂ) (hz : 1 < z.re) : riemannZeta z = G z := by
    change riemannZeta z = σ (riemannZeta (σ z))
    have hc : 1 < (σ z).re := by simpa using hz
    first
    | rw [riemannZeta_def_of_one_lt_re hz, riemannZeta_def_of_one_lt_re hc]
    | have H {w : ℂ} (hw : 1 < w.re) :
          riemannZeta w = ∑' n : ℕ, 1 / (n : ℂ) ^ w := by exact?
      rw [H hz, H hc]
    rw [hsum]
    apply tsum_congr
    intro n
    have hpow' (w : ℂ) : σ (((n : ℂ) + 1) ^ w) = ((n : ℂ) + 1) ^ (σ w) := by
      simpa only [Nat.cast_add_one] using hpow (n + 1) w
    simp [hpow, hpow']
  let b : ℂ := 2 + I
  have hb : b ∈ U := by norm_num [U, b]
  have hev : ∀ᶠ z in 𝓝 b, 1 < z.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num [b])
  have heq : Set.EqOn riemannZeta G U :=
    hA.eqOn_of_preconnected_of_eventuallyEq hB hconv.isPreconnected hb
      (hev.mono fun z hz => hright z hz)
  have e : riemannZeta ρ = σ (riemannZeta (σ ρ)) := heq (show ρ ∈ U from hi)
  have hcρ : riemannZeta (σ ρ) = 0 := by
    simpa [hzρ] using (congrArg σ e).symm
  have hn : ∀ n : ℕ, σ ρ ≠ -(n : ℂ) := by
    intro n en
    have er := congrArg Complex.re en
    simp at er
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h1 : σ ρ ≠ 1 := by
    intro en
    have er := congrArg Complex.re en
    simp at er
    linarith
  have hz : riemannZeta (1 - σ ρ) = 0 := by
    rw [riemannZeta_one_sub]
    · simp [hcρ]
    all_goals first | exact hn | exact h1
  refine ⟨⟨hz, ?_, ?_⟩, ?_, ?_⟩
  · simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]
    linarith
  · simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]
    linarith
  · simpa using hi
  · simpa using hi'



end Problem

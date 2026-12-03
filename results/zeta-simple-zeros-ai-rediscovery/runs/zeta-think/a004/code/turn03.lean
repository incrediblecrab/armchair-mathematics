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

-- from e04/library/l00
theorem answer (κ : ℝ) (hκ : κ = 0) : SimpleCriticalLowerDensityAtLeast κ :=
  density_of_nonpos (le_of_eq hκ)

open Filter Complex Set
open scoped Topology

theorem logDeriv_principal_part_of_analyticOrderAt
    {f : ℂ → ℂ} {p : ℂ} {m : ℕ}
    (hf : AnalyticAt ℂ f p) (hm : analyticOrderAt f p = m) :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R p ∧
      (fun z => deriv f z / f z) =ᶠ[𝓝[≠] p]
        (fun z => (m : ℂ) / (z - p) + R z) := by
  obtain ⟨g, hg, hg₀, hfg⟩ : ∃ g : ℂ → ℂ,
      AnalyticAt ℂ g p ∧ g p ≠ 0 ∧
        f =ᶠ[𝓝 p] (fun z => (z - p) ^ m * g z) := by
    first
    | exact hf.analyticOrderAt_eq_natCast.mp hm
    | exact (hf.analyticOrderAt_eq_natCast _).mp hm
    | exact (analyticOrderAt_eq_natCast hf).mp hm
    | exact (analyticOrderAt_eq_natCast _ _).mp hm
    | exact analyticOrderAt_eq_natCast.mp hm
    | exact?
  refine ⟨fun z => deriv g z / g z, hg.deriv.div hg hg₀, ?_⟩
  have hloc : ∀ᶠ z in 𝓝 p, f =ᶠ[𝓝 z] (fun w => (w - p) ^ m * g w) := by
    first | exact hfg.eventually_nhds | exact eventually_eventually_nhds.mpr hfg
  have hag : ∀ᶠ z in 𝓝 p, AnalyticAt ℂ g z := by
    first | exact hg.eventually_analyticAt | exact isOpen_setOf_analyticAt.mem_nhds hg | exact?
  have hng : ∀ᶠ z in 𝓝 p, g z ≠ 0 := hg.continuousAt.eventually_ne hg₀
  filter_upwards [self_mem_nhdsWithin, hloc.filter_mono nhdsWithin_le_nhds,
    hag.filter_mono nhdsWithin_le_nhds, hng.filter_mono nhdsWithin_le_nhds]
    with z hzp heq hzAnalytic hzNonzero
  have hz : z - p ≠ 0 := sub_ne_zero.mpr (show z ≠ p from hzp)
  have hid : HasDerivAt (fun w : ℂ => w - p) 1 z := by
    simpa using (hasDerivAt_id z).sub_const p
  have hd : deriv (fun w => (w - p) ^ m * g w) z =
      (m : ℂ) * (z - p) ^ (m - 1) * g z + (z - p) ^ m * deriv g z := by
    have e : ((fun w : ℂ => w - p) ^ m) * g = (fun w => (w - p) ^ m * g w) := by
      funext w
      simp only [Pi.mul_apply, Pi.pow_apply]
    rw [← e]
    simpa [mul_comm, mul_left_comm, mul_assoc, add_comm] using
      ((hid.pow m).mul hzAnalytic.differentiableAt.hasDerivAt).deriv
  have hv : f z = (z - p) ^ m * g z := heq.self_of_nhds
  change deriv f z / f z = (m : ℂ) / (z - p) + deriv g z / g z
  rw [heq.deriv_eq, hd, hv]
  cases m with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_sub_one, pow_succ, Nat.cast_succ]
    field_simp [hz, hzNonzero, pow_ne_zero k hz] <;> ring



end Problem

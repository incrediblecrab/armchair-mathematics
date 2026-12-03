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

open scoped Topology

/-- At a zero of order `n + 1`, the Levinson auxiliary function `f + c f'`
has order exactly `n`. Thus a simple zero is not a zero of the auxiliary
function, and a multiple zero loses exactly one order. -/
theorem levinson_aux_order_at_zero {f : ℂ → ℂ} {s c : ℂ} {n : ℕ}
    (hf : AnalyticAt ℂ f s) (hc : c ≠ 0)
    (hn : analyticOrderAt f s = (n + 1 : ℕ)) :
    analyticOrderAt (fun z => f z + c * deriv f z) s = n := by
  have criterion (g : ℂ → ℂ) (k : ℕ) (hg : AnalyticAt ℂ g s) :
      analyticOrderAt g s = k ↔
        ∃ u : ℂ → ℂ, AnalyticAt ℂ u s ∧ u s ≠ 0 ∧
          g =ᶠ[𝓝 s] fun z => (z - s) ^ k • u z := by
    first
    | exact hg.analyticOrderAt_eq_natCast
    | apply analyticOrderAt_eq_natCast <;> assumption
    | apply analyticOrderAt_eq_natCast_iff <;> assumption
    | rw [hg.analyticOrderAt_eq_natCast]
      all_goals simp only [Filter.EventuallyEq, smul_eq_mul, and_assoc, and_left_comm,
        and_comm, eq_comm]
      done
    | exact?
  obtain ⟨u, hu, hu0, hfu⟩ := (criterion f (n + 1) hf).mp hn
  change f =ᶠ[𝓝 s] fun z => (z - s) ^ (n + 1) * u z at hfu
  let v : ℂ → ℂ := fun z => (z - s) * u z +
    c * (((n + 1 : ℕ) : ℂ) * u z + (z - s) * deriv u z)
  have hsub : AnalyticAt ℂ (fun z : ℂ => z - s) s :=
    analyticAt_id.sub analyticAt_const
  have hv : AnalyticAt ℂ v s :=
    (hsub.mul hu).add (analyticAt_const.mul
      ((analyticAt_const.mul hu).add (hsub.mul hu.deriv)))
  have hk : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hv0 : v s ≠ 0 := by
    simpa only [v, sub_self, zero_mul, zero_add, add_zero] using
      mul_ne_zero hc (mul_ne_zero hk hu0)
  have haux : AnalyticAt ℂ (fun z => f z + c * deriv f z) s :=
    hf.add (analyticAt_const.mul hf.deriv)
  apply (criterion _ n haux).mpr
  refine ⟨v, hv, hv0, ?_⟩
  have hlocal : ∀ᶠ z in 𝓝 s,
      f =ᶠ[𝓝 z] fun w => (w - s) ^ (n + 1) * u w := by
    first
    | exact eventually_eventually_nhds.mpr hfu
    | exact hfu.eventuallyEq_nhds
    | exact?
  have hua : ∀ᶠ z in 𝓝 s, AnalyticAt ℂ u z := by
    first | exact hu.eventually_analyticAt | exact hu.eventually | exact?
  filter_upwards [hlocal, hua] with z hz huz
  change f z + c * deriv f z = (z - s) ^ n * v z
  have hp : HasDerivAt (fun w : ℂ => (w - s) ^ (n + 1))
      (((n + 1 : ℕ) : ℂ) * (z - s) ^ n) z := by
    simpa using (((hasDerivAt_id z).sub_const s).pow (n + 1))
  have hd := (hp.mul huz.differentiableAt.hasDerivAt).congr_of_eventuallyEq hz
  rw [hz.self_of_nhds, hd.deriv]
  simp only [v, pow_succ]
  ring



end Problem

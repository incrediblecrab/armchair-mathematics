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

open MeasureTheory
open scoped Interval

theorem crossing_segment {a b c : ℝ} {σ g v : ℝ → ℝ} (hab : a ≤ b)
    (hσ : ∀ x ∈ Set.Ioo a b, σ x = c)
    (hg : ∀ x ∈ Set.uIcc a b, HasDerivAt g (v x) x)
    (hv : IntervalIntegrable v volume a b) :
    IntervalIntegrable (fun x => σ x * v x) volume a b ∧
      (∫ x in a..b, σ x * v x) = c * (g b - g a) := by
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ b := by simp [ae_iff]
  have heq : ∀ᵐ x : ℝ ∂volume, x ∈ Set.uIoc a b → σ x * v x = c * v x := by
    filter_upwards [hne] with x hxb hx
    have hx' : x ∈ Set.Ioc a b := by simpa [hab] using hx
    rw [hσ x ⟨hx'.1, lt_of_le_of_ne hx'.2 hxb⟩]
  constructor
  · apply (hv.const_mul c).congr_ae
    apply (ae_restrict_iff' measurableSet_uIoc).mpr
    filter_upwards [heq] with x hx hmem
    exact (hx hmem).symm
  · calc
      (∫ x in a..b, σ x * v x) = ∫ x in a..b, c * v x :=
        intervalIntegral.integral_congr_ae heq
      _ = c * (g b - g a) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_eq_sub_of_hasDerivAt hg hv]

theorem one_crossing {a p b l r : ℝ} {σ g v : ℝ → ℝ}
    (hap : a ≤ p) (hpb : p ≤ b)
    (hl : ∀ x ∈ Set.Ioo a p, σ x = l) (hr : ∀ x ∈ Set.Ioo p b, σ x = r)
    (hgl : ∀ x ∈ Set.uIcc a p, HasDerivAt g (v x) x)
    (hgr : ∀ x ∈ Set.uIcc p b, HasDerivAt g (v x) x)
    (hvl : IntervalIntegrable v volume a p) (hvr : IntervalIntegrable v volume p b)
    (ha : g a = 0) (hb : g b = 0) :
    -(∫ x in a..b, σ x * v x) = (r - l) * g p := by
  obtain ⟨il, el⟩ := crossing_segment hap hl hgl hvl
  obtain ⟨ir, er⟩ := crossing_segment hpb hr hgr hvr
  rw [← intervalIntegral.integral_add_adjacent_intervals il ir, el, er, ha, hb]
  ring

theorem crossing_telescope (c u : ℕ → ℝ) (n : ℕ) :
    -(∑ i ∈ Finset.range (n + 1), c i * (u (i + 1) - u i)) =
      c 0 * u 0 - c n * u (n + 1) +
        ∑ i ∈ Finset.range n, (c (i + 1) - c i) * u (i + 1) := by
  induction n with
  | zero => simp <;> ring
  | succ n ih =>
    conv_lhs => rw [Finset.sum_range_succ]
    conv_rhs => rw [Finset.sum_range_succ]
    linear_combination ih

#check intervalIntegral.sum_integral_adjacent_intervals
#check hasDerivAt_iff_tendsto_slope
#check Real.sign_of_pos
#check Real.sign_of_neg
#check Set.ncard_le_ncard_of_injOn



end Problem

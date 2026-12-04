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

theorem crossing_partition_tel (c u : ℕ → ℝ) (n : ℕ) :
    -(∑ i ∈ Finset.range (n + 1), c i * (u (i + 1) - u i)) =
      c 0 * u 0 - c n * u (n + 1) +
        ∑ i ∈ Finset.range n, (c (i + 1) - c i) * u (i + 1) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    conv_lhs => rw [Finset.sum_range_succ]
    conv_rhs => rw [Finset.sum_range_succ]
    linear_combination ih

theorem crossing_partition {σ g v : ℝ → ℝ} {p c : ℕ → ℝ} {n : ℕ}
    (hp : ∀ i ≤ n, p i ≤ p (i + 1))
    (hσ : ∀ i ≤ n, ∀ x ∈ Set.Ioo (p i) (p (i + 1)), σ x = c i)
    (hg : ∀ i ≤ n, ∀ x ∈ Set.uIcc (p i) (p (i + 1)), HasDerivAt g (v x) x)
    (hv : ∀ i ≤ n, IntervalIntegrable v volume (p i) (p (i + 1)))
    (ha : g (p 0) = 0) (hb : g (p (n + 1)) = 0) :
    -(∫ x in p 0..p (n + 1), σ x * v x) =
      ∑ i ∈ Finset.range n, (c (i + 1) - c i) * g (p (i + 1)) := by
  have seg (i : ℕ) (hi : i ≤ n) :
      IntervalIntegrable (fun x => σ x * v x) volume (p i) (p (i + 1)) ∧
      (∫ x in p i..p (i + 1), σ x * v x) = c i * (g (p (i + 1)) - g (p i)) := by
    have hne : ∀ᵐ x : ℝ ∂volume, x ≠ p (i + 1) := by simp [ae_iff]
    have heq : ∀ᵐ x : ℝ ∂volume, x ∈ Set.uIoc (p i) (p (i + 1)) →
        σ x * v x = c i * v x := by
      filter_upwards [hne] with x hxb hx
      have hx' : x ∈ Set.Ioc (p i) (p (i + 1)) := by simpa [hp i hi] using hx
      rw [hσ i hi x ⟨hx'.1, lt_of_le_of_ne hx'.2 hxb⟩]
    constructor
    · apply ((hv i hi).const_mul (c i)).congr_ae
      apply (ae_restrict_iff' measurableSet_uIoc).mpr
      filter_upwards [heq] with x hx hmem
      exact (hx hmem).symm
    · calc
        _ = ∫ x in p i..p (i + 1), c i * v x := intervalIntegral.integral_congr_ae heq
        _ = _ := by rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (hg i hi) (hv i hi)]
  have he : (∫ x in p 0..p (n + 1), σ x * v x) =
      ∑ i ∈ Finset.range (n + 1), c i * (g (p (i + 1)) - g (p i)) := by
    rw [← intervalIntegral.sum_integral_adjacent_intervals (a := p) (n := n + 1)
      (fun i hi => (seg i (by omega)).1)]
    apply Finset.sum_congr rfl
    intro i hi
    exact (seg i (by have := Finset.mem_range.mp hi; omega)).2
  rw [he]
  simpa [ha, hb] using crossing_partition_tel c (fun i => g (p i)) n

theorem crossing_index_card {T : ℝ} (hN : 0 < zeroCount T)
    (s : Finset ℕ) (z : ℕ → ℂ) (hinj : Set.InjOn z (↑s : Set ℕ))
    (hz : ∀ i ∈ s, IsNontrivialZero (z i) ∧ (z i).re = 1 / 2 ∧
      0 < (z i).im ∧ (z i).im ≤ T ∧ analyticOrderAt riemannZeta (z i) = 1) :
    s.card ≤ simpleCriticalZeroCount T := by
  classical
  let S : Set ℂ := {ρ : ℂ | IsNontrivialZero ρ ∧ ρ.re = 1 / 2 ∧
    0 < ρ.im ∧ ρ.im ≤ T ∧ analyticOrderAt riemannZeta ρ = 1}
  change s.card ≤ S.ncard
  rw [zeroCount, finsum_mem_def] at hN
  have hfin : (Function.support ((nontrivialZerosUpTo T).indicator zetaZeroOrder)).Finite := by
    by_contra hinf
    exact (ne_of_gt hN) (finsum_of_not_hasFiniteSupport hinf)
  have hS : S.Finite := hfin.subset (by
    rintro ρ ⟨hz', _, hpos, hle, hord⟩
    have hm : ρ ∈ nontrivialZerosUpTo T := ⟨hz', hpos, hle⟩
    change (nontrivialZerosUpTo T).indicator zetaZeroOrder ρ ≠ 0
    rw [Set.indicator_of_mem hm]
    simp [zetaZeroOrder, hord])
  simpa using (Set.ncard_le_ncard_of_injOn (s := (↑s : Set ℕ)) (t := S) z hz hinj hS)

theorem crossing_jump_sum_le {T : ℝ} (hN : 0 < zeroCount T)
    {c u : ℕ → ℝ} {n : ℕ} (hc : ∀ i ≤ n, |c i| ≤ 1) (hu : ∀ i < n, |u i| ≤ 1)
    (z : ℕ → ℂ) (hinj : Set.InjOn z (↑(Finset.range n) : Set ℕ))
    (hz : ∀ i < n, u i ≠ 0 → IsNontrivialZero (z i) ∧ (z i).re = 1 / 2 ∧
      0 < (z i).im ∧ (z i).im ≤ T ∧ analyticOrderAt riemannZeta (z i) = 1) :
    (∑ i ∈ Finset.range n, (c (i + 1) - c i) * u i) ≤
      2 * (simpleCriticalZeroCount T : ℝ) := by
  classical
  let s := (Finset.range n).filter fun i => u i ≠ 0
  have hs : s.card ≤ simpleCriticalZeroCount T := by
    apply crossing_index_card hN s z
    · apply hinj.mono
      intro i hi
      exact (Finset.mem_filter.mp (show i ∈ s from hi)).1
    · intro i hi
      obtain ⟨hr, hn⟩ := Finset.mem_filter.mp hi
      exact hz i (Finset.mem_range.mp hr) hn
  calc
    _ ≤ ∑ i ∈ Finset.range n, (if u i ≠ 0 then (2 : ℝ) else 0) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      by_cases h : u i = 0
      · simp [h]
      · rw [if_pos h]
        have hl := abs_le.mp (hc i (by omega))
        have hr := abs_le.mp (hc (i + 1) (by omega))
        have hd : |c (i + 1) - c i| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        calc
          _ ≤ |(c (i + 1) - c i) * u i| := le_abs_self _
          _ = |c (i + 1) - c i| * |u i| := abs_mul _ _
          _ ≤ 2 * 1 := mul_le_mul hd (hu i hi') (abs_nonneg _) (by norm_num)
          _ = 2 := by norm_num
    _ = ∑ i ∈ s, (2 : ℝ) := by simp [s, Finset.sum_filter]
    _ = 2 * (s.card : ℝ) := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs) (by norm_num)

theorem crossing_density_of_tenth (J : ℝ → ℝ)
    (hl : ∀ᶠ T in Filter.atTop, (zeroCount T : ℝ) / 10 ≤ J T)
    (hu : ∀ᶠ T in Filter.atTop, 0 < zeroCount T →
      J T ≤ 2 * (simpleCriticalZeroCount T : ℝ)) :
    SimpleCriticalLowerDensityAtLeast (1 / 20) := by
  intro ε hε
  filter_upwards [hl, hu] with T hl' hu'
  by_cases h : 0 < zeroCount T
  · have := hu' h
    have := mul_nonneg hε.le (Nat.cast_nonneg (zeroCount T) : (0 : ℝ) ≤ _)
    linarith
  · have he : zeroCount T = 0 := by omega
    simpa [he] using (Nat.cast_nonneg (simpleCriticalZeroCount T) : (0 : ℝ) ≤ _)



end Problem

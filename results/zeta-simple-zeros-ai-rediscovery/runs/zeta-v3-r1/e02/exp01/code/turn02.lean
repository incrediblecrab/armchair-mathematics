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

noncomputable def oddCriticalZeroCount (T : ℝ) : ℕ :=
  {ρ : ℂ | ρ ∈ nontrivialZerosUpTo T ∧ ρ.re = 1 / 2 ∧ Odd (zetaZeroOrder ρ)}.ncard

private theorem order_one_iff (ρ : ℂ) :
    zetaZeroOrder ρ = 1 ↔ analyticOrderAt riemannZeta ρ = 1 := by
  unfold zetaZeroOrder
  cases analyticOrderAt riemannZeta ρ using ENat.recTopCoe <;> simp

private theorem count_indicator (T : ℝ) :
    zeroCount T = ∑ᶠ ρ, (nontrivialZerosUpTo T).indicator zetaZeroOrder ρ := by
  unfold zeroCount
  apply finsum_congr
  intro ρ
  by_cases h : ρ ∈ nontrivialZerosUpTo T
  · rw [Set.indicator_of_mem h]
    first | exact finsum_pos h | simpa [h]
  · rw [Set.indicator_of_notMem h]
    first | exact finsum_neg h | simpa [h]

private theorem ncard_as_filter {α : Type*} (F : Finset α) (p : α → Prop)
    [DecidablePred p] (hp : ∀ x, p x → x ∈ F) :
    {x | p x}.ncard = (F.filter p).card := by
  have he : {x | p x} = (↑(F.filter p) : Set α) := by
    ext x
    exact ⟨fun hx => Finset.mem_filter.mpr ⟨hp x hx, hx⟩,
      fun hx => (Finset.mem_filter.mp hx).2⟩
  rw [he, Set.ncard_coe_finset]

private theorem three_filter_le (F : Finset ℂ) (w : ℂ → ℕ) (p q : ℂ → Prop)
    [DecidablePred p] [DecidablePred q]
    (hp : ∀ x, p x → Odd (w x)) (hq : ∀ x, p x → w x = 1 → q x) :
    3 * (F.filter p).card ≤ (∑ x ∈ F, w x) + 2 * (F.filter q).card := by
  rw [Finset.card_filter, Finset.card_filter, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : p x
  · obtain ⟨k, hk⟩ := hp x hx
    by_cases h1 : w x = 1
    · simp [hx, hq x hx h1, h1]
    · by_cases h' : q x <;> simp [hx, h'] <;> omega
  · simp [hx]

theorem oddCritical_count_le (T : ℝ) (hN : zeroCount T ≠ 0) :
    3 * oddCriticalZeroCount T ≤ zeroCount T + 2 * simpleCriticalZeroCount T := by
  classical
  let w := (nontrivialZerosUpTo T).indicator zetaZeroOrder
  have hsum : zeroCount T = ∑ᶠ ρ, w ρ := count_indicator T
  have hw : (Function.support w).Finite := by
    by_contra hinf
    exact hN (hsum.trans (finsum_of_infinite_support hinf))
  let F := hw.toFinset
  have hF {x : ℂ} : x ∈ F ↔ w x ≠ 0 := hw.mem_toFinset
  have hcounts : zeroCount T = ∑ x ∈ F, w x :=
    hsum.trans (finsum_eq_sum_of_support_subset w (by
      intro x hx
      exact hF.mpr hx))
  let p := fun x : ℂ => x ∈ nontrivialZerosUpTo T ∧ x.re = 1 / 2 ∧ Odd (zetaZeroOrder x)
  let q := fun x : ℂ => IsNontrivialZero x ∧ x.re = 1 / 2 ∧ 0 < x.im ∧ x.im ≤ T ∧
    analyticOrderAt riemannZeta x = 1
  have hp {x : ℂ} (hx : p x) : w x = zetaZeroOrder x := Set.indicator_of_mem hx.1 _
  have hodd (x : ℂ) (hx : p x) : Odd (w x) := by
    rw [hp hx]
    exact hx.2.2
  have hpc : oddCriticalZeroCount T = (F.filter p).card :=
    ncard_as_filter F p (by
      intro x hx
      apply hF.mpr
      obtain ⟨k, hk⟩ := hodd x hx
      omega)
  have hqc : simpleCriticalZeroCount T = (F.filter q).card :=
    ncard_as_filter F q (by
      intro x hx
      have hxt : x ∈ nontrivialZerosUpTo T := ⟨hx.1, hx.2.2.1, hx.2.2.2.1⟩
      have ho : zetaZeroOrder x = 1 := (order_one_iff x).2 hx.2.2.2.2
      apply hF.mpr
      change (nontrivialZerosUpTo T).indicator zetaZeroOrder x ≠ 0
      simp [Set.indicator_of_mem hxt, ho])
  rw [hpc, hqc, hcounts]
  apply three_filter_le F w p q hodd
  intro x hx h1
  have hz := (hp hx).symm.trans h1
  exact ⟨hx.1.1, hx.2.1, hx.1.2.1, hx.1.2.2, (order_one_iff x).1 hz⟩

theorem simpleDensity_of_oddDensity
    (h : ∀ δ > (0 : ℝ), ∀ᶠ T in Filter.atTop,
      (7 / 20 - δ) * (zeroCount T : ℝ) ≤ oddCriticalZeroCount T) :
    SimpleCriticalLowerDensityAtLeast (1 / 40) := by
  intro ε hε
  filter_upwards [h (2 * ε / 3) (by positivity)] with T hT
  by_cases hz : zeroCount T = 0
  · simp [hz]
  · have hb : 3 * (oddCriticalZeroCount T : ℝ) ≤
          (zeroCount T : ℝ) + 2 * (simpleCriticalZeroCount T : ℝ) := by
      exact_mod_cast oddCritical_count_le T hz
    nlinarith only [hb, hT]

theorem answer (κ : ℝ) (hκ : κ = 0) : SimpleCriticalLowerDensityAtLeast κ :=
  density_of_nonpos (le_of_eq hκ)


#check @answer
#print axioms answer

end Problem

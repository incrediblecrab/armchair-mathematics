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

theorem selberg_mangoldt_row_exact (r : ℕ) (D : Finset ℕ) :
    (∑ k ∈ D, ArithmeticFunction.vonMangoldt k *
      ((ArithmeticFunction.moebius (r * k) : ℝ) / ((r * k).totient : ℝ))) =
    -((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ)) *
      ∑ p ∈ D.filter (fun p => p.Prime ∧ ¬ p ∣ r),
        Real.log (p : ℝ) / ((p : ℝ) - 1) := by
  classical
  rw [Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : k.Prime ∧ ¬ k ∣ r
  · rw [if_pos h]
    obtain ⟨hp, hnd⟩ := h
    have hc : r.Coprime k := (hp.coprime_iff_not_dvd.mpr hnd).symm
    have hm : ArithmeticFunction.moebius (r * k) =
        ArithmeticFunction.moebius r * ArithmeticFunction.moebius k := by
      first
      | exact ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc
      | exact ArithmeticFunction.isMultiplicative_moebius.2 hc
      | exact ArithmeticFunction.moebius_isMultiplicative.map_mul_of_coprime hc
      | exact?
    have hmp : ArithmeticFunction.moebius k = -1 := by
      first | exact ArithmeticFunction.moebius_apply_prime hp | exact?
    have hf : (r * k).totient = r.totient * k.totient := by
      first | exact Nat.totient_mul hc | exact?
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp, hm, hmp, hf, Nat.totient_prime hp]
    simp [Nat.cast_sub hp.one_lt.le, div_eq_mul_inv, mul_inv_rev] <;> ring
  · rw [if_neg h]
    by_cases hz : ArithmeticFunction.vonMangoldt k = 0
    · simp [hz]
    have hpow : IsPrimePow k := by
      first
      | exact ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hz
      | by_contra hn
        exact hz (by simp [ArithmeticFunction.vonMangoldt, hn])
    obtain ⟨p, a, hp, ha, he⟩ :
        ∃ p a : ℕ, p.Prime ∧ 0 < a ∧ p ^ a = k := by
      first
      | exact isPrimePow_nat_iff.mp hpow
      | exact Nat.isPrimePow_iff.mp hpow
      | rcases hpow with ⟨p, a, hp, ha, he⟩
        refine ⟨p, a, ?_, ha, he⟩
        first | exact hp | exact Nat.prime_iff.mp hp | exact Nat.prime_iff.mpr hp
      | rcases hpow with ⟨p, hp, a, ha, he⟩
        refine ⟨p, a, ?_, ha, he⟩
        first | exact hp | exact Nat.prime_iff.mp hp | exact Nat.prime_iff.mpr hp
    have hns : ¬ Squarefree (r * k) := by
      intro hs
      have hno (hd : p * p ∣ r * k) : False := by
        have hu : IsUnit p := hs p hd
        exact hp.ne_one (by simpa using hu)
      cases a with
      | zero => omega
      | succ a =>
        cases a with
        | zero =>
          have he' : p = k := by simpa using he
          refine h ⟨by simpa only [← he'] using hp, fun hd => hno ?_⟩
          obtain ⟨v, hv⟩ := hd
          exact ⟨v, by rw [hv, ← he']; ring⟩
        | succ a =>
          have hd : p * p ∣ k := by
            refine ⟨p ^ a, ?_⟩
            rw [← he]
            simp only [pow_succ]
            ring
          exact hno (hd.trans (show k ∣ r * k from ⟨r, Nat.mul_comm r k⟩))
    have hm : ArithmeticFunction.moebius (r * k) = 0 := by
      first
      | exact ArithmeticFunction.moebius_eq_zero_of_not_squarefree hns
      | exact ArithmeticFunction.moebius_eq_zero_iff.mpr hns
      | simp [ArithmeticFunction.moebius, hns]
    simp [hm]



end Problem

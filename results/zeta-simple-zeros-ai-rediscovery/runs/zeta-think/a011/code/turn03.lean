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

-- from e06/library/l00
theorem tenth_density_of_ordinate_energy (E : ℝ → ℝ)
    (hcollision : ∀ᶠ T in Filter.atTop,
      2 * (zeroCount T : ℝ) ≤ simpleCriticalZeroCount T + E T)
    (henergy : ∀ᶠ T in Filter.atTop, E T ≤ 19 / 10 * (zeroCount T : ℝ)) :
    SimpleCriticalLowerDensityAtLeast (1 / 10) := by
  intro ε hε
  filter_upwards [hcollision, henergy] with T hc he
  have hN : 0 ≤ (zeroCount T : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_nonneg hε.le hN]

/-- Uniform error for the coprime prime row at every cutoff `r ≤ n ≤ M`.
The hypotheses are the scalar prime-sum bounds; the conclusion accounts for
both the integer cutoff `n / r` and the omission of primes dividing `r`. -/
theorem selberg_uniform_prefix_row_error
    (hupper : ∀ m K : ℕ, 1 ≤ m → 1 ≤ K →
      (∑ p ∈ (Finset.range (m+1)).filter Nat.Prime,
        Real.log (p : ℝ) / ((p : ℝ) - 1)) ≤
        (K : ℝ) + (1 + 1 / (K : ℝ))^2 *
          Real.log (((K : ℝ) + 1) * (m : ℝ)))
    (hlower : ∀ m r K : ℕ, 1 ≤ m → 1 ≤ r → 1 ≤ K →
      Real.log (m : ℝ) - 1 - (K : ℝ) - Real.log (r : ℝ) / (K : ℝ) ≤
        ∑ p ∈ ((Finset.range (m+1)).filter Nat.Prime).filter (fun p => ¬ p ∣ r),
          Real.log (p : ℝ) / ((p : ℝ) - 1))
    {M n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) (hnM : n ≤ M) :
    |(∑ p ∈ ((Finset.range (n/r+1)).filter Nat.Prime).filter (fun p => ¬ p ∣ r),
        Real.log (p : ℝ) / ((p : ℝ) - 1)) -
        (Real.log (n : ℝ) - Real.log (r : ℝ))| ≤
      5 * (Real.sqrt (Real.log (M : ℝ)) + 1) := by
  classical
  let m := n / r
  let s := Real.sqrt (Real.log (M : ℝ))
  let K := ⌊s⌋₊ + 1
  let primes (t : ℕ) := (Finset.range (t+1)).filter Nat.Prime
  let F (p : ℕ) := Real.log (p : ℝ) / ((p : ℝ) - 1)
  let P := ∑ p ∈ (primes m).filter (fun p => ¬ p ∣ r), F p
  change |P - (Real.log (n : ℝ) - Real.log (r : ℝ))| ≤ 5 * (s + 1)

  have hrpos : 0 < r := by omega
  have hm : 1 ≤ m := (Nat.le_div_iff_mul_le hrpos).2 (by simpa using hrn)
  have hmn : m ≤ n := Nat.div_le_self n r
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (hr.trans hrn)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast ((hr.trans hrn).trans hnM)
  have hr' : 0 < (r : ℝ) := lt_of_lt_of_le zero_lt_one hr1
  have hm' : 0 < (m : ℝ) := lt_of_lt_of_le zero_lt_one hm1
  have hn' : 0 < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1

  have he : n % r + r * m = n := Nat.mod_add_div n r
  have hrem : n % r < r := Nat.mod_lt _ hrpos
  have hrle : r ≤ r * m := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left r hm
  have hleft : r * m ≤ n := by omega
  have hright : n ≤ 2 * (r * m) := by omega
  have hlog₁ := Real.log_le_log (mul_pos hr' hm')
    (show (r : ℝ) * (m : ℝ) ≤ (n : ℝ) by exact_mod_cast hleft)
  have hlog₂ := Real.log_le_log hn'
    (show (n : ℝ) ≤ 2 * ((r : ℝ) * (m : ℝ)) by exact_mod_cast hright)
  rw [Real.log_mul hr'.ne' hm'.ne'] at hlog₁
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (mul_pos hr' hm').ne',
    Real.log_mul hr'.ne' hm'.ne'] at hlog₂

  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs₂ : s^2 = Real.log (M : ℝ) := Real.sq_sqrt (Real.log_nonneg hM1)
  have hKn : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le _)
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hKn
  have hK : 0 < (K : ℝ) := lt_of_lt_of_le zero_lt_one hK1
  have hKdef : (K : ℝ) = (⌊s⌋₊ : ℝ) + 1 := by simp [K]
  have hsK : s ≤ (K : ℝ) := by rw [hKdef]; exact (Nat.lt_floor_add_one s).le
  have hKs : (K : ℝ) ≤ s + 1 := by rw [hKdef]; linarith only [Nat.floor_le hs]
  have hquot (u : ℕ) (hu : 0 < (u : ℝ)) (huM : u ≤ M) :
      Real.log (u : ℝ) / (K : ℝ) ≤ s := by
    apply (div_le_iff₀ hK).2
    have h := Real.log_le_log hu (show (u : ℝ) ≤ (M : ℝ) by exact_mod_cast huM)
    nlinarith only [h, hs₂, mul_le_mul_of_nonneg_left hsK hs]

  have hsub : P ≤ ∑ p ∈ primes m, F p := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro p hp _
    have hp' : Nat.Prime p := (Finset.mem_filter.mp
      (show p ∈ (Finset.range (m+1)).filter Nat.Prime from hp)).2
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp'.one_lt.le
    exact div_nonneg (Real.log_nonneg hp1) (sub_nonneg.mpr hp1)
  have hlo : Real.log (m : ℝ) - 1 - (K : ℝ) - Real.log (r : ℝ) / (K : ℝ) ≤ P :=
    hlower m r K hm hr hKn
  have hhi : P ≤ (K : ℝ) + (1 + 1 / (K : ℝ))^2 *
      Real.log (((K : ℝ) + 1) * (m : ℝ)) :=
    hsub.trans (hupper m K hm hKn)
  have hu : 1 / (K : ℝ) ≤ 1 := (div_le_iff₀ hK).2 (by simpa using hK1)
  have hu₀ : 0 ≤ 1 / (K : ℝ) := by positivity
  have hfactor : (1 + 1 / (K : ℝ))^2 ≤ 1 + 3 / (K : ℝ) := by
    rw [show (3 : ℝ) / (K : ℝ) = 3 * (1 / (K : ℝ)) by ring]
    nlinarith only [mul_nonneg hu₀ (sub_nonneg.mpr hu)]
  have hKp : 0 < (K : ℝ) + 1 := by positivity
  have hLK : Real.log ((K : ℝ) + 1) ≤ (K : ℝ) := by
    linarith only [Real.log_le_sub_one_of_pos hKp]
  have hprod : 0 ≤ Real.log ((K : ℝ) + 1) + Real.log (m : ℝ) :=
    add_nonneg (Real.log_nonneg (by linarith only [hK1])) (Real.log_nonneg hm1)
  rw [Real.log_mul hKp.ne' hm'.ne'] at hhi
  have hhi' : P ≤ 2 * (K : ℝ) + 3 + Real.log (m : ℝ) +
      3 * (Real.log (m : ℝ) / (K : ℝ)) := by
    calc
      _ ≤ _ := hhi
      _ ≤ (K : ℝ) + (1 + 3 / (K : ℝ)) * ((K : ℝ) + Real.log (m : ℝ)) :=
        add_le_add le_rfl (mul_le_mul hfactor (add_le_add hLK le_rfl) hprod (by positivity))
      _ = _ := by field_simp [hK.ne'] <;> ring

  apply abs_le.mpr
  constructor
  · linarith only [hlo, hlog₂, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
      hquot r hr' (hrn.trans hnM), hKs, hs]
  · linarith only [hhi', hlog₁, hquot m hm' (hmn.trans hnM), hKs]



end Problem

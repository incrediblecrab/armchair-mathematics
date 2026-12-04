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

open scoped BigOperators ComplexConjugate

set_option maxHeartbeats 1000000 in
theorem truncated_mollified_dirichlet_diagonal (M X : ℕ) (a b : ℕ → ℂ) :
    let S := Finset.Icc 1 M
    let C (k : ℕ) : ℂ :=
      ∑ m ∈ S, if m ∣ k ∧ k ≤ m * X then a m * b (k / m) else 0
    (∑ k ∈ Finset.Icc 1 (M * X), C k * conj (C k) / (k : ℂ)) =
      ∑ m ∈ S, ∑ n ∈ S,
        let d := Nat.lcm m n
        (a m * conj (a n) / (d : ℂ)) *
          ∑ r ∈ Finset.Icc 1 (min (m * X) (n * X) / d),
            b (r * d / m) * conj (b (r * d / n)) / (r : ℂ) := by
  classical
  intro S C
  let K := Finset.Icc 1 (M * X)
  let P (m k : ℕ) : Prop := m ∣ k ∧ k ≤ m * X
  let V (m n k : ℕ) : ℂ := b (k / m) * conj (b (k / n)) / (k : ℂ)
  have hexpand (k : ℕ) :
      C k * conj (C k) / (k : ℂ) =
        ∑ m ∈ S, ∑ n ∈ S, (a m * conj (a n)) *
          (if P m k ∧ P n k then V m n k else 0) := by
    dsimp only [C]
    rw [div_eq_mul_inv, map_sum, Finset.sum_mul]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    by_cases hm : m ∣ k ∧ k ≤ m * X <;> by_cases hn : n ∣ k ∧ k ≤ n * X <;>
      simp [P, hm, hn, V, map_mul, div_eq_mul_inv] <;> ring
  change (∑ k ∈ K, C k * conj (C k) / (k : ℂ)) = _
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [← Finset.mul_sum]
  let d := Nat.lcm m n
  let U := min (m * X) (n * X)
  let J := Finset.Icc 1 (U / d)
  change (a m * conj (a n)) *
      (∑ k ∈ K, if P m k ∧ P n k then V m n k else 0) =
    (a m * conj (a n) / (d : ℂ)) *
      ∑ r ∈ J, b (r * d / m) * conj (b (r * d / n)) / (r : ℂ)
  have hmM : 1 ≤ m ∧ m ≤ M := Finset.mem_Icc.mp hm
  have hnM : 1 ≤ n ∧ n ≤ M := Finset.mem_Icc.mp hn
  have hd : 0 < d := by
    change 0 < Nat.lcm m n
    have hmpos : 0 < m := hmM.1
    have hnpos : 0 < n := hnM.1
    first | exact Nat.lcm_pos hmpos hnpos | positivity | exact?
  have hset : K.filter (fun k => P m k ∧ P n k) = J.image (fun r => r * d) := by
    ext k
    constructor
    · intro hk
      obtain ⟨hkK, hmk, hnk⟩ := Finset.mem_filter.mp hk
      have hkpos : 0 < k := (Finset.mem_Icc.mp hkK).1
      have hdk : d ∣ k := Nat.lcm_dvd hmk.1 hnk.1
      obtain ⟨r, hr⟩ := hdk
      have he : r * d = k := (Nat.mul_comm r d).trans hr.symm
      have hrpos : 1 ≤ r := by
        by_contra h
        have hr0 : r = 0 := by omega
        have hk0 : k = 0 := by simpa only [hr0, Nat.zero_mul] using he.symm
        omega
      have hle : r * d ≤ U := by
        rw [he]
        exact le_min hmk.2 hnk.2
      exact Finset.mem_image.mpr ⟨r, Finset.mem_Icc.mpr
        ⟨hrpos, (Nat.le_div_iff_mul_le hd).mpr hle⟩, he⟩
    · intro hk
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hk
      have hrJ : 1 ≤ r ∧ r ≤ U / d := Finset.mem_Icc.mp hr
      have hU : r * d ≤ U := (Nat.le_div_iff_mul_le hd).mp hrJ.2
      have hmX : r * d ≤ m * X := hU.trans (min_le_left _ _)
      have hnX : r * d ≤ n * X := hU.trans (min_le_right _ _)
      have hdk : d ∣ r * d := ⟨r, Nat.mul_comm r d⟩
      have hmd : m ∣ d := Nat.dvd_lcm_left m n
      have hnd : n ∣ d := Nat.dvd_lcm_right m n
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hrJ.1 hd,
            hmX.trans (Nat.mul_le_mul_right X hmM.2)⟩,
          ⟨dvd_trans hmd hdk, hmX⟩, ⟨dvd_trans hnd hdk, hnX⟩⟩
  have hkernel :
      (∑ k ∈ K, if P m k ∧ P n k then V m n k else 0) =
        (d : ℂ)⁻¹ * ∑ r ∈ J, b (r * d / m) * conj (b (r * d / n)) / (r : ℂ) := calc
    _ = ∑ k ∈ K.filter (fun k => P m k ∧ P n k), V m n k := by
      rw [Finset.sum_filter]
    _ = ∑ r ∈ J, V m n (r * d) := by
      rw [hset]
      apply Finset.sum_image
      intro r _ s _ hrs
      change r * d = s * d at hrs
      first | exact Nat.eq_of_mul_eq_mul_right hd hrs | exact mul_right_cancel₀ hd.ne' hrs
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hi : ((r : ℂ) * (d : ℂ))⁻¹ = (d : ℂ)⁻¹ * (r : ℂ)⁻¹ := by
        first | exact mul_inv_rev _ _ | simp [mul_comm]
      simp only [V, Nat.cast_mul, div_eq_mul_inv, hi] <;> ring
  rw [hkernel]
  simp only [div_eq_mul_inv, mul_assoc]



end Problem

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

theorem selberg_prime_log_sum_upper (M K : ℕ) (hM : 0 < M) (hK : 0 < K) :
    (∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, Real.log (p : ℝ) / ((p : ℝ) - 1)) ≤
      (K : ℝ) + (((K : ℝ) + 1) / (K : ℝ)) ^ 2 *
        Real.log (((K + 1) * M : ℕ) : ℝ) := by
  classical
  let N := (K + 1) * M
  let A := Finset.Icc 1 M
  let B := Finset.Icc 1 N
  let P := A.filter Nat.Prime
  let w : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n
  let c := ((K : ℝ) + 1) / (K : ℝ)
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hc : 0 ≤ c := div_nonneg (by positivity) hKr.le
  have hw (n : ℕ) : 0 ≤ w n := by
    change 0 ≤ ArithmeticFunction.vonMangoldt n
    first | exact ArithmeticFunction.vonMangoldt_nonneg | exact ArithmeticFunction.vonMangoldt_nonneg n | exact?
  have hfloor (n : ℕ) (hn : n ∈ A) :
      (K : ℝ) * (M : ℝ) * (w n / (n : ℝ)) ≤ ((N / n : ℕ) : ℝ) * w n := by
    obtain ⟨hn1, hnM⟩ := Finset.mem_Icc.mp hn
    have hn0 : 0 < n := hn1
    have hr := Nat.mod_lt N hn0
    have he := Nat.mod_add_div N n
    have hN : N = K * M + M := by simp [N, Nat.add_mul]
    have hle : K * M ≤ n * (N / n) := by omega
    have hle' : (K : ℝ) * (M : ℝ) ≤ (n : ℝ) * ((N / n : ℕ) : ℝ) := by
      exact_mod_cast hle
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hn').2
    simpa only [mul_assoc, mul_comm, mul_left_comm] using
      mul_le_mul_of_nonneg_right hle' (hw n)
  have hcopies (n : ℕ) (hn : n ∈ A) :
      ((N / n : ℕ) : ℝ) * w n ≤ ∑ t ∈ B, if n ∣ t then w n else 0 := by
    have hn0 : 0 < n := (Finset.mem_Icc.mp hn).1
    let C := Finset.Icc 1 (N / n)
    let g : ℕ → ℝ := fun t => if n ∣ t then w n else 0
    have hg (a : ℕ) : g (n * a) = w n := if_pos ⟨a, rfl⟩
    have hs : C.image (fun a => n * a) ⊆ B := by
      intro t ht
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨ha1, haq⟩ := Finset.mem_Icc.mp ha
      refine Finset.mem_Icc.mpr ⟨Nat.mul_pos hn0 ha1, (Nat.mul_le_mul_left n haq).trans ?_⟩
      have he := Nat.mod_add_div N n
      omega
    calc
      ((N / n : ℕ) : ℝ) * w n = ∑ a ∈ C, g (n * a) := by
        simp [hg, C, Nat.card_Icc, nsmul_eq_mul]
      _ = ∑ t ∈ C.image (fun a => n * a), g t := by
        symm
        apply Finset.sum_image
        intro a ha b hb hab
        exact Nat.eq_of_mul_eq_mul_left hn0 hab
      _ ≤ ∑ t ∈ B, g t := Finset.sum_le_sum_of_subset_of_nonneg hs (by
        intro t _ _
        change 0 ≤ (if n ∣ t then w n else 0)
        split_ifs <;> first | exact hw n | exact le_rfl)
  have hrow (t : ℕ) (ht : t ∈ B) :
      (∑ n ∈ A, if n ∣ t then w n else 0) ≤ Real.log (N : ℝ) := by
    obtain ⟨ht1, htN⟩ := Finset.mem_Icc.mp ht
    have ht0 : 0 < t := ht1
    have hs : A.filter (fun n => n ∣ t) ⊆ t.divisors := by
      intro n hn
      exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hn).2, ht0.ne'⟩
    calc
      _ = ∑ n ∈ A.filter (fun n => n ∣ t), w n := by rw [Finset.sum_filter]
      _ ≤ ∑ n ∈ t.divisors, w n :=
        Finset.sum_le_sum_of_subset_of_nonneg hs (by intro n _ _; exact hw n)
      _ = Real.log (t : ℝ) := by
        change (∑ n ∈ t.divisors, ArithmeticFunction.vonMangoldt n) = _
        first | exact ArithmeticFunction.vonMangoldt_sum | exact ArithmeticFunction.vonMangoldt_sum t | exact?
      _ ≤ _ := Real.log_le_log (by exact_mod_cast ht0) (by exact_mod_cast htN)
  have hmain : (∑ n ∈ A, w n / (n : ℝ)) ≤ c * Real.log (N : ℝ) := by
    suffices hs : ((K : ℝ) * (M : ℝ)) * (∑ n ∈ A, w n / (n : ℝ)) ≤
        ((K : ℝ) * (M : ℝ)) * (c * Real.log (N : ℝ)) by
      exact le_of_not_gt (fun h =>
        (not_lt_of_ge hs) (mul_lt_mul_of_pos_left h (mul_pos hKr hMr)))
    calc
      _ = ∑ n ∈ A, ((K : ℝ) * (M : ℝ)) * (w n / (n : ℝ)) := by rw [Finset.mul_sum]
      _ ≤ ∑ n ∈ A, ((N / n : ℕ) : ℝ) * w n := Finset.sum_le_sum hfloor
      _ ≤ ∑ n ∈ A, ∑ t ∈ B, if n ∣ t then w n else 0 := Finset.sum_le_sum hcopies
      _ = ∑ t ∈ B, ∑ n ∈ A, if n ∣ t then w n else 0 := Finset.sum_comm
      _ ≤ ∑ _t ∈ B, Real.log (N : ℝ) := Finset.sum_le_sum hrow
      _ = (N : ℝ) * Real.log (N : ℝ) := by simp [B, Nat.card_Icc, nsmul_eq_mul]
      _ = (((K : ℝ) + 1) * (M : ℝ)) * Real.log (N : ℝ) := by
        exact congrArg (fun x : ℝ => x * Real.log (N : ℝ))
          (show (N : ℝ) = ((K : ℝ) + 1) * (M : ℝ) by simp [N])
      _ = _ := by dsimp only [c]; field_simp [hKr.ne'] <;> ring
  have hmass : (∑ p ∈ P, w p / (p : ℝ)) ≤ c * Real.log (N : ℝ) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (show P ⊆ A from
      Finset.filter_subset _ _) ?_) hmain
    intro n _ _
    exact div_nonneg (hw n) (Nat.cast_nonneg n)
  have hcut : (∑ p ∈ P, if p ≤ K then (1 : ℝ) else 0) ≤ (K : ℝ) := by
    have hs : P.filter (fun p => p ≤ K) ⊆ Finset.Icc 1 K := by
      intro p hp
      obtain ⟨hpP, hpK⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hpP).1).1, hpK⟩
    calc
      _ = ∑ _p ∈ P.filter (fun p => p ≤ K), (1 : ℝ) := by
        symm
        rw [Finset.sum_filter]
      _ = ((P.filter (fun p => p ≤ K)).card : ℝ) := by simp
      _ ≤ ((Finset.Icc 1 K).card : ℝ) := by exact_mod_cast Finset.card_le_card hs
      _ = _ := by simp [Nat.card_Icc]
  have hpoint (p : ℕ) (hp : p ∈ P) :
      Real.log (p : ℝ) / ((p : ℝ) - 1) ≤
        (if p ≤ K then (1 : ℝ) else 0) + c * (w p / (p : ℝ)) := by
    have hpP : Nat.Prime p := (Finset.mem_filter.mp hp).2
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hpP.one_lt
    have hp0 : (0 : ℝ) < p := by linarith
    by_cases h : p ≤ K
    · rw [if_pos h]
      have hlog : Real.log (p : ℝ) / ((p : ℝ) - 1) ≤ 1 := by
        apply (div_le_iff₀ (sub_pos.mpr hp1)).2
        simpa using Real.log_le_sub_one_of_pos hp0
      exact hlog.trans (le_add_of_nonneg_right (mul_nonneg hc (div_nonneg (hw p) hp0.le)))
    · rw [if_neg h, zero_add]
      have hkp : K + 1 ≤ p := by omega
      have hkp' : (K : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hkp
      have hratio : (p : ℝ) / ((p : ℝ) - 1) ≤ c := by
        apply (div_le_div_iff₀ (sub_pos.mpr hp1) hKr).2
        nlinarith only [hkp']
      have hv : w p = Real.log (p : ℝ) := by
        change ArithmeticFunction.vonMangoldt p = _
        first | exact ArithmeticFunction.vonMangoldt_apply_prime hpP | exact?
      rw [hv]
      calc
        _ = ((p : ℝ) / ((p : ℝ) - 1)) * (Real.log (p : ℝ) / (p : ℝ)) := by
          field_simp [hp0.ne', (sub_pos.mpr hp1).ne'] <;> ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hratio (div_nonneg (Real.log_nonneg hp1.le) hp0.le)
  change (∑ p ∈ P, Real.log (p : ℝ) / ((p : ℝ) - 1)) ≤
    (K : ℝ) + c ^ 2 * Real.log (N : ℝ)
  calc
    _ ≤ ∑ p ∈ P, ((if p ≤ K then (1 : ℝ) else 0) + c * (w p / (p : ℝ))) :=
      Finset.sum_le_sum hpoint
    _ = (∑ p ∈ P, if p ≤ K then (1 : ℝ) else 0) + c * (∑ p ∈ P, w p / (p : ℝ)) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ (K : ℝ) + c * (c * Real.log (N : ℝ)) :=
      add_le_add hcut (mul_le_mul_of_nonneg_left hmass hc)
    _ = _ := by ring



end Problem

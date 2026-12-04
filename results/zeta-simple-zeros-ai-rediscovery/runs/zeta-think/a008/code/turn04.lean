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

open Nat in
set_option maxHeartbeats 1000000 in
theorem logarithmic_mollifier_lcm_diagonal (M : ℕ) (w : ℕ → ℝ) (a b : ℝ) :
    let D := Finset.Icc 1 M
    let Y := fun r : ℕ => ∑ d ∈ D, if r ∣ d then w d / (d : ℝ) else 0
    (∑ d ∈ D, ∑ e ∈ D,
      w d * w e * (a + b * Real.log d) * (a + b * Real.log e) / (Nat.lcm d e : ℝ)) =
      ∑ r ∈ D, (r.totient : ℝ) *
        ((a + b * Real.log r) * Y r +
          b * ∑ j ∈ D, ArithmeticFunction.vonMangoldt j * Y (r * j)) ^ 2 := by
  classical
  intro D Y
  let u (d : ℕ) : ℝ := w d / (d : ℝ)
  let g (d : ℕ) : ℝ := u d * (a + b * Real.log d)
  have hmem {d : ℕ} : d ∈ D ↔ 0 < d ∧ d ≤ M := Finset.mem_Icc
  have hlogsum (k : ℕ) :
      (∑ j ∈ k.divisors, ArithmeticFunction.vonMangoldt j) = Real.log k := by
    first | exact ArithmeticFunction.vonMangoldt_sum
          | exact ArithmeticFunction.vonMangoldt_sum k
          | exact?
  have hlog (d r : ℕ) (hd : d ∈ D) (hr : r ∈ D) (hdr : r ∣ d) :
      (∑ j ∈ D, if r * j ∣ d then ArithmeticFunction.vonMangoldt j else 0) =
        Real.log d - Real.log r := by
    obtain ⟨k, hk⟩ := hdr
    have hkd : k ∣ d := ⟨r, hk.trans (Nat.mul_comm r k)⟩
    have hkpos := Nat.pos_of_dvd_of_pos hkd (hmem.mp hd).1
    have hfil : D.filter (fun j => r * j ∣ d) = k.divisors := by
      ext j
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨_, ⟨i, hi⟩⟩
        refine ⟨⟨i, Nat.eq_of_mul_eq_mul_left (hmem.mp hr).1 ?_⟩, hkpos.ne'⟩
        exact hk.symm.trans (by simpa only [Nat.mul_assoc] using hi)
      · rintro ⟨hj, _⟩
        refine ⟨hmem.mpr ⟨Nat.pos_of_dvd_of_pos hj hkpos,
          (Nat.le_of_dvd hkpos hj).trans
            ((Nat.le_of_dvd (hmem.mp hd).1 hkd).trans (hmem.mp hd).2)⟩, ?_⟩
        obtain ⟨i, hi⟩ := hj
        exact ⟨i, by simp only [hk, hi, Nat.mul_assoc]⟩
    have hrz : (r : ℝ) ≠ 0 := by exact_mod_cast (hmem.mp hr).1.ne'
    have hkz : (k : ℝ) ≠ 0 := by exact_mod_cast hkpos.ne'
    rw [← Finset.sum_filter, hfil, hlogsum, hk, Nat.cast_mul, Real.log_mul hrz hkz]
    ring
  have hturn (r : ℕ) :
      (∑ j ∈ D, ArithmeticFunction.vonMangoldt j * Y (r * j)) =
        ∑ d ∈ D, (∑ j ∈ D, if r * j ∣ d then ArithmeticFunction.vonMangoldt j else 0) *
          u d := by
    change (∑ j ∈ D, ArithmeticFunction.vonMangoldt j *
      ∑ d ∈ D, if r * j ∣ d then u d else 0) = _
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d hd
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h : r * j ∣ d <;> simp [h]
  have hw (r : ℕ) (hr : r ∈ D) :
      (∑ d ∈ D, if r ∣ d then g d else 0) =
        (a + b * Real.log r) * Y r +
          b * ∑ j ∈ D, ArithmeticFunction.vonMangoldt j * Y (r * j) := by
    rw [hturn]
    change _ = (a + b * Real.log r) * (∑ d ∈ D, if r ∣ d then u d else 0) +
      b * ∑ d ∈ D, (∑ j ∈ D, if r * j ∣ d then ArithmeticFunction.vonMangoldt j else 0) * u d
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    by_cases h : r ∣ d
    · simp only [if_pos h, hlog d r hd hr h, g]
      ring
    · have hn (j : ℕ) : ¬ r * j ∣ d :=
        fun hp => h (dvd_trans (show r ∣ r * j from ⟨j, rfl⟩) hp)
      simp [h, hn]
  have hkernel (d e : ℕ) (hd : d ∈ D) :
      (∑ r ∈ D, if r ∣ d ∧ r ∣ e then (r.totient : ℝ) else 0) = (Nat.gcd d e : ℝ) := by
    have hg := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left d e) (hmem.mp hd).1
    have hfil : D.filter (fun r => r ∣ d ∧ r ∣ e) = (Nat.gcd d e).divisors := by
      ext r
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨_, h₁, h₂⟩
        exact ⟨Nat.dvd_gcd h₁ h₂, hg.ne'⟩
      · rintro ⟨h, _⟩
        have h₁ := dvd_trans h (Nat.gcd_dvd_left d e)
        exact ⟨hmem.mpr ⟨Nat.pos_of_dvd_of_pos h₁ (hmem.mp hd).1,
          (Nat.le_of_dvd (hmem.mp hd).1 h₁).trans (hmem.mp hd).2⟩,
          h₁, dvd_trans h (Nat.gcd_dvd_right d e)⟩
    rw [← Finset.sum_filter, hfil]
    exact_mod_cast Nat.sum_totient (Nat.gcd d e)
  let K (r d e : ℕ) : ℝ :=
    (if r ∣ d ∧ r ∣ e then (r.totient : ℝ) else 0) * (g d * g e)
  have hsquare (r : ℕ) :
      (∑ d ∈ D, ∑ e ∈ D, K r d e) =
        (r.totient : ℝ) * (∑ d ∈ D, if r ∣ d then g d else 0) ^ 2 := by
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    apply Finset.sum_congr rfl
    intro e he
    by_cases h₁ : r ∣ d <;> by_cases h₂ : r ∣ e <;> simp [K, h₁, h₂]
    exact Or.inl (mul_comm (g d) (g e))
  calc
    _ = ∑ d ∈ D, ∑ e ∈ D, ∑ r ∈ D, K r d e := by
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro e he
      simp only [K, ← Finset.sum_mul, hkernel d e hd]
      have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (hmem.mp hd).1.ne'
      have he' : (e : ℝ) ≠ 0 := by exact_mod_cast (hmem.mp he).1.ne'
      have hl : (Nat.lcm d e : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.lcm_pos (hmem.mp hd).1 (hmem.mp he).1).ne'
      have hprod : (Nat.gcd d e : ℝ) * (Nat.lcm d e : ℝ) = (d : ℝ) * (e : ℝ) := by
        exact_mod_cast Nat.gcd_mul_lcm d e
      apply (div_eq_iff hl).2
      calc
        _ = (g d * g e) * ((d : ℝ) * (e : ℝ)) := by
          dsimp only [g, u]
          field_simp [hd', he'] <;> ring
        _ = _ := by rw [← hprod]; ring
    _ = ∑ d ∈ D, ∑ r ∈ D, ∑ e ∈ D, K r d e := by
      apply Finset.sum_congr rfl
      intro d hd
      exact Finset.sum_comm
    _ = ∑ r ∈ D, ∑ d ∈ D, ∑ e ∈ D, K r d e := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [hsquare, hw r hr]



end Problem

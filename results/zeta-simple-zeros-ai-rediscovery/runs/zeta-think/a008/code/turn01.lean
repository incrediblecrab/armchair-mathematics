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

set_option maxHeartbeats 800000 in
theorem interval_divisor_square_error
    (A B : ℕ) (hAB : A ≤ B) (D : Finset ℕ)
    (hD : ∀ d ∈ D, 0 < d) (w : ℕ → ℝ) :
    |(∑ n ∈ Finset.Ioc A B, (∑ d ∈ D, if d ∣ n then w d else 0) ^ 2) -
      ((B : ℝ) - A) * (∑ d ∈ D, ∑ e ∈ D, w d * w e / (Nat.lcm d e : ℝ))| ≤
      (∑ d ∈ D, |w d|) ^ 2 := by
  classical
  let I := Finset.Ioc A B
  let C (q : ℕ) : ℝ := ((I.filter (fun n => q ∣ n)).card : ℝ)
  let H : ℝ := (B : ℝ) - A
  have hcard (q : ℕ) (hq : 0 < q) :
      (I.filter (fun n => q ∣ n)).card = B / q - A / q := by
    have himage :
        (Finset.Ioc (A / q) (B / q)).image (fun k => k * q) =
          I.filter (fun n => q ∣ n) := by
      ext n
      simp only [I, Finset.mem_image, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨k, ⟨ha, hb⟩, rfl⟩
        refine ⟨⟨?_, (Nat.le_div_iff_mul_le hq).mp hb⟩, ⟨k, Nat.mul_comm k q⟩⟩
        exact lt_of_not_ge (fun h => ha.not_ge ((Nat.le_div_iff_mul_le hq).mpr h))
      · rintro ⟨⟨ha, hb⟩, hdvd⟩
        refine ⟨n / q, ⟨?_, Nat.div_le_div_right hb⟩, Nat.div_mul_cancel hdvd⟩
        apply lt_of_not_ge
        intro h
        have hle := (Nat.le_div_iff_mul_le hq).mp h
        rw [Nat.div_mul_cancel hdvd] at hle
        exact ha.not_ge hle
    have hi : Function.Injective (fun k : ℕ => k * q) := by
      intro i j hij
      exact Nat.eq_of_mul_eq_mul_right hq hij
    rw [← himage, Finset.card_image_of_injective _ hi] <;> simp
  have hdisc (q : ℕ) (hq : 0 < q) : |C q - H / (q : ℝ)| ≤ 1 := by
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq
    have hrem (n : ℕ) :
        ((n % q : ℕ) : ℝ) + (q : ℝ) * ((n / q : ℕ) : ℝ) = n := by
      exact_mod_cast Nat.mod_add_div n q
    have heq : C q - H / (q : ℝ) =
        (((A % q : ℕ) : ℝ) - ((B % q : ℕ) : ℝ)) / (q : ℝ) := by
      dsimp only [C, H]
      rw [hcard q hq, Nat.cast_sub (Nat.div_le_div_right hAB)]
      field_simp [ne_of_gt hqr] <;> nlinarith only [hrem A, hrem B]
    have ha : ((A % q : ℕ) : ℝ) < q := by exact_mod_cast Nat.mod_lt A hq
    have hb : ((B % q : ℕ) : ℝ) < q := by exact_mod_cast Nat.mod_lt B hq
    have ha₀ : (0 : ℝ) ≤ (A % q : ℕ) := Nat.cast_nonneg _
    have hb₀ : (0 : ℝ) ≤ (B % q : ℕ) := Nat.cast_nonneg _
    rw [heq, abs_div, abs_of_pos hqr]
    apply (div_le_iff₀ hqr).2
    rw [one_mul, abs_le]
    constructor <;> linarith only [ha, hb, ha₀, hb₀]
  have hlcm (d e n : ℕ) : Nat.lcm d e ∣ n ↔ d ∣ n ∧ e ∣ n :=
    ⟨fun h => ⟨dvd_trans (Nat.dvd_lcm_left d e) h, dvd_trans (Nat.dvd_lcm_right d e) h⟩,
      fun h => Nat.lcm_dvd h.1 h.2⟩
  have hexpand :
      (∑ n ∈ I, (∑ d ∈ D, if d ∣ n then w d else 0) ^ 2) =
        ∑ d ∈ D, ∑ e ∈ D, w d * w e * C (Nat.lcm d e) := by
    calc
      _ = ∑ n ∈ I, ∑ d ∈ D, ∑ e ∈ D,
            if Nat.lcm d e ∣ n then w d * w e else 0 := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [pow_two, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro d hd
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e he
        by_cases hd' : d ∣ n <;> by_cases he' : e ∣ n <;> simp [hlcm, hd', he']
      _ = ∑ d ∈ D, ∑ n ∈ I, ∑ e ∈ D,
            if Nat.lcm d e ∣ n then w d * w e else 0 := Finset.sum_comm
      _ = ∑ d ∈ D, ∑ e ∈ D, ∑ n ∈ I,
            if Nat.lcm d e ∣ n then w d * w e else 0 := by
        apply Finset.sum_congr rfl
        intro d hd
        exact Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro d hd
        apply Finset.sum_congr rfl
        intro e he
        rw [← Finset.sum_filter]
        simp [C, nsmul_eq_mul, mul_comm]
  let err (d e : ℕ) : ℝ := w d * w e * (C (Nat.lcm d e) - H / (Nat.lcm d e : ℝ))
  have hid :
      (∑ d ∈ D, ∑ e ∈ D, w d * w e * C (Nat.lcm d e)) -
        H * (∑ d ∈ D, ∑ e ∈ D, w d * w e / (Nat.lcm d e : ℝ)) =
        ∑ d ∈ D, ∑ e ∈ D, err d e := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    apply Finset.sum_congr rfl
    intro e he
    dsimp only [err]
    ring
  change |(∑ n ∈ I, (∑ d ∈ D, if d ∣ n then w d else 0) ^ 2) -
    H * (∑ d ∈ D, ∑ e ∈ D, w d * w e / (Nat.lcm d e : ℝ))| ≤ _
  rw [hexpand, hid]
  calc
    |∑ d ∈ D, ∑ e ∈ D, err d e| ≤ ∑ d ∈ D, |∑ e ∈ D, err d e| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ D, ∑ e ∈ D, |w d| * |w e| := by
      apply Finset.sum_le_sum
      intro d hd
      calc
        _ ≤ ∑ e ∈ D, |err d e| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro e he
          have hp := hdisc (Nat.lcm d e) (Nat.lcm_pos (hD d hd) (hD e he))
          dsimp only [err]
          rw [abs_mul, abs_mul]
          simpa only [mul_one] using
            (mul_le_mul_of_nonneg_left hp (mul_nonneg (abs_nonneg (w d)) (abs_nonneg (w e))))
    _ = _ := by
      rw [pow_two, Finset.sum_mul]
      simp only [Finset.mul_sum]



end Problem

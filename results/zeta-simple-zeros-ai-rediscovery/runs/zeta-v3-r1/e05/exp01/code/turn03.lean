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

open Set MeasureTheory
open scoped Interval

theorem repeated_ibp_phase_bound {a b ω C : ℝ} (N : ℕ) (W : ℕ → ℝ → ℂ)
    (hd : ∀ j < N, ∀ x ∈ uIcc a b, HasDerivAt (W j) (W (j + 1) x) x)
    (hi : ∀ j < N, IntervalIntegrable (W (j + 1)) volume a b)
    (hz : ∀ j < N, W j a = 0 ∧ W j b = 0)
    (hC : ∀ x ∈ uIoc a b, ‖W N x‖ ≤ C) :
    |ω| ^ N * ‖∫ x in a..b, W 0 x * Complex.exp ((x : ℂ) * ((ω : ℂ) * Complex.I))‖
      ≤ C * |b - a| := by
  let c : ℂ := (ω : ℂ) * Complex.I
  let E : ℝ → ℂ := fun x => Complex.exp ((x : ℂ) * c)
  let J : ℕ → ℂ := fun j => ∫ x in a..b, W j x * E x
  have he (x : ℝ) : HasDerivAt E (E x * c) x := by
    have hx : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
      simpa using (hasDerivAt_id x).ofReal_comp
    simpa [E] using (hx.mul_const c).cexp
  have hc : ‖c‖ = |ω| := by simp [c, norm_mul, Real.norm_eq_abs]
  have hE (x : ℝ) : ‖E x‖ = 1 := by
    simp [E, c, Complex.norm_exp, Complex.mul_re]
  have hcont : Continuous E := continuous_iff_continuousAt.mpr fun x => (he x).continuousAt
  have hei : IntervalIntegrable (fun x => E x * c) volume a b :=
    (hcont.mul continuous_const).intervalIntegrable a b
  have step (j : ℕ) (hj : j < N) : |ω| * ‖J j‖ = ‖J (j + 1)‖ := by
    have H := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (v := E) (v' := fun x => E x * c) (hd j hj) (fun x _ => he x) (hi j hj) hei
    have hJ : J j * c = -(J (j + 1)) := by
      simpa only [J, (hz j hj).1, (hz j hj).2, zero_mul, sub_zero, zero_sub,
        ← mul_assoc, intervalIntegral.integral_mul_const] using H
    rw [← hc, mul_comm, ← norm_mul, hJ, norm_neg]
  have iterate (j : ℕ) (hj : j ≤ N) : |ω| ^ j * ‖J 0‖ = ‖J j‖ := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_assoc, ih (by omega), step j (by omega)]
  change |ω| ^ N * ‖J 0‖ ≤ C * |b - a|
  rw [iterate N le_rfl]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  change ‖W N x * E x‖ ≤ C
  rw [norm_mul, hE, mul_one]
  exact hC x hx



end Problem

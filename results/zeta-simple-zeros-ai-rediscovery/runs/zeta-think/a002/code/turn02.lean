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

set_option maxHeartbeats 2000000 in
open MeasureTheory intervalIntegral in
/-- Numerical margin for the linear-Q mollifier. This does not assert the
analytic estimate relating the integral to the count of simple zeros. -/
theorem linear_Q_mollifier_margin :
    let R : ℝ := 6 / 5
    let θ : ℝ := 571 / 1000
    let P := fun u : ℝ => (5*u + u^3) / 6
    let Q := fun v : ℝ => 1 - 41/40*v
    1 + (1 / θ) * (∫ v in (0 : ℝ)..1, Real.exp (2*R*v) *
        (∫ u in (0 : ℝ)..1, ((5 + 3*u^2)/6 * Q v +
          P u * (θ * (R * Q v - 41/40)))^2)) <
      Real.exp (R * (1 - 77/192)) := by
  dsimp only
  have inner (q d : ℝ) :
      (∫ u in (0 : ℝ)..1, ((5 + 3*u^2)/6 * q + (5*u + u^3)/6 * d)^2) =
        46/45*q^2 + q*d + 55/189*d^2 := by
    calc
      _ = ∫ u in (0 : ℝ)..1,
          25*q^2/36 + (50*q*d/36)*u^1 + ((30*q^2 + 25*d^2)/36)*u^2 +
          (40*q*d/36)*u^3 + ((9*q^2 + 10*d^2)/36)*u^4 +
          (6*q*d/36)*u^5 + (d^2/36)*u^6 := by
            apply intervalIntegral.integral_congr
            intro u _
            ring
      _ = _ := by
        simp (disch := (apply Continuous.intervalIntegrable <;> fun_prop)) only
          [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
           intervalIntegral.integral_const, integral_pow]
        <;> norm_num [smul_eq_mul] <;> ring
  have outer (A B C : ℝ) :
      (∫ v in (0 : ℝ)..1, Real.exp (12/5*v) *
        ((12/5*A)*v^2 + (12/5*B + 2*A)*v + (12/5*C + B))) =
        Real.exp (12/5) * (A+B+C) - C := by
    let F := fun v : ℝ => Real.exp (12/5*v) * ((A*v+B)*v+C)
    have hd (v : ℝ) : HasDerivAt F (Real.exp (12/5*v) *
        ((12/5*A)*v^2 + (12/5*B + 2*A)*v + (12/5*C + B))) v := by
      have h₁ := ((hasDerivAt_id v).const_mul (12/5 : ℝ)).exp
      have h₂ := ((((hasDerivAt_id v).const_mul A).add_const B).mul
        (hasDerivAt_id v)).add_const C
      convert h₁.mul h₂ using 1 <;> first
        | rfl
        | (funext x <;> dsimp [F, id, Pi.mul_apply] <;> ring)
        | (dsimp [F, id] <;> ring)
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := 1) (fun v _ => hd v)
      (by apply Continuous.intervalIntegrable; fun_prop)
    simpa [F] using hi
  simp_rw [inner]
  let q := fun v : ℝ => 1 - 41/40*v
  let d := fun v : ℝ => (571/1000) * (6/5*q v - 41/40)
  let f := fun v : ℝ => 46/45*(q v)^2 + q v*d v + 55/189*(d v)^2
  change 1 + (1 / ((571 : ℝ)/1000)) *
      (∫ v in (0 : ℝ)..1, Real.exp (2*(6/5)*v) * f v) <
    Real.exp (6/5 * (1 - 77/192))
  let a := (f 1 + f (-1))/2 - f 0
  let b := (f 1 - f (-1))/2
  let A := a / (12/5)
  let B := (b - 2*A) / (12/5)
  let C := (f 0 - B) / (12/5)
  have hval : (∫ v in (0 : ℝ)..1, Real.exp (2*(6/5)*v) * f v) =
      Real.exp (12/5) * (A+B+C) - C := by
    rw [← outer A B C, show (2*(6/5) : ℝ) = 12/5 by norm_num]
    apply intervalIntegral.integral_congr
    intro v _
    apply congrArg (fun z : ℝ => Real.exp (12/5*v) * z)
    dsimp [C, B, A, a, b, f, d, q]
    ring
  rw [hval]
  have hupper : Real.exp (12/5) < 110232/10000 := by
    by_contra! hn
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 110232/10000) hn 5
    have he : Real.exp (12/5) ^ 5 = Real.exp 1 ^ 12 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      norm_num
    rw [he] at h
    have he₁ : Real.exp 1 ≤ 2718282/1000000 := by linarith [Real.exp_one_lt_d9]
    have hh := h.trans (pow_le_pow_left₀ (Real.exp_pos 1).le he₁ 12)
    norm_num at hh
  calc
    1 + (1 / ((571 : ℝ)/1000)) * (Real.exp (12/5) * (A+B+C) - C) <
        (20517/10000 : ℝ) := by
      norm_num [C, B, A, a, b, f, d, q] <;> linarith only [hupper]
    _ < Real.exp (6/5 * (1 - 77/192)) := by
      rw [show (6/5 * (1 - 77/192) : ℝ) = 23/32 by norm_num]
      by_contra! hn
      have he₁ : (27182/10000 : ℝ) ≤ Real.exp 1 := by
        linarith [Real.exp_one_gt_d9]
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 27182/10000) he₁ 23
      have he : Real.exp 1 ^ 23 = Real.exp (23/32) ^ 32 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        norm_num
      rw [he] at h
      have hh := h.trans (pow_le_pow_left₀ (Real.exp_pos _).le hn 32)
      norm_num at hh



end Problem

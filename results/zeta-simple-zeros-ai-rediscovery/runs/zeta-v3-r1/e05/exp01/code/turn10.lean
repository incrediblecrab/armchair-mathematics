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

theorem gamma_shift_back_bound {w z : ℂ} {L A : ℝ} (M : ℕ)
    (hL : 0 ≤ L) (hA : 0 ≤ A)
    (hw : ∀ j < M, w + (j : ℂ) ≠ 0) (hz : ∀ j < M, z + (j : ℂ) ≠ 0)
    (hfac : ∀ j < M, ‖z + (j : ℂ)‖ ≤ L * ‖w + (j : ℂ)‖)
    (hend : ‖Complex.Gamma (w + (M : ℂ))‖ ≤ A * ‖Complex.Gamma (z + (M : ℂ))‖) :
    ‖Complex.Gamma w‖ ≤ L ^ M * A * ‖Complex.Gamma z‖ := by
  induction M generalizing A with
  | zero => simpa using hend
  | succ j ih =>
    have shift (s : ℂ) (hs : s + (j : ℂ) ≠ 0) :
        ‖Complex.Gamma (s + (j.succ : ℂ))‖ =
          ‖s + (j : ℂ)‖ * ‖Complex.Gamma (s + (j : ℂ))‖ := by
      rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ hs, norm_mul]
    have hw' := hw j (Nat.lt_succ_self j)
    rw [shift w hw', shift z (hz j (Nat.lt_succ_self j))] at hend
    have hnext : ‖Complex.Gamma (w + (j : ℂ))‖ ≤
        (L * A) * ‖Complex.Gamma (z + (j : ℂ))‖ := by
      by_contra! h
      have ht := mul_lt_mul_of_pos_left h (norm_pos_iff.mpr hw')
      have hf := mul_le_mul_of_nonneg_right (hfac j (Nat.lt_succ_self j))
        (mul_nonneg hA (norm_nonneg (Complex.Gamma (z + (j : ℂ)))))
      nlinarith only [ht, hf, hend]
    calc
      _ ≤ L ^ j * (L * A) * ‖Complex.Gamma z‖ :=
        ih (mul_nonneg hL hA) (fun i hi => hw i (by omega))
          (fun i hi => hz i (by omega)) (fun i hi => hfac i (by omega)) hnext
      _ = _ := by rw [pow_succ]; ring

theorem gamma_shift_forward_bound {s : ℂ} (hs : 0 < s.re) (d : ℕ) :
    ‖Complex.Gamma (s + (d : ℂ))‖ ≤
      (‖s‖ + (d : ℝ)) ^ d * ‖Complex.Gamma s‖ := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hn : s + (d : ℂ) ≠ 0 := by
      intro h
      have h' := congrArg Complex.re h
      simp at h'
      linarith [Nat.cast_nonneg (α := ℝ) d]
    rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ hn, norm_mul, Nat.cast_succ]
    have hnorm : ‖s + (d : ℂ)‖ ≤ ‖s‖ + (d : ℝ) := by
      simpa using norm_add_le s (d : ℂ)
    have hmono : (‖s‖ + (d : ℝ)) ^ d ≤ (‖s‖ + ((d : ℝ) + 1)) ^ d :=
      pow_le_pow_left₀ (by positivity) (by linarith) d
    calc
      _ ≤ (‖s‖ + ((d : ℝ) + 1)) *
          ((‖s‖ + ((d : ℝ) + 1)) ^ d * ‖Complex.Gamma s‖) :=
        mul_le_mul (hnorm.trans (by linarith))
          (ih.trans (mul_le_mul_of_nonneg_right hmono (norm_nonneg _)))
          (norm_nonneg _) (by positivity)
      _ = _ := by rw [pow_succ']; ring

theorem gamma_shift_factor_bound {z w : ℂ} {Y : ℝ} (hY : 0 < Y) (j : ℕ)
    (hw : Y ≤ ‖w + (j : ℂ)‖) :
    ‖z + (j : ℂ)‖ ≤ Real.exp (‖z - w‖ / Y) * ‖w + (j : ℂ)‖ := by
  have hnorm : ‖z + (j : ℂ)‖ ≤ ‖z - w‖ + ‖w + (j : ℂ)‖ := by
    simpa only [sub_add_add_cancel] using norm_add_le (z - w) (w + (j : ℂ))
  have hdiv : 0 ≤ ‖z - w‖ / Y := by positivity
  have hid : ‖z - w‖ / Y * Y = ‖z - w‖ := div_mul_cancel₀ _ hY.ne'
  calc
    _ ≤ (‖z - w‖ / Y + 1) * ‖w + (j : ℂ)‖ := by
      nlinarith only [hnorm, hid, mul_le_mul_of_nonneg_left hw hdiv]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (norm_nonneg _)



end Problem

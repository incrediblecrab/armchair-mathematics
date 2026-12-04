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

open MeasureTheory Set
open scoped Interval

private theorem unit_cpow_le {x : ℝ} (hx : x ∈ Icc 0 1)
    {s : ℂ} (hs : 0 ≤ s.re) : ‖(x : ℂ) ^ s‖ ≤ 1 := by
  rcases eq_or_lt_of_le hx.1 with h | h
  · subst x
    by_cases h0 : s = 0
    · simp [h0]
    · simp [Complex.zero_cpow h0]
  · rw [Complex.norm_cpow_eq_rpow_re_of_pos h]
    exact Real.rpow_le_one hx.1 hx.2 hs

private theorem gamma_beta_le {w v : ℂ} (hw : 1 ≤ w.re) (hv : 1 ≤ v.re) :
    ‖Complex.Gamma w‖ * ‖Complex.Gamma v‖ ≤ ‖Complex.Gamma (w + v)‖ := by
  have H : ‖Complex.betaIntegral w v‖ ≤ 1 := by
    unfold Complex.betaIntegral
    apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) ?_) (by norm_num)
    intro x hx
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    have hu := unit_cpow_le (show x ∈ Icc (0 : ℝ) 1 from ⟨hx.1.le, hx.2⟩)
      (s := w - 1) (by simpa using sub_nonneg.mpr hw)
    have ht := unit_cpow_le (show 1 - x ∈ Icc (0 : ℝ) 1 from
      ⟨sub_nonneg.mpr hx.2, by linarith [hx.1]⟩) (s := v - 1) (by simpa using sub_nonneg.mpr hv)
    push_cast at ht
    simpa only [one_mul, norm_mul, Complex.ofReal_sub, Complex.ofReal_one] using
      mul_le_mul hu ht (norm_nonneg _) zero_le_one
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by linarith) (by linarith),
    norm_div, norm_mul] at H
  have hn := Complex.Gamma_ne_zero_of_re_pos
    (show 0 < (w + v).re by rw [Complex.add_re]; linarith)
  simpa using (div_le_iff₀ (norm_pos_iff.mpr hn)).mp H

private theorem shift_back {w z : ℂ} {L A : ℝ} (M : ℕ)
    (hL : 0 ≤ L) (hA : 0 ≤ A)
    (hw : ∀ j < M, w + (j : ℂ) ≠ 0) (hz : ∀ j < M, z + (j : ℂ) ≠ 0)
    (hf : ∀ j < M, ‖z + (j : ℂ)‖ ≤ L * ‖w + (j : ℂ)‖)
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
      have hb := mul_le_mul_of_nonneg_right (hf j (Nat.lt_succ_self j))
        (mul_nonneg hA (norm_nonneg (Complex.Gamma (z + (j : ℂ)))))
      nlinarith only [ht, hb, hend]
    calc
      _ ≤ L ^ j * (L * A) * ‖Complex.Gamma z‖ :=
        ih (mul_nonneg hL hA) (fun i hi => hw i (by omega))
          (fun i hi => hz i (by omega)) (fun i hi => hf i (by omega)) hnext
      _ = _ := by rw [pow_succ]; ring

private theorem shift_forward {s : ℂ} (hs : 0 < s.re) (d : ℕ) :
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

theorem gamma_packet_bound {w z : ℂ} (M d : ℕ) {Y B : ℝ}
    (hY : 0 < Y) (hB : 0 ≤ B)
    (hz : ∀ j < M, z + (j : ℂ) ≠ 0) (hw : ∀ j < M, Y ≤ ‖w + (j : ℂ)‖)
    (hwM : 1 ≤ (w + (M : ℂ)).re) (hzM : 0 < (z + (M : ℂ)).re)
    (hgap : 1 ≤ (z + (d : ℂ) - w).re)
    (hrec : 1 ≤ B * ‖Complex.Gamma (z + (d : ℂ) - w)‖) :
    ‖Complex.Gamma w‖ ≤
      Real.exp (‖z - w‖ / Y) ^ M * (B * (‖z + (M : ℂ)‖ + (d : ℝ)) ^ d) *
        ‖Complex.Gamma z‖ := by
  apply shift_back M (Real.exp_pos _).le (by positivity)
    (fun j hj => norm_pos_iff.mp (hY.trans_le (hw j hj))) hz
  · intro j hj
    have hnorm : ‖z + (j : ℂ)‖ ≤ ‖z - w‖ + ‖w + (j : ℂ)‖ := by
      calc
        _ = ‖(z - w) + (w + (j : ℂ))‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    have hid := div_mul_cancel₀ ‖z - w‖ hY.ne'
    calc
      _ ≤ (‖z - w‖ / Y + 1) * ‖w + (j : ℂ)‖ := by
        nlinarith only [hnorm, hid, mul_le_mul_of_nonneg_left (hw j hj)
          (show 0 ≤ ‖z - w‖ / Y by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (norm_nonneg _)
  · have hb := gamma_beta_le hwM hgap
    rw [show w + (M : ℂ) + (z + (d : ℂ) - w) = (z + (M : ℂ)) + (d : ℂ) by abel] at hb
    have hg := mul_le_mul_of_nonneg_left (hb.trans (shift_forward hzM d)) hB
    have hr := mul_le_mul_of_nonneg_left hrec (norm_nonneg (Complex.Gamma (w + (M : ℂ))))
    nlinarith only [hg, hr]



end Problem

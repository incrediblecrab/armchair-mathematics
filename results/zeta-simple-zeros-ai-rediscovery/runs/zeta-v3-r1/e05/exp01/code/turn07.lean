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

private theorem gammaEuler_norm_sq (w : ℂ) (j : ℕ) :
    ‖w + (j : ℂ)‖ ^ 2 = (w.re + (j : ℝ)) ^ 2 + w.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [pow_two]

theorem gammaEuler_sector_denominator {w : ℂ} {Y : ℝ}
    (hY : 1 ≤ Y) (him : Y ≤ |w.im|) (hre : -Y ≤ w.re) (j : ℕ) :
    (Y + j) * (Y + j + 1) ≤ 10 * ‖w + (j : ℂ)‖ ^ 2 := by
  have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  have hY2 : Y ^ 2 ≤ w.im ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (by linarith : 0 ≤ Y) him 2
  have hu : 0 ≤ Y + (j : ℝ) := by linarith
  have hu2 : (Y + (j : ℝ)) ^ 2 ≤ (w.re + (j : ℝ) + 2 * Y) ^ 2 :=
    pow_le_pow_left₀ hu (by linarith) 2
  rw [gammaEuler_norm_sq]
  nlinarith only [hu2, hY2, sq_nonneg (2 * (w.re + (j : ℝ)) - Y),
    mul_nonneg hu (show 0 ≤ Y + (j : ℝ) - 1 by linarith)]

theorem gammaEuler_right_denominator {w : ℂ} (hre : 1 / 8 ≤ w.re) (j : ℕ) :
    (1 + (j : ℝ)) * (1 + j + 1) ≤ 128 * ‖w + (j : ℂ)‖ ^ 2 := by
  have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  have hu : 0 ≤ 1 + (j : ℝ) := by linarith
  have hu2 : (1 + (j : ℝ)) ^ 2 ≤ (8 * (w.re + (j : ℝ))) ^ 2 :=
    pow_le_pow_left₀ hu (by linarith) 2
  rw [gammaEuler_norm_sq]
  nlinarith only [hu2, mul_nonneg hu hj, sq_nonneg w.im]

theorem gamma_norm_le_of_euler_products {z w : ℂ} {C : ℝ}
    (hre : w.re = z.re)
    (hz : ∀ j : ℕ, z + (j : ℂ) ≠ 0) (hw : ∀ j : ℕ, w + (j : ℂ) ≠ 0)
    (hp : ∀ N : ℕ, (∏ j ∈ Finset.range N, ‖z + (j : ℂ)‖) ≤
      C * ∏ j ∈ Finset.range N, ‖w + (j : ℂ)‖) :
    ‖Complex.Gamma w‖ ≤ C * ‖Complex.Gamma z‖ := by
  apply le_of_tendsto_of_tendsto (Complex.GammaSeq_tendsto_Gamma w).norm
    ((Complex.GammaSeq_tendsto_Gamma z).norm.const_mul C)
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have he (s : ℂ) : ‖(n : ℂ) ^ s‖ = (n : ℝ) ^ s.re := by
    simpa using Complex.norm_cpow_eq_rpow_re_of_pos hn' s
  have hpow : ‖(n : ℂ) ^ w‖ = ‖(n : ℂ) ^ z‖ := by rw [he, he, hre]
  have pos (s : ℂ) (hs : ∀ j : ℕ, s + (j : ℂ) ≠ 0) :
      0 < ∏ j ∈ Finset.range (n + 1), ‖s + (j : ℂ)‖ :=
    Finset.prod_pos fun j _ => norm_pos_iff.mpr (hs j)
  change ‖(n : ℂ) ^ w * (n.factorial : ℂ) /
      (∏ j ∈ Finset.range (n + 1), (w + (j : ℂ)))‖ ≤
    C * ‖(n : ℂ) ^ z * (n.factorial : ℂ) /
      (∏ j ∈ Finset.range (n + 1), (z + (j : ℂ)))‖
  simp only [norm_div, norm_mul, norm_prod, hpow]
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (pos w hw) (pos z hz)).2
  calc
    _ ≤ (‖(n : ℂ) ^ z‖ * ‖(n.factorial : ℂ)‖) *
          (C * ∏ j ∈ Finset.range (n + 1), ‖w + (j : ℂ)‖) :=
      mul_le_mul_of_nonneg_left (hp (n + 1)) (by positivity)
    _ = _ := by ring

#check Real.geom_mean_le_arith_mean2_weighted
#check Real.inner_le_Lp_mul_Lq_of_nonneg
#check Real.mul_rpow
#check Real.rpow_add
#check Real.rpow_mul
#check Real.log_le_sub_one_of_pos
#check Real.log_rpow
#check Complex.GammaSeq_tendsto_Gamma
#check Complex.Gamma_mul_Gamma_one_sub
#check Real.continuous_rpow_const



end Problem

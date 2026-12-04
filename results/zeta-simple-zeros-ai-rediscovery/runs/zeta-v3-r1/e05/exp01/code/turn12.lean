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

theorem gamma_norm_le_at_real_part {s : ℂ} (hs : 0 < s.re) :
    ‖Complex.Gamma s‖ ≤ ‖Complex.Gamma (s.re : ℂ)‖ := by
  apply le_of_tendsto_of_tendsto (Complex.GammaSeq_tendsto_Gamma s).norm
    (Complex.GammaSeq_tendsto_Gamma (s.re : ℂ)).norm
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have he (v : ℂ) : ‖(n : ℂ) ^ v‖ = (n : ℝ) ^ v.re := by
    simpa using Complex.norm_cpow_eq_rpow_re_of_pos hn' v
  have hfac (j : ℕ) : ‖(s.re : ℂ) + (j : ℂ)‖ ≤ ‖s + (j : ℂ)‖ := by
    have hid : (s.re : ℂ) + (j : ℂ) = (((s + (j : ℂ)).re : ℝ) : ℂ) := by simp
    rw [hid, Complex.norm_real, Real.norm_eq_abs]
    exact Complex.abs_re_le_norm _
  have hpos (j : ℕ) : 0 < ‖(s.re : ℂ) + (j : ℂ)‖ := by
    apply norm_pos_iff.mpr
    intro h
    have hr := congrArg Complex.re h
    simp at hr
    linarith [Nat.cast_nonneg (α := ℝ) j]
  change ‖(n : ℂ) ^ s * (n.factorial : ℂ) /
      (∏ j ∈ Finset.range (n + 1), (s + (j : ℂ)))‖ ≤
    ‖(n : ℂ) ^ (s.re : ℂ) * (n.factorial : ℂ) /
      (∏ j ∈ Finset.range (n + 1), ((s.re : ℂ) + (j : ℂ)))‖
  simp only [norm_div, norm_mul, norm_prod, he, Complex.ofReal_re]
  exact div_le_div_of_nonneg_left (by positivity)
    (Finset.prod_pos fun j _ => hpos j)
    (Finset.prod_le_prod (fun j _ => (hpos j).le) (fun j _ => hfac j))

theorem gamma_uniform_right_strip_upper :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 1 ≤ s.re → s.re ≤ 5 → ‖Complex.Gamma s‖ ≤ C := by
  have hc : ContinuousOn (fun x : ℝ => ‖Complex.Gamma (x : ℂ)‖) (Set.Icc 1 5) := by
    intro x hx
    have hd := Complex.differentiableAt_Gamma (x : ℂ) (by
      intro m h
      have hr := congrArg Complex.re h
      simp at hr
      linarith [hx.1, Nat.cast_nonneg (α := ℝ) m])
    exact (hd.continuousAt.comp Complex.continuous_ofReal.continuousAt).norm.continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hc
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro s h₁ h₂
  exact (gamma_norm_le_at_real_part (by linarith)).trans
    ((hC ⟨s.re, ⟨h₁, h₂⟩, rfl⟩).trans (le_max_left _ _))

#check Complex.sin_eq_zero_iff
#check Complex.sin_eq_exp_sub
#check Complex.sin_eq
#check Complex.sin_im
#check Complex.sin_re
#check Complex.sin
#check Complex.norm_le_abs_re_add_abs_im
#check Complex.norm_ofReal
#check Complex.ofReal_sin
#check Real.abs_sin_le_one
#check Real.abs_cos_le_one
#check Real.cosh_eq
#check Real.sinh_eq
#check IsCompact.inter_right
#check Metric.isCompact_closedBall



end Problem

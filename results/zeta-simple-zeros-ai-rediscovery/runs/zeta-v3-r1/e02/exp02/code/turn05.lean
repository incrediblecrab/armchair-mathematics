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

theorem answer (κ : ℝ) (hκ : κ = 0) : SimpleCriticalLowerDensityAtLeast κ :=
  density_of_nonpos (le_of_eq hκ)

theorem weight_sum_sq_le_support {ι : Type*} (F : Finset ι) (w : ι → ℝ) :
    (∑ i ∈ F, w i) ^ 2 ≤
      ((F.filter (fun i => w i ≠ 0)).card : ℝ) * ∑ i ∈ F, w i ^ 2 := by
  classical
  let G := F.filter (fun i => w i ≠ 0)
  have restrict_sum (p : ℕ) (hp : p ≠ 0) :
      (∑ i ∈ G, w i ^ p) = ∑ i ∈ F, w i ^ p := by
    rw [show G = F.filter (fun i => w i ≠ 0) from rfl, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : w i = 0 <;> simp [hi, hp]
  have h₁ : (∑ i ∈ G, w i) = ∑ i ∈ F, w i := by
    simpa using restrict_sum 1 one_ne_zero
  have h₂ := restrict_sum 2 (by decide)
  have cs := Finset.sum_mul_sq_le_sq_mul_sq G (fun _ => (1 : ℝ)) w
  simpa [h₁, h₂] using cs

theorem zeta_order_one_of_deriv_ne_zero {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hd : deriv riemannZeta ρ ≠ 0) : analyticOrderAt riemannZeta ρ = 1 := by
  have hρ : ρ ≠ 1 := by
    intro he
    simpa [he] using hz.2.2
  have hA : AnalyticAt ℂ riemannZeta ρ :=
    differentiableOn_riemannZeta.analyticAt (isOpen_compl_singleton.mem_nhds hρ)
  exact hA.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz.1 hd

theorem simpleSet_finite_of_zeroCount_ne_zero {T : ℝ} (hN : zeroCount T ≠ 0) :
    {ρ : ℂ | IsNontrivialZero ρ ∧ ρ.re = 1 / 2 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧
      analyticOrderAt riemannZeta ρ = 1}.Finite := by
  classical
  let f := (nontrivialZerosUpTo T).indicator zetaZeroOrder
  have hf : (Function.support f).Finite := by
    by_contra hinf
    apply hN
    simpa only [zeroCount, finsum_mem_def, f] using
      finsum_of_infinite_support (show (Function.support f).Infinite from hinf)
  apply hf.subset
  intro ρ hρ
  rcases hρ with ⟨hz, _, hi, ht, h1⟩
  have hmem : ρ ∈ nontrivialZerosUpTo T := ⟨hz, hi, ht⟩
  change (nontrivialZerosUpTo T).indicator zetaZeroOrder ρ ≠ 0
  simp [Set.indicator_of_mem hmem, zetaZeroOrder, h1]

noncomputable def mollifiedDerivWeight (M : ℂ → ℂ) (ρ : ℂ) : ℝ :=
  (M ρ * deriv riemannZeta ρ).re

theorem deriv_weight_support_card_le (T : ℝ) (F : Finset ℂ) (M : ℂ → ℂ)
    (hF : ∀ ρ ∈ F, ρ ∈ nontrivialZerosUpTo T ∧ ρ.re = 1 / 2)
    (hN : zeroCount T ≠ 0) :
    (F.filter (fun ρ => mollifiedDerivWeight M ρ ≠ 0)).card ≤ simpleCriticalZeroCount T := by
  classical
  let G := F.filter (fun ρ => mollifiedDerivWeight M ρ ≠ 0)
  have hsub : (↑G : Set ℂ) ⊆
      {ρ : ℂ | IsNontrivialZero ρ ∧ ρ.re = 1 / 2 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧
        analyticOrderAt riemannZeta ρ = 1} := by
    intro ρ hρ
    rcases Finset.mem_filter.mp (show ρ ∈ G from hρ) with ⟨hin, hw⟩
    rcases hF ρ hin with ⟨⟨hz, him, ht⟩, hline⟩
    have hd : deriv riemannZeta ρ ≠ 0 := by
      intro he
      exact hw (by simp [mollifiedDerivWeight, he])
    exact ⟨hz, hline, him, ht, zeta_order_one_of_deriv_ne_zero hz hd⟩
  have coecard (s : Finset ℂ) : (s : Set ℂ).ncard = s.card := by simp
  calc
    G.card = (G : Set ℂ).ncard := (coecard G).symm
    _ ≤ simpleCriticalZeroCount T :=
      Set.ncard_le_ncard hsub (simpleSet_finite_of_zeroCount_ne_zero hN)

theorem moment_count_linear_bound {a b n s x q : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hn : 0 ≤ n) (hs : 0 ≤ s) (hfirst : a * n ≤ x)
    (hsecond : q ≤ b * n) (hcs : x ^ 2 ≤ s * q) :
    a ^ 2 / b * n ≤ s := by
  rcases hn.eq_or_lt with rfl | hn'
  · simpa using hs
  have hh : (a * n) ^ 2 ≤ s * (b * n) :=
    (pow_le_pow_left₀ (mul_nonneg ha.le hn) hfirst 2).trans
      (hcs.trans (mul_le_mul_of_nonneg_left hsecond hs))
  have hh' : (a ^ 2 * n) * n ≤ (s * b) * n := by
    nlinarith only [hh]
  rw [div_mul_eq_mul_div, div_le_iff₀ hb]
  exact le_of_mul_le_mul_right hh' hn'

theorem simple_density_of_deriv_moments
    (F : ℝ → Finset ℂ) (M : ℝ → ℂ → ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hzeros : ∀ᶠ T : ℝ in Filter.atTop,
      ∀ ρ ∈ F T, ρ ∈ nontrivialZerosUpTo T ∧ ρ.re = 1 / 2)
    (hfirst : ∀ᶠ T : ℝ in Filter.atTop,
      a * (zeroCount T : ℝ) ≤ ∑ ρ ∈ F T, mollifiedDerivWeight (M T) ρ)
    (hsecond : ∀ᶠ T : ℝ in Filter.atTop,
      (∑ ρ ∈ F T, (mollifiedDerivWeight (M T) ρ) ^ 2) ≤ b * (zeroCount T : ℝ)) :
    SimpleCriticalLowerDensityAtLeast (a ^ 2 / b) := by
  classical
  intro ε hε
  filter_upwards [hzeros, hfirst, hsecond] with T hF h₁ h₂
  have hn : (0 : ℝ) ≤ zeroCount T := Nat.cast_nonneg _
  have hs : (0 : ℝ) ≤ simpleCriticalZeroCount T := Nat.cast_nonneg _
  by_cases hN : zeroCount T = 0
  · simpa only [hN, Nat.cast_zero, mul_zero] using hs
  have hc_nat := deriv_weight_support_card_le T (F T) (M T) hF hN
  have hc : (((F T).filter (fun ρ => mollifiedDerivWeight (M T) ρ ≠ 0)).card : ℝ) ≤
      (simpleCriticalZeroCount T : ℝ) := by exact_mod_cast hc_nat
  have hq : 0 ≤ ∑ ρ ∈ F T, (mollifiedDerivWeight (M T) ρ) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs := (weight_sum_sq_le_support (F T) (mollifiedDerivWeight (M T))).trans
    (mul_le_mul_of_nonneg_right hc hq)
  exact (mul_le_mul_of_nonneg_right (sub_le_self _ hε.le) hn).trans
    (moment_count_linear_bound ha hb hn hs h₁ h₂ hcs)

theorem simple_density_of_asymptotic_deriv_moments
    (F : ℝ → Finset ℂ) (M : ℝ → ℂ → ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hzeros : ∀ᶠ T : ℝ in Filter.atTop,
      ∀ ρ ∈ F T, ρ ∈ nontrivialZerosUpTo T ∧ ρ.re = 1 / 2)
    (hfirst : ∀ δ > (0 : ℝ), ∀ᶠ T : ℝ in Filter.atTop,
      (a - δ) * (zeroCount T : ℝ) ≤ ∑ ρ ∈ F T, mollifiedDerivWeight (M T) ρ)
    (hsecond : ∀ δ > (0 : ℝ), ∀ᶠ T : ℝ in Filter.atTop,
      (∑ ρ ∈ F T, (mollifiedDerivWeight (M T) ρ) ^ 2) ≤ (b + δ) * (zeroCount T : ℝ)) :
    SimpleCriticalLowerDensityAtLeast (a ^ 2 / b) := by
  intro ε hε
  let g : ℝ → ℝ := fun d => (a - d) ^ 2 / (b + d)
  have hcont : ContinuousAt g 0 := by
    dsimp only [g]
    fun_prop (disch := simp [hb.ne'])
  obtain ⟨r, hr, hball⟩ := (Metric.continuousAt_iff.mp hcont) (ε / 2) (half_pos hε)
  let d := min (r / 2) (a / 2)
  have hd : 0 < d := lt_min (half_pos hr) (half_pos ha)
  have hdr : d < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
  have hda : d < a := lt_of_le_of_lt (min_le_right _ _) (half_lt_self ha)
  have hdist : dist (g d) (g 0) < ε / 2 := by
    apply hball
    simpa [Real.dist_eq, abs_of_pos hd] using hdr
  rw [Real.dist_eq, abs_lt] at hdist
  have hclose : -(ε / 2) < (a - d) ^ 2 / (b + d) - a ^ 2 / b := by
    simpa [g] using hdist.1
  have hden := simple_density_of_deriv_moments F M (sub_pos.mpr hda) (add_pos hb hd)
    hzeros (hfirst d hd) (hsecond d hd)
  filter_upwards [hden (ε / 2) (half_pos hε)] with T hT
  have hcoef : a ^ 2 / b - ε ≤ (a - d) ^ 2 / (b + d) - ε / 2 := by
    linarith only [hclose]
  exact (mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg (zeroCount T))).trans hT


#check @answer
#print axioms answer

end Problem

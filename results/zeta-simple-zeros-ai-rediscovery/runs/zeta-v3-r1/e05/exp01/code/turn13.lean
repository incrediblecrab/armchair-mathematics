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

private theorem gamma_realPart_product (s : ℂ) (hs : 1 ≤ s.re) (N : ℕ) :
    (∏ j ∈ Finset.range N, ‖s + (j : ℂ)‖) ≤
      Real.exp (s.im ^ 2 * (1 - 1 / (1 + (N : ℝ)))) *
        ∏ j ∈ Finset.range N, ‖(s.re : ℂ) + (j : ℂ)‖ := by
  have factor (j : ℕ) : ‖s + (j : ℂ)‖ ≤
      Real.exp (s.im ^ 2 * (1 / (1 + (j : ℝ)) - 1 / (1 + (j : ℝ) + 1))) *
        ‖(s.re : ℂ) + (j : ℂ)‖ := by
    let u : ℝ := 1 + j
    let a : ℝ := s.re + j
    have hu : 1 ≤ u := by dsimp [u]; linarith [Nat.cast_nonneg (α := ℝ) j]
    have ha : u ≤ a := by dsimp [u, a]; linarith
    have hu0 : 0 < u := by linarith
    have hu1 : 0 < u + 1 := by linarith
    have hnorm : ‖(s.re : ℂ) + (j : ℂ)‖ = a := by
      rw [show (s.re : ℂ) + (j : ℂ) = ((a : ℝ) : ℂ) by simp [a],
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    have hsquare : ‖s + (j : ℂ)‖ ^ 2 = a ^ 2 + s.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [a, pow_two]
    let p : ℝ := s.im ^ 2 / (u * (u + 1))
    have hp : 0 ≤ p := by dsimp [p]; positivity
    have hid : p * (u * (u + 1)) = s.im ^ 2 :=
      div_mul_cancel₀ _ (mul_pos hu0 hu1).ne'
    have hden : u * (u + 1) ≤ 2 * a ^ 2 := by
      nlinarith only [pow_le_pow_left₀ hu0.le ha 2, mul_nonneg hu0.le (sub_nonneg.mpr hu)]
    have hp' : s.im ^ 2 * (1 / u - 1 / (u + 1)) = p := by
      dsimp [p]
      field_simp [hu0.ne', hu1.ne']; ring
    change ‖s + (j : ℂ)‖ ≤ Real.exp (s.im ^ 2 * (1 / u - 1 / (u + 1))) * _
    rw [hp', hnorm]
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (by linarith))).mp
    calc
      _ ≤ ((p + p) + 1) * a ^ 2 := by
        nlinarith only [hsquare, hid, mul_le_mul_of_nonneg_left hden hp]
      _ ≤ Real.exp (p + p) * a ^ 2 :=
        mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (sq_nonneg _)
      _ = _ := by rw [Real.exp_add]; ring
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    calc
      _ ≤ _ := mul_le_mul ih (factor n) (norm_nonneg _)
        (mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => norm_nonneg _))
      _ = _ := by
        rw [mul_mul_mul_comm, ← Real.exp_add, Nat.cast_succ, ← add_assoc (1 : ℝ) (n : ℝ) 1]
        congr 2
        ring

private theorem gamma_realPart_lower (s : ℂ) (hs : 1 ≤ s.re) :
    ‖Complex.Gamma (s.re : ℂ)‖ ≤ Real.exp (s.im ^ 2) * ‖Complex.Gamma s‖ := by
  apply le_of_tendsto_of_tendsto (Complex.GammaSeq_tendsto_Gamma (s.re : ℂ)).norm
    ((Complex.GammaSeq_tendsto_Gamma s).norm.const_mul _)
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have he (v : ℂ) : ‖(n : ℂ) ^ v‖ = (n : ℝ) ^ v.re := by
    simpa using Complex.norm_cpow_eq_rpow_re_of_pos hn' v
  have pos (v : ℂ) (hv : 0 < v.re) :
      0 < ∏ j ∈ Finset.range (n + 1), ‖v + (j : ℂ)‖ := by
    apply Finset.prod_pos
    intro j _
    apply norm_pos_iff.mpr
    intro h
    have hr := congrArg Complex.re h
    simp at hr
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hp := gamma_realPart_product s hs (n + 1)
  have hex : Real.exp (s.im ^ 2 * (1 - 1 / (1 + ((n + 1 : ℕ) : ℝ)))) ≤
      Real.exp (s.im ^ 2) := by
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ s.im ^ 2 * 1 := mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (sq_nonneg _)
      _ = _ := mul_one _
  have hb := hp.trans (mul_le_mul_of_nonneg_right hex
    (Finset.prod_nonneg fun j (_ : j ∈ Finset.range (n + 1)) => norm_nonneg ((s.re : ℂ) + j)))
  change ‖(n : ℂ) ^ (s.re : ℂ) * (n.factorial : ℂ) /
      (∏ j ∈ Finset.range (n + 1), ((s.re : ℂ) + j))‖ ≤
    Real.exp (s.im ^ 2) * ‖(n : ℂ) ^ s * (n.factorial : ℂ) /
      (∏ j ∈ Finset.range (n + 1), (s + j))‖
  simp only [norm_div, norm_mul, norm_prod, he, Complex.ofReal_re]
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (pos _ (by simpa using (show 0 < s.re by linarith)))
    (pos _ (by linarith))).2
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hb
      (show 0 ≤ (n : ℝ) ^ s.re * ‖(n.factorial : ℂ)‖ by positivity)
    _ = _ := by ring

theorem gamma_reciprocal_strip (A : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ s : ℂ, 1 ≤ s.re → s.re ≤ A →
      1 ≤ (C * Real.exp (s.im ^ 2)) * ‖Complex.Gamma s‖ := by
  have hc : ContinuousOn (fun x : ℝ => (‖Complex.Gamma (x : ℂ)‖)⁻¹) (Set.Icc 1 A) := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hd := Complex.differentiableAt_Gamma (x : ℂ) (by
      intro m h
      have hr := congrArg Complex.re h
      simp at hr
      linarith [Nat.cast_nonneg (α := ℝ) m])
    exact ((hd.continuousAt.comp Complex.continuous_ofReal.continuousAt).norm.inv₀
      (norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simpa using hx0)))).continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hc
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro s h₁ h₂
  have hn : 0 < ‖Complex.Gamma (s.re : ℂ)‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
  have hb : (‖Complex.Gamma (s.re : ℂ)‖)⁻¹ ≤ max C 0 :=
    (hC ⟨s.re, ⟨h₁, h₂⟩, rfl⟩).trans (le_max_left _ _)
  calc
    1 ≤ max C 0 * ‖Complex.Gamma (s.re : ℂ)‖ := by
      simpa only [inv_mul_cancel₀ hn.ne'] using mul_le_mul_of_nonneg_right hb hn.le
    _ ≤ max C 0 * (Real.exp (s.im ^ 2) * ‖Complex.Gamma s‖) :=
      mul_le_mul_of_nonneg_left (gamma_realPart_lower s h₁) (le_max_right _ _)
    _ = _ := by ring



end Problem

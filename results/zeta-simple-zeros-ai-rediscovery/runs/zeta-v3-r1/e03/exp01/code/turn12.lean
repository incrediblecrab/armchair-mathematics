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

noncomputable def rectArgFlux (F : ℂ → ℂ) (l r b t : ℝ) : ℝ :=
  ((∫ x in l..r, (F ((x : ℂ) + (b : ℂ) * Complex.I)).im) -
   (∫ x in l..r, (F ((x : ℂ) + (t : ℂ) * Complex.I)).im)) +
  ((∫ y in b..t, (F ((r : ℂ) + (y : ℂ) * Complex.I)).re) -
   (∫ y in b..t, (F ((l : ℂ) + (y : ℂ) * Complex.I)).re))

theorem rect_kernel_integral (a b c d : ℝ) (hd : d ≠ 0) :
    (∫ x in a..b, d / ((x - c)^2 + d^2)) =
      Real.arctan ((b - c) / d) - Real.arctan ((a - c) / d) := by
  have hn (x : ℝ) : (x - c)^2 + d^2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hd)).ne'
  have H (x : ℝ) : HasDerivAt (fun y : ℝ => Real.arctan ((y - c) / d))
      (d / ((x - c)^2 + d^2)) x := by
    have h := (Real.hasDerivAt_arctan ((x - c) / d)).comp x
      (((hasDerivAt_id x).sub_const c).div_const d)
    change HasDerivAt (fun y : ℝ => Real.arctan ((y - c) / d))
      (1 / (1 + ((x - c) / d)^2) * (1 / d)) x at h
    have he : 1 + ((x - c) / d)^2 = ((x - c)^2 + d^2) / d^2 := by
      rw [div_pow]
      field_simp [hd]
      <;> ring
    rw [he, div_div_eq_mul_div] at h
    convert h using 1
    field_simp [hd, hn x] <;> ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => H x)
    ((continuous_const.div (by fun_prop) hn).intervalIntegrable _ _)

theorem rect_pole_flux {l r b t : ℝ} {p : ℂ}
    (hl : l < p.re) (hr : p.re < r) (hb : b < p.im) (ht : p.im < t) :
    rectArgFlux (fun z => (z - p)⁻¹) l r b t = 2 * Real.pi := by
  have hh (x y : ℝ) :
      (((x : ℂ) + (y : ℂ) * Complex.I - p)⁻¹).im =
        (p.im - y) / ((x - p.re)^2 + (p.im - y)^2) := by
    simp [Complex.inv_im, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    ring_nf
  have hv (x y : ℝ) :
      (((x : ℂ) + (y : ℂ) * Complex.I - p)⁻¹).re =
        (x - p.re) / ((y - p.im)^2 + (x - p.re)^2) := by
    simp [Complex.inv_re, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    ring_nf
  simp only [rectArgFlux, hh, hv]
  rw [rect_kernel_integral _ _ _ _ (sub_ne_zero.mpr hb.ne'),
      rect_kernel_integral _ _ _ _ (sub_ne_zero.mpr ht.ne),
      rect_kernel_integral _ _ _ _ (sub_ne_zero.mpr hr.ne'),
      rect_kernel_integral _ _ _ _ (sub_ne_zero.mpr hl.ne)]
  have corner {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
      Real.arctan (a / d) + Real.arctan (d / a) = Real.pi / 2 := by
    have h := Real.arctan_inv_of_pos (div_pos ha hd)
    rw [inv_div] at h
    linarith
  rw [show l - p.re = -(p.re - l) by ring,
      show b - p.im = -(p.im - b) by ring,
      show p.im - t = -(t - p.im) by ring]
  simp only [neg_div, div_neg, neg_neg, Real.arctan_neg]
  linarith [corner (sub_pos.mpr hl) (sub_pos.mpr hb),
    corner (sub_pos.mpr hr) (sub_pos.mpr hb),
    corner (sub_pos.mpr hl) (sub_pos.mpr ht),
    corner (sub_pos.mpr hr) (sub_pos.mpr ht)]



end Problem

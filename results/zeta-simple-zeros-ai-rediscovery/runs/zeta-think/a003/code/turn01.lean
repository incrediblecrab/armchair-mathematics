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

open scoped Topology

/-- On the critical line, a nonzero imaginary-axis crossing of the completed
Levinson auxiliary function detects a zero with nonvanishing derivative. -/
theorem levinson_regular_crossing_iff
    {s : ℂ} (hs : s.re = 1 / 2) {A : ℂ → ℂ}
    (hA : DifferentiableAt ℂ A s) (hA0 : A s ≠ 0)
    (hreal : ∀ᶠ u : ℝ in 𝓝 0,
      (A (s + (u : ℂ) * I) * riemannZeta (s + (u : ℂ) * I)).im = 0)
    {c : ℝ} (hc : c ≠ 0) (hcoef : 1 - c * (deriv A s / A s).re ≠ 0) :
    ((A s * (riemannZeta s + (c : ℂ) * deriv riemannZeta s)).re = 0 ∧
      riemannZeta s + (c : ℂ) * deriv riemannZeta s ≠ 0) ↔
      IsNontrivialZero s ∧ deriv riemannZeta s ≠ 0 := by
  have hs1 : s ≠ 1 := by
    intro he
    rw [he] at hs
    norm_num at hs
  have hz : DifferentiableAt ℂ riemannZeta s := by
    first
    | exact differentiableAt_riemannZeta hs1
    | exact differentiableAt_riemannZeta s hs1
    | fun_prop (disch := assumption)
  let d := deriv A s * riemannZeta s + A s * deriv riemannZeta s
  have hp : HasDerivAt (fun z => A z * riemannZeta z) d s := by
    convert hA.hasDerivAt.mul hz.hasDerivAt using 1 <;> dsimp [d] <;> ring
  have hl : HasDerivAt (fun w : ℂ => s + w * I) I 0 := by
    simpa [id] using (((hasDerivAt_id (0 : ℂ)).mul_const I).const_add s)
  have hp' : HasDerivAt (fun z => A z * riemannZeta z) d (s + (0 : ℂ) * I) := by
    simpa only [zero_mul, add_zero] using hp
  have hd : HasDerivAt
      (fun w : ℂ => A (s + w * I) * riemannZeta (s + w * I)) (d * I) 0 := by
    convert hp'.comp (0 : ℂ) hl using 1 <;> ring
  have hi : HasDerivAt
      (fun u : ℝ => (A (s + (u : ℂ) * I) * riemannZeta (s + (u : ℂ) * I)).im)
      (d * I).im 0 := by
    first
    | exact hd.comp_ofReal.im
    | exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd.comp_ofReal
    | simpa [Complex.mul_re] using (hd.const_mul (-I)).real_of_complex
  have hi0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) (d * I).im 0 :=
    hi.congr_of_eventuallyEq hreal.symm
  have hdre : d.re = 0 := by
    simpa [Complex.mul_im] using hi0.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have him : (A s * riemannZeta s).im = 0 := by
    simpa using hreal.self_of_nhds
  have hratio : deriv A s * riemannZeta s =
      (deriv A s / A s) * (A s * riemannZeta s) := by
    field_simp [hA0] <;> ring
  have hrel : (deriv A s / A s).re * (A s * riemannZeta s).re +
      (A s * deriv riemannZeta s).re = 0 := by
    simpa only [d, hratio, Complex.add_re,
      Complex.mul_re (deriv A s / A s) (A s * riemannZeta s), him,
      mul_zero, sub_zero] using hdre
  have haux : (A s * (riemannZeta s + (c : ℂ) * deriv riemannZeta s)).re =
      (1 - c * (deriv A s / A s).re) * (A s * riemannZeta s).re := by
    rw [mul_add, show A s * ((c : ℂ) * deriv riemannZeta s) =
      (c : ℂ) * (A s * deriv riemannZeta s) by ring, Complex.add_re,
      Complex.mul_re (c : ℂ) (A s * deriv riemannZeta s)]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    linear_combination c * hrel
  constructor
  · rintro ⟨hr, hv⟩
    rw [haux] at hr
    have hr' := (mul_eq_zero.mp hr).resolve_left hcoef
    have hprod : A s * riemannZeta s = 0 :=
      Complex.ext (by simpa using hr') (by simpa using him)
    have hzero := (mul_eq_zero.mp hprod).resolve_left hA0
    refine ⟨⟨hzero, by rw [hs]; norm_num, by rw [hs]; norm_num⟩, ?_⟩
    intro hder
    exact hv (by simp [hzero, hder])
  · rintro ⟨⟨hzero, _, _⟩, hder⟩
    refine ⟨by simp [haux, hzero], ?_⟩
    rw [hzero, zero_add]
    exact mul_ne_zero (by exact_mod_cast hc) hder



end Problem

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

-- from e06/library/l00
theorem tenth_density_of_ordinate_energy (E : ℝ → ℝ)
    (hcollision : ∀ᶠ T in Filter.atTop,
      2 * (zeroCount T : ℝ) ≤ simpleCriticalZeroCount T + E T)
    (henergy : ∀ᶠ T in Filter.atTop, E T ≤ 19 / 10 * (zeroCount T : ℝ)) :
    SimpleCriticalLowerDensityAtLeast (1 / 10) := by
  intro ε hε
  filter_upwards [hcollision, henergy] with T hc he
  have hN : 0 ≤ (zeroCount T : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_nonneg hε.le hN]

namespace LaplaceCutoff

open Filter MeasureTheory
open scoped Topology

theorem summable_minorant {ι : Type*} (w : ι → ℝ) (mark cut : ι → Prop)
    [DecidablePred mark] [DecidablePred cut]
    (hw : ∀ i, 0 ≤ w i) (hw₁ : ∀ i, w i ≤ 1)
    (htail : ∀ i, ¬cut i → 32 * w i ≤ 1) (hs : Summable w)
    (hc : Summable (fun i => if mark i ∧ cut i then (1 : ℝ) else 0)) :
    32 * (∑' i, if mark i then (w i)^2 else 0) ≤
      (∑' i, w i) + 31 * (∑' i, if mark i ∧ cut i then (1 : ℝ) else 0) := by
  let f := fun i => if mark i then (w i)^2 else 0
  let c := fun i => if mark i ∧ cut i then (1 : ℝ) else 0
  have hf : Summable f := Summable.of_nonneg_of_le
    (fun i => by dsimp [f]; split_ifs <;> positivity)
    (fun i => by
      by_cases hm : mark i
      · simp only [f, if_pos hm]
        nlinarith [mul_nonneg (hw i) (sub_nonneg.mpr (hw₁ i))]
      · simpa [f, hm] using hw i) hs
  have hpt (i : ι) : 32 * f i ≤ w i + 31 * c i := by
    by_cases hm : mark i
    · by_cases hi : cut i
      · simp only [f, c, if_pos hm, if_pos (And.intro hm hi)]
        nlinarith [mul_nonneg (sub_nonneg.mpr (hw₁ i))
          (show 0 ≤ 32 * w i + 31 by linarith [hw i])]
      · simp [f, c, hm, hi]
        nlinarith [mul_nonneg (sub_nonneg.mpr (htail i hi)) (hw i)]
    · simpa [f, c, hm] using hw i
  have hc' : Summable c := hc
  have h := (hf.mul_left 32).tsum_le_tsum hpt (hs.add (hc'.mul_left 31))
  change 32 * (∑' i, f i) ≤ (∑' i, w i) + 31 * ∑' i, c i
  simpa only [hs.tsum_add (hc'.mul_left 31), tsum_mul_left] using h

theorem count_dilate_limit (N : ℝ → ℝ) {A x : ℝ} (hA : 0 < A) (hx : 0 < x)
    (hN : Tendsto (fun T => N T / (A * T * Real.log T)) atTop (𝓝 1)) :
    Tendsto (fun T => N (T*x) / (A*T*Real.log T)) atTop (𝓝 x) := by
  have hdil : Tendsto (fun T : ℝ => T*x) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b/x)] with T hT
    exact (div_le_iff₀ hx).mp hT
  have hlog : Tendsto (fun T : ℝ => Real.log x / Real.log T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hp : Tendsto (fun T => (N (T*x) / (A*(T*x)*Real.log (T*x))) *
      (x * (1 + Real.log x / Real.log T))) atTop (𝓝 x) := by
    simpa [Function.comp_def] using
      (hN.comp hdil).mul ((tendsto_const_nhds (x := x)).mul
        ((tendsto_const_nhds (x := (1:ℝ))).add hlog))
  apply hp.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ),
    hdil.eventually (eventually_gt_atTop (1:ℝ))] with T hT hTx
  change 1 < T*x at hTx
  have ht : 0 < T := by linarith
  have h₁ := (Real.log_pos hT).ne'
  have h₂ := (Real.log_pos hTx).ne'
  field_simp [hA.ne', ht.ne', hx.ne', h₁, h₂]
  <;> rw [Real.log_mul ht.ne' hx.ne']
  <;> ring

end LaplaceCutoff

open MeasureTheory in
#find IntegrableOn (fun x : ℝ => x ^ _ * Real.exp _) (Ioi _)
open MeasureTheory in
#find IntegrableOn (fun x : ℝ => Real.exp (_ * x)) (Ioi _)
open MeasureTheory in
#find ∫ x in Ioi _, Real.exp (_ * x) = _
open MeasureTheory in
#find ∫ x in Ioi _, x ^ _ * Real.exp _ = _
#check MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
#check Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero
#check Real.log_le_sub_one_of_pos



end Problem

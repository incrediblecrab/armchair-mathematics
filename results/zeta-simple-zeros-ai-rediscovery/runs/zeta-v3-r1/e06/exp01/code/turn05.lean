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

open MeasureTheory
open scoped Interval

namespace HardyJump

private theorem sample_slopes {F : ℝ → ℝ} {a p b d : ℝ}
    (hap : a < p) (hpb : p < b) (hd : HasDerivAt F d p) (hd0 : d ≠ 0) :
    ∃ x ∈ Set.Ioo a p, ∃ y ∈ Set.Ioo p b,
      |slope F p x - d| < |d| ∧ |slope F p y - d| < |d| := by
  obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hasDerivAt_iff_tendsto_slope.mp hd) |d| (abs_pos.mpr hd0)
  let m := min δ (min (p - a) (b - p))
  have hm : 0 < m := lt_min hδ (lt_min (sub_pos.mpr hap) (sub_pos.mpr hpb))
  have hmδ : m ≤ δ := min_le_left _ _
  have hma : m ≤ p - a :=
    (min_le_right δ (min (p - a) (b - p))).trans (min_le_left _ _)
  have hmb : m ≤ b - p :=
    (min_le_right δ (min (p - a) (b - p))).trans (min_le_right _ _)
  have hx : p - m / 2 < p := by linarith
  have hy : p < p + m / 2 := by linarith
  have hxδ : dist (p - m / 2) p < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx)]
    linarith
  have hyδ : dist (p + m / 2) p < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy)]
    linarith
  refine ⟨p - m / 2, ⟨by linarith, hx⟩, p + m / 2, ⟨hy, by linarith⟩, ?_, ?_⟩
  · simpa only [Real.dist_eq] using h (x := p - m / 2) hx.ne hxδ
  · simpa only [Real.dist_eq] using h (x := p + m / 2) hy.ne' hyδ

theorem jump_weight {F A : ℝ → ℝ} {a p b l r d : ℝ}
    (hap : a < p) (hpb : p < b) (hf : F p = 0) (hd : HasDerivAt F d p)
    (hl : ∀ t ∈ Set.Ioo a p, (F t).sign = l)
    (hr : ∀ t ∈ Set.Ioo p b, (F t).sign = r)
    (hA0 : A 0 = 0) (hA : Monotone A) :
    (r - l) * A d = 2 * |A d| := by
  by_cases hd0 : d = 0
  · simp [hd0, hA0]
  obtain ⟨x, hx, y, hy, hx', hy'⟩ := sample_slopes hap hpb hd hd0
  have factor (t : ℝ) (ht : t ≠ p) : slope F p t * (t - p) = F t := by
    rw [slope_def_field, hf, sub_zero, div_mul_cancel₀ _ (sub_ne_zero.mpr ht)]
  have fx := factor x hx.2.ne
  have fy := factor y hy.1.ne'
  rcases lt_or_gt_of_ne hd0 with hn | hp
  · rw [abs_of_neg hn, abs_lt] at hx' hy'
    have sx : slope F p x < 0 := by linarith [hx'.2]
    have sy : slope F p y < 0 := by linarith [hy'.2]
    have hfx := mul_pos_of_neg_of_neg sx (sub_neg.mpr hx.2)
    have hfy := mul_neg_of_neg_of_pos sy (sub_pos.mpr hy.1)
    rw [fx] at hfx
    rw [fy] at hfy
    have hAd := hA hn.le
    rw [hA0] at hAd
    rw [← hl x hx, ← hr y hy, Real.sign_of_pos hfx, Real.sign_of_neg hfy,
      abs_of_nonpos hAd]
    ring
  · rw [abs_of_pos hp, abs_lt] at hx' hy'
    have sx : 0 < slope F p x := by linarith [hx'.1]
    have sy : 0 < slope F p y := by linarith [hy'.1]
    have hfx := mul_neg_of_pos_of_neg sx (sub_neg.mpr hx.2)
    have hfy := mul_pos sy (sub_pos.mpr hy.1)
    rw [fx] at hfx
    rw [fy] at hfy
    have hAd := hA hp.le
    rw [hA0] at hAd
    rw [← hl x hx, ← hr y hy, Real.sign_of_neg hfx, Real.sign_of_pos hfy,
      abs_of_nonneg hAd]
    ring

theorem arctan_response (L : ℝ) (hL : 0 < L) :
    (fun d : ℝ => 2 * Real.arctan (d / L) / Real.pi) 0 = 0 ∧
    Monotone (fun d : ℝ => 2 * Real.arctan (d / L) / Real.pi) := by
  constructor
  · simp
  · intro x y hxy
    apply div_le_div_of_nonneg_right _ Real.pi_pos.le
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have h := div_le_div_of_nonneg_right hxy hL.le
    first
    | exact Real.arctan_strictMono.monotone h
    | exact Real.strictMono_arctan.monotone h
    | exact Real.arctan_le_arctan.mpr h
    | exact?

private theorem telescope (c u : ℕ → ℝ) (n : ℕ) :
    -(∑ i ∈ Finset.range (n + 1), c i * (u (i + 1) - u i)) =
      c 0 * u 0 - c n * u (n + 1) +
        ∑ i ∈ Finset.range n, (c (i + 1) - c i) * u (i + 1) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    conv_lhs => rw [Finset.sum_range_succ]
    conv_rhs => rw [Finset.sum_range_succ]
    linear_combination ih

private theorem partition_identity {σ g v : ℝ → ℝ} {p c : ℕ → ℝ} {n : ℕ}
    (hp : ∀ i ≤ n, p i ≤ p (i + 1))
    (hσ : ∀ i ≤ n, ∀ x ∈ Set.Ioo (p i) (p (i + 1)), σ x = c i)
    (hg : ∀ i ≤ n, ∀ x ∈ Set.uIcc (p i) (p (i + 1)), HasDerivAt g (v x) x)
    (hv : ∀ i ≤ n, IntervalIntegrable v volume (p i) (p (i + 1)))
    (ha : g (p 0) = 0) (hb : g (p (n + 1)) = 0) :
    -(∫ x in p 0..p (n + 1), σ x * v x) =
      ∑ i ∈ Finset.range n, (c (i + 1) - c i) * g (p (i + 1)) := by
  have seg (i : ℕ) (hi : i ≤ n) :
      IntervalIntegrable (fun x => σ x * v x) volume (p i) (p (i + 1)) ∧
      (∫ x in p i..p (i + 1), σ x * v x) = c i * (g (p (i + 1)) - g (p i)) := by
    have hne : ∀ᵐ x : ℝ ∂volume, x ≠ p (i + 1) := by simp [ae_iff]
    have heq : ∀ᵐ x : ℝ ∂volume, x ∈ Set.uIoc (p i) (p (i + 1)) →
        σ x * v x = c i * v x := by
      filter_upwards [hne] with x hxb hx
      have hx' : x ∈ Set.Ioc (p i) (p (i + 1)) := by simpa [hp i hi] using hx
      rw [hσ i hi x ⟨hx'.1, lt_of_le_of_ne hx'.2 hxb⟩]
    constructor
    · apply ((hv i hi).const_mul (c i)).congr_ae
      apply (ae_restrict_iff' measurableSet_uIoc).mpr
      filter_upwards [heq] with x hx hmem
      exact (hx hmem).symm
    · calc
        _ = ∫ x in p i..p (i + 1), c i * v x := intervalIntegral.integral_congr_ae heq
        _ = _ := by rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (hg i hi) (hv i hi)]
  have he : (∫ x in p 0..p (n + 1), σ x * v x) =
      ∑ i ∈ Finset.range (n + 1), c i * (g (p (i + 1)) - g (p i)) := by
    rw [← intervalIntegral.sum_integral_adjacent_intervals (a := p) (n := n + 1)
      (fun i hi => (seg i (by omega)).1)]
    apply Finset.sum_congr rfl
    intro i hi
    exact (seg i (by have := Finset.mem_range.mp hi; omega)).2
  rw [he]
  simpa [ha, hb] using telescope c (fun i => g (p i)) n

theorem weighted_simple_crossings {F A w v : ℝ → ℝ} {p c : ℕ → ℝ} {n : ℕ}
    (hp : StrictMono p)
    (hσ : ∀ i ≤ n, ∀ t ∈ Set.Ioo (p i) (p (i + 1)), (F t).sign = c i)
    (hzero : ∀ i < n, F (p (i + 1)) = 0)
    (hdiff : ∀ i < n, DifferentiableAt ℝ F (p (i + 1)))
    (hA0 : A 0 = 0) (hA : Monotone A)
    (hg : ∀ i ≤ n, ∀ x ∈ Set.uIcc (p i) (p (i + 1)),
      HasDerivAt (fun t => w t * A (deriv F t)) (v x) x)
    (hv : ∀ i ≤ n, IntervalIntegrable v volume (p i) (p (i + 1)))
    (hwa : w (p 0) = 0) (hwb : w (p (n + 1)) = 0) :
    -(∫ t in p 0..p (n + 1), (F t).sign * v t) =
      2 * ∑ i ∈ (Finset.range n).filter (fun i => deriv F (p (i + 1)) ≠ 0),
        w (p (i + 1)) * |A (deriv F (p (i + 1)))| := by
  classical
  let g := fun t => w t * A (deriv F t)
  have he := partition_identity (g := g)
    (fun i (_ : i ≤ n) => (hp (Nat.lt_succ_self i)).le) hσ hg hv
    (by simp [g, hwa]) (by simp [g, hwb])
  rw [he, Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hj := jump_weight (hp (Nat.lt_succ_self i)) (hp (Nat.lt_succ_self (i + 1)))
    (hzero i hi') (hdiff i hi').hasDerivAt (hσ i (by omega)) (hσ (i + 1) (by omega)) hA0 hA
  by_cases hd : deriv F (p (i + 1)) = 0
  · simp [g, hd, hA0]
  · simp only [if_pos hd]
    change (c (i + 1) - c i) * (w (p (i + 1)) * A (deriv F (p (i + 1)))) =
      2 * (w (p (i + 1)) * |A (deriv F (p (i + 1)))|)
    linear_combination w (p (i + 1)) * hj

end HardyJump



end Problem

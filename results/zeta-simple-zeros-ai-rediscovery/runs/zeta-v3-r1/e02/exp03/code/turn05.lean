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

theorem reflection_mem_disk_iff {c z : ℂ} {r : ℝ} (hc : c.re = 1 / 2) :
    1 - (starRingEnd ℂ) z ∈ Metric.ball c r ↔ z ∈ Metric.ball c r := by
  have he : (1 - (starRingEnd ℂ) z) - c = -((starRingEnd ℂ) (z - c)) := by
    apply Complex.ext <;> simp <;> linarith
  simp only [Metric.mem_ball, dist_eq_norm, he, norm_neg, Complex.norm_conj]

private theorem zeta_conj_right {s : ℂ} (hs : 1 < s.re) :
    riemannZeta ((starRingEnd ℂ) s) = (starRingEnd ℂ) (riemannZeta s) := by
  have hmap (f : ℕ → ℂ) :
      (starRingEnd ℂ) (∑' n, f n) = ∑' n, (starRingEnd ℂ) (f n) := by
    first
    | exact Complex.conjCLE.map_tsum f
    | exact Complex.conj_tsum f
    | exact RCLike.conj_tsum f
    | exact (Complex.conj_tsum f).symm
    | exact (RCLike.conj_tsum f).symm
    | exact?
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (s := (starRingEnd ℂ) s) (by simpa using hs),
    zeta_eq_tsum_one_div_nat_add_one_cpow hs, hmap]
  apply tsum_congr
  intro n
  have hnon : 0 ≤ (n : ℝ) + 1 := by positivity
  have harg : ((n : ℂ) + 1).arg = 0 := by
    first
    | simpa using Complex.arg_ofReal_of_nonneg hnon
    | rw [Complex.arg_eq_zero_iff] <;> constructor <;> simp <;> positivity
  have hne : ((n : ℂ) + 1).arg ≠ Real.pi := harg ▸ ne_of_lt Real.pi_pos
  rw [Complex.cpow_conj _ _ hne] <;> simp

private theorem schwarz_differentiableAt {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f ((starRingEnd ℂ) z)) :
    DifferentiableAt ℂ (fun w : ℂ => (starRingEnd ℂ) (f ((starRingEnd ℂ) w))) z := by
  have h := hf.hasDerivAt
  first
  | simpa [Function.comp_def] using hf.conj_conj
  | simpa [Function.comp_def] using h.conj_conj.differentiableAt
  | refine (show HasDerivAt _ ((starRingEnd ℂ) (deriv f ((starRingEnd ℂ) z))) z
        from ?_).differentiableAt
    rw [hasDerivAt_iff_tendsto_slope] at h ⊢
    have hm : Set.MapsTo (starRingEnd ℂ) ({z}ᶜ) ({(starRingEnd ℂ) z}ᶜ) := by
      intro w hw he
      exact hw (by simpa using congrArg (starRingEnd ℂ)
        (show (starRingEnd ℂ) w = (starRingEnd ℂ) z from he))
    have hin : Filter.Tendsto (starRingEnd ℂ) (nhdsWithin z {z}ᶜ)
        (nhdsWithin ((starRingEnd ℂ) z) {(starRingEnd ℂ) z}ᶜ) := by
      first
      | exact Complex.continuous_conj.continuousWithinAt.tendsto_nhdsWithin hm
      | apply Filter.tendsto_inf.mpr
        refine ⟨Complex.continuous_conj.continuousWithinAt, Filter.tendsto_principal.mpr ?_⟩
        filter_upwards [self_mem_nhdsWithin] with w hw using hm hw
    have hout : ContinuousAt (starRingEnd ℂ) (deriv f ((starRingEnd ℂ) z)) :=
      Complex.continuous_conj.continuousAt
    have hall := hout.tendsto.comp (h.comp hin)
    first
    | simpa [Function.comp_def, slope_def_module, smul_eq_mul] using hall
    | simpa [Function.comp_def, slope, vsub_eq_sub, smul_eq_mul] using hall

theorem zeta_conj_upper {s : ℂ} (hs : 0 < s.im) :
    riemannZeta ((starRingEnd ℂ) s) = (starRingEnd ℂ) (riemannZeta s) := by
  let U : Set ℂ := {z | 0 < z.im}
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hc : Convex ℝ U := by
    intro z hz w hw a b ha hb hab
    change 0 < z.im at hz
    change 0 < w.im at hw
    have hp : 0 < a * z.im + b * w.im := by
      rcases eq_or_lt_of_le ha with ea | pa
      · have eb : b = 1 := by linarith
        simpa [← ea, eb] using hw
      · exact add_pos_of_pos_of_nonneg (mul_pos pa hz) (mul_nonneg hb hw.le)
    first
    | exact hp
    | simpa [U, Complex.real_smul, Complex.mul_im] using hp
  have hne (z : ℂ) (hz : z ∈ U) : z ≠ 1 ∧ (starRingEnd ℂ) z ≠ 1 := by
    change 0 < z.im at hz
    constructor <;> intro he <;> have he' := congrArg Complex.im he <;> simp at he' <;> linarith
  have ha : AnalyticOnNhd ℂ riemannZeta U := DifferentiableOn.analyticOnNhd (by
    intro z hz
    exact (differentiableAt_riemannZeta (hne z hz).1).differentiableWithinAt) ho
  have hb : AnalyticOnNhd ℂ (fun z : ℂ => (starRingEnd ℂ) (riemannZeta ((starRingEnd ℂ) z))) U :=
    DifferentiableOn.analyticOnNhd (by
      intro z hz
      exact (schwarz_differentiableAt
        (differentiableAt_riemannZeta (hne z hz).2)).differentiableWithinAt) ho
  have hp : (2 + Complex.I : ℂ) ∈ U := by
    change 0 < (2 + Complex.I : ℂ).im
    norm_num
  have hnear : riemannZeta =ᶠ[nhds (2 + Complex.I : ℂ)]
      (fun z : ℂ => (starRingEnd ℂ) (riemannZeta ((starRingEnd ℂ) z))) := by
    have hm : {z : ℂ | 1 < z.re} ∈ nhds (2 + Complex.I : ℂ) := by
      apply (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      change 1 < (2 + Complex.I : ℂ).re
      norm_num
    filter_upwards [hm] with z hz
    change 1 < z.re at hz
    simpa using (zeta_conj_right (s := (starRingEnd ℂ) z) (by simpa using hz))
  have he := (ha.eqOn_of_preconnected_of_eventuallyEq hb hc.isPreconnected hp hnear)
    (show s ∈ U from hs)
  simpa using (congrArg (starRingEnd ℂ) (show riemannZeta s =
    (starRingEnd ℂ) (riemannZeta ((starRingEnd ℂ) s)) from he)).symm

theorem reflected_zero_mem_disk {ρ c : ℂ} {T r : ℝ} (hc : c.re = 1 / 2)
    (hz : ρ ∈ nontrivialZerosUpTo T) (hd : ρ ∈ Metric.ball c r) :
    1 - (starRingEnd ℂ) ρ ∈ Metric.ball c r ∧
    1 - (starRingEnd ℂ) ρ ∈ nontrivialZerosUpTo T := by
  obtain ⟨⟨hzero, hlo, hhi⟩, hpos, hup⟩ := hz
  have hn (n : ℕ) : (starRingEnd ℂ) ρ ≠ -(n : ℂ) := by
    intro he
    have hi := congrArg Complex.im he
    simp at hi
    linarith
  have h1 : (starRingEnd ℂ) ρ ≠ 1 := by
    intro he
    have hi := congrArg Complex.im he
    simp at hi
    linarith
  have hζ : riemannZeta (1 - (starRingEnd ℂ) ρ) = 0 := by
    rw [riemannZeta_one_sub hn h1, zeta_conj_upper hpos, hzero, map_zero, mul_zero]
  refine ⟨(reflection_mem_disk_iff hc).mpr hd, ⟨hζ, ?_, ?_⟩, ?_, ?_⟩
  · simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]
    linarith
  · simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]
    linarith
  · simpa using hpos
  · simpa using hup


#check @answer
#print axioms answer

end Problem

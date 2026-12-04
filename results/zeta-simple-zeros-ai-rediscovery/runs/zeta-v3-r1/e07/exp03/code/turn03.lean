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

theorem eventual_count_envelope (N : ℝ → ℝ) (hm : Monotone N)
    (hn : ∀ t, 0 ≤ N t) {A : ℝ} (hA : 0 < A)
    (hN : Tendsto (fun T => N T / (A*T*Real.log T)) atTop (𝓝 1)) :
    ∀ᶠ T : ℝ in atTop, ∀ x : ℝ, 0 < x →
      |N (T*x) / (A*T*Real.log T)| ≤ 2*(1+x)^2 := by
  have h2 : ∀ᶠ T : ℝ in atTop, N T / (A*T*Real.log T) < 2 :=
    hN.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2))
  obtain ⟨B, hB⟩ := eventually_atTop.1 h2
  filter_upwards [eventually_ge_atTop B, eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))] with T hTB hT hl
  change 1 ≤ Real.log T at hl
  have ht : 0 < T := by linarith
  have hd : 0 < A*T*Real.log T := mul_pos (mul_pos hA ht) (Real.log_pos hT)
  intro x hx
  rw [abs_of_nonneg (div_nonneg (hn _) hd.le)]
  by_cases hx1 : x ≤ 1
  · have htx : T*x ≤ T := by simpa using mul_le_mul_of_nonneg_left hx1 ht.le
    calc
      _ ≤ N T / (A*T*Real.log T) := div_le_div_of_nonneg_right (hm htx) hd.le
      _ ≤ 2 := (hB T hTB).le
      _ ≤ _ := by nlinarith [sq_nonneg x]
  · have htx : T ≤ T*x := by
      simpa using mul_le_mul_of_nonneg_left (le_of_not_ge hx1) ht.le
    have hlx := Real.log_pos (hT.trans_le htx)
    have hD := mul_pos (mul_pos hA (mul_pos ht hx)) hlx
    have hNx := (div_le_iff₀ hD).mp (hB (T*x) (hTB.trans htx)).le
    rw [Real.log_mul ht.ne' hx.ne'] at hNx
    have hlog : Real.log x ≤ x*Real.log T := by
      nlinarith [Real.log_le_sub_one_of_pos hx, mul_nonneg hx.le (sub_nonneg.mpr hl)]
    apply (div_le_iff₀ hd).mpr
    calc
      _ ≤ 2 * (A*(T*x)*(Real.log T + Real.log x)) := hNx
      _ ≤ 2 * (A*(T*x)*(Real.log T + x*Real.log T)) := by gcongr
      _ = (2*x*(1+x)) * (A*T*Real.log T) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) hd.le

theorem exp_square_envelope {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    Real.exp (-a*x) * (2*(1+x)^2) ≤
      (2*(1+4/a)^2) * Real.exp (-(a/2)*x) := by
  have hE : 1 ≤ Real.exp (a*x/4) := Real.one_le_exp_iff.mpr (by positivity)
  have hx' : x ≤ (4/a)*Real.exp (a*x/4) := calc
    x = (4/a)*(a*x/4) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by linarith [Real.add_one_le_exp (a*x/4)]) (by positivity)
  have hlin : 1+x ≤ (1+4/a)*Real.exp (a*x/4) := by nlinarith only [hE, hx']
  have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ 1+x) hlin 2
  calc
    _ ≤ Real.exp (-a*x) * (2*(((1+4/a)*Real.exp (a*x/4))^2)) := by gcongr
    _ = (2*(1+4/a)^2) *
        (Real.exp (-a*x)*Real.exp (a*x/4)*Real.exp (a*x/4)) := by ring
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 2 <;> ring

theorem laplace_dominated_limit (N : ℝ → ℝ) (hm : Monotone N) {A a : ℝ} (ha : 0 < a)
    (hlim : ∀ x : ℝ, 0 < x →
      Tendsto (fun T => N (T*x) / (A*T*Real.log T)) atTop (𝓝 x))
    (hbound : ∀ᶠ T : ℝ in atTop, ∀ x : ℝ, 0 < x →
      |N (T*x) / (A*T*Real.log T)| ≤ 2*(1+x)^2) :
    Tendsto (fun T => ∫ x in Ioi (0:ℝ),
      Real.exp (-a*x) * (N (T*x)/(A*T*Real.log T))) atTop
      (𝓝 (∫ x in Ioi (0:ℝ), Real.exp (-a*x)*x)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun x : ℝ => (2*(1+4/a)^2)*Real.exp (-(a/2)*x))
  · apply Eventually.of_forall
    intro T
    have hm' : Measurable (fun x : ℝ => N (T*x)) :=
      hm.measurable.comp (measurable_const.mul measurable_id)
    exact (show Measurable (fun x : ℝ =>
      Real.exp (-a*x) * (N (T*x)/(A*T*Real.log T))) by fun_prop).aestronglyMeasurable
  · filter_upwards [hbound] with T hT
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left (hT x hx) (Real.exp_pos _).le).trans
      (exp_square_envelope ha (le_of_lt hx))
  · exact (exp_neg_integrableOn_Ioi 0 (half_pos ha)).const_mul _
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with x hx
    exact tendsto_const_nhds.mul (hlim x hx)

end LaplaceCutoff

#check MeasureTheory.integral_tsum_of_summable_integral_norm
#check MeasureTheory.hasSum_integral_of_summable_integral_norm
#check MeasureTheory.lintegral_tsum
#check MeasureTheory.integral_indicator
#check MeasureTheory.integral_Ici_eq_integral_Ioi
#check MeasureTheory.integral_const_mul
#check Filter.Tendsto.const_mul_atTop
#check Filter.Tendsto.div_const
#check Real.tendsto_exp_neg_atTop_nhds_zero



end Problem

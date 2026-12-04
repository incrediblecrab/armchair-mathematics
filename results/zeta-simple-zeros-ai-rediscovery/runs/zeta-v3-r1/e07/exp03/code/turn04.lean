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

theorem count_dilate_limit (N : ℝ → ℝ) {A x : ℝ} (hA : 0 < A) (hx : 0 < x)
    (hN : Tendsto (fun T => N T / (A*T*Real.log T)) atTop (𝓝 1)) :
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
  rw [Real.log_mul ht.ne' hx.ne']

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
    have hD := mul_pos (mul_pos hA (mul_pos ht hx)) (Real.log_pos (hT.trans_le htx))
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
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring

theorem laplace_first_moment {a : ℝ} (ha : 0 < a) :
    (∫ x in Ioi (0:ℝ), Real.exp (-a*x)*x) = 1/a^2 := by
  let F : ℝ → ℝ := fun x => ((-a*x-1)/a^2)*Real.exp (-a*x)
  have hd (x : ℝ) : HasDerivAt F (Real.exp (-a*x)*x) x := by
    have hu : HasDerivAt (fun y : ℝ => -a*y) (-a) x := by
      simpa using (hasDerivAt_id x).const_mul (-a)
    convert (((hu.sub_const 1).div_const (a^2)).mul hu.exp) using 1 <;>
      dsimp [F] <;> field_simp [ha.ne'] <;> ring
  have h_int : IntegrableOn (fun x : ℝ => Real.exp (-a*x)*x) (Ioi 0) := by
    apply ((exp_neg_integrableOn_Ioi 0 (half_pos ha)).const_mul (2*(1+4/a)^2)).mono'
    · exact (show Continuous (fun x : ℝ => Real.exp (-a*x)*x) by fun_prop).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with x hx
      change 0 < x at hx
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hx.le)]
      apply le_trans _ (exp_square_envelope ha hx.le)
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg x]) (Real.exp_pos _).le
  have hc : Tendsto (fun x : ℝ => a*x) atTop atTop :=
    Tendsto.const_mul_atTop ha tendsto_id
  have h₀ : Tendsto (fun x : ℝ => Real.exp (-(a*x))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hc
  have h₁ : Tendsto (fun x : ℝ => a*x * Real.exp (-(a*x))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hc
  have htend : Tendsto F atTop (𝓝 0) := by
    have h' : Tendsto (fun x : ℝ =>
        (-(a*x*Real.exp (-(a*x))) - Real.exp (-(a*x)))/a^2) atTop (𝓝 0) := by
      simpa using (h₁.neg.sub h₀).div_const (a^2)
    apply h'.congr'
    apply Eventually.of_forall
    intro x
    dsimp [F]
    simp only [neg_mul]
    ring
  simpa [F] using integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun x (_ : x ∈ Ici (0:ℝ)) => hd x) h_int htend

theorem laplace_ratio_of_partial_summation (N L : ℝ → ℝ) (hm : Monotone N)
    (hn : ∀ t, 0 ≤ N t) {A a : ℝ} (hA : 0 < A) (ha : 0 < a)
    (hN : Tendsto (fun T => N T / (A*T*Real.log T)) atTop (𝓝 1))
    (hP : ∀ᶠ T : ℝ in atTop, L (a/T) =
      a * ∫ x in Ioi (0:ℝ), Real.exp (-a*x)*N (T*x)) :
    Tendsto (fun T => L (a/T) / N T) atTop (𝓝 (1/a)) := by
  have hbound := eventual_count_envelope N hm hn hA hN
  have hI : Tendsto (fun T => ∫ x in Ioi (0:ℝ),
      Real.exp (-a*x) * (N (T*x)/(A*T*Real.log T))) atTop (𝓝 (1/a^2)) := by
    rw [← laplace_first_moment ha]
    apply tendsto_integral_filter_of_dominated_convergence
      (fun x : ℝ => (2*(1+4/a)^2)*Real.exp (-(a/2)*x))
    · apply Eventually.of_forall
      intro T
      have hm' : Measurable (fun x : ℝ => N (T*x)) :=
        hm.measurable.comp (measurable_const.mul measurable_id)
      have he : Measurable (fun x : ℝ => Real.exp (-a*x)) := by fun_prop
      exact (he.mul (hm'.div measurable_const)).aestronglyMeasurable
    · filter_upwards [hbound] with T hT
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left (hT x hx) (Real.exp_pos _).le).trans
        (exp_square_envelope ha (le_of_lt hx))
    · exact (exp_neg_integrableOn_Ioi 0 (half_pos ha)).const_mul _
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with x hx
      exact tendsto_const_nhds.mul (count_dilate_limit N hA hx hN)
  have hnum : Tendsto (fun T => L (a/T)/(A*T*Real.log T)) atTop (𝓝 (1/a)) := by
    have hv : a*(1/a^2) = 1/a := by field_simp [ha.ne']
    rw [← hv]
    apply ((tendsto_const_nhds (x := a)).mul hI).congr'
    filter_upwards [hP] with T hT
    rw [hT]
    have he (x : ℝ) : Real.exp (-a*x) * (N (T*x)/(A*T*Real.log T)) =
        (A*T*Real.log T)⁻¹ * (Real.exp (-a*x)*N (T*x)) := by ring
    simp_rw [he]
    rw [integral_const_mul]
    ring
  have hquot := hnum.div hN one_ne_zero
  rw [div_one] at hquot
  apply hquot.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht
  have ht' : 0 < T := by linarith
  have hd := (mul_pos (mul_pos hA ht') (Real.log_pos ht)).ne'
  change L (a/T)/(A*T*Real.log T)/(N T/(A*T*Real.log T)) = L (a/T)/N T
  by_cases hz : N T = 0
  · simp [hz]
  · field_simp [hd, hz]

theorem list_partial_summation {ι : Type*} [Countable ι] (g : ι → ℝ)
    (hg : ∀ i, 0 < g i) (N : ℝ → ℝ)
    (hN : ∀ t, N t = ∑' i, if g i ≤ t then (1:ℝ) else 0)
    {a T : ℝ} (ha : 0 < a) (hT : 0 < T)
    (hs : Summable (fun i => Real.exp (-(a/T)*g i))) :
    (∑' i, Real.exp (-(a/T)*g i)) =
      a * ∫ x in Ioi (0:ℝ), Real.exp (-a*x)*N (T*x) := by
  classical
  let f := fun (i : ι) => (Ici (g i/T)).indicator (fun x : ℝ => Real.exp (-a*x))
  have hi (i : ι) : IntegrableOn (f i) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 ha).indicator measurableSet_Ici
  have hpos (i : ι) (x : ℝ) : 0 ≤ f i x := by
    by_cases hx : x ∈ Ici (g i/T) <;> simp [f, hx, (Real.exp_pos _).le]
  have hterm (i : ι) : ∫ x in Ioi (0:ℝ), f i x = Real.exp (-(a/T)*g i)/a := by
    have hsub : Ici (g i/T) ⊆ Ioi 0 := fun x hx => (div_pos (hg i) hT).trans_le hx
    dsimp only [f]
    rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
    simp only [inter_eq_left.mpr hsub, inter_eq_right.mpr hsub]
    rw [integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi (neg_lt_zero.mpr ha)]
    rw [show -a*(g i/T) = -(a/T)*g i by ring]
    simp
  have hsum : Summable (fun i => ∫ x in Ioi (0:ℝ), ‖f i x‖) := by
    simp only [Real.norm_eq_abs, abs_of_nonneg (hpos _ _), hterm]
    simpa only [div_eq_mul_inv] using hs.mul_right a⁻¹
  have h := integral_tsum_of_summable_integral_norm hi hsum
  have hfun (x : ℝ) : (∑' i, f i x) = Real.exp (-a*x) * N (T*x) := by
    rw [hN, ← tsum_mul_left]
    apply tsum_congr
    intro i
    have hiff : g i/T ≤ x ↔ g i ≤ T*x := by rw [div_le_iff₀ hT, mul_comm x T]
    by_cases hm : g i/T ≤ x
    · simp [f, mem_Ici.mpr hm, hiff.mp hm]
    · simp [f, show x ∉ Ici (g i/T) from hm, show ¬g i ≤ T*x from mt hiff.mpr hm]
  simp_rw [hterm, hfun] at h
  have hsdiv : (∑' i, Real.exp (-(a/T)*g i)/a) =
      (∑' i, Real.exp (-(a/T)*g i))/a := by simp only [div_eq_mul_inv, tsum_mul_right]
  rw [hsdiv] at h
  rw [← h]
  field_simp [ha.ne']

end LaplaceCutoff



end Problem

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

open MeasureTheory Set Filter
open scoped Topology

theorem gaussian_integrated_jet {L U : ℝ} (F : ℕ → ℝ → ℝ → ℂ) (B : ℕ → ℝ)
    (hm : ∀ j t, t ∈ Ioo L U → AEStronglyMeasurable (F j t) volume)
    (hd : ∀ j t, t ∈ Ioo L U → ∀ v, HasDerivAt (fun y => F j y v) (F (j+1) t v) t)
    (hb : ∀ j t, t ∈ Ioo L U → ∀ v, ‖F j t v‖ ≤ B j * Real.exp (-v^2)) :
    let W := fun t => ∫ v : ℝ, F 0 t v
    ∀ j t, t ∈ Ioo L U →
      iteratedDeriv j W t = (∫ v : ℝ, F j t v) ∧
      ‖iteratedDeriv j W t‖ ≤ B j * ∫ v : ℝ, Real.exp (-v^2) := by
  let J := fun j t => ∫ v : ℝ, F j t v
  have hg : Integrable (fun v : ℝ => Real.exp (-v^2)) volume := by
    simpa using integrable_exp_neg_mul_sq (b := 1) zero_lt_one
  have hBg (j : ℕ) : Integrable (fun v : ℝ => B j * Real.exp (-v^2)) volume :=
    hg.const_mul _
  have hJ (j : ℕ) (t : ℝ) (ht : t ∈ Ioo L U) :
      HasDerivAt (J j) (J (j+1) t) t := by
    have hme : ∀ᶠ u in 𝓝 t, AEStronglyMeasurable (F j u) volume := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu using hm j u hu
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F j) (F' := F (j+1)) (isOpen_Ioo.mem_nhds ht) hme
      ((hBg j).mono' (hm j t ht) (ae_of_all _ (hb j t ht))) (hm (j+1) t ht)
      (ae_of_all _ (fun v u hu => hb (j+1) u hu v)) (hBg (j+1))
      (ae_of_all _ (fun v u hu => hd j u hu v))).2
  have hi (j : ℕ) : ∀ t ∈ Ioo L U, iteratedDeriv j (J 0) t = J j t := by
    induction j with
    | zero => simp
    | succ j ih =>
      intro t ht
      have he : iteratedDeriv j (J 0) =ᶠ[𝓝 t] J j := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu using ih u hu
      rw [iteratedDeriv_succ, he.deriv_eq, (hJ j t ht).deriv]
  intro j t ht
  change iteratedDeriv j (J 0) t = J j t ∧ ‖iteratedDeriv j (J 0) t‖ ≤ _
  refine ⟨hi j t ht, ?_⟩
  rw [hi j t ht]
  calc
    ‖J j t‖ ≤ ∫ v : ℝ, B j * Real.exp (-v^2) :=
      norm_integral_le_of_norm_le (hBg j) (ae_of_all _ (hb j t ht))
    _ = _ := integral_const_mul _ _

private theorem jet_meas_step {L U t : ℝ} (ht : t ∈ Ioo L U)
    (f : ℝ → ℝ → ℂ) (g : ℝ → ℂ)
    (hm : ∀ u ∈ Ioo L U, AEStronglyMeasurable (f u) volume)
    (hd : ∀ v, HasDerivAt (fun u => f u v) (g v) t) :
    AEStronglyMeasurable g volume := by
  classical
  let A (u v : ℝ) := if u ∈ Ioo L U then slope (fun y => f y v) t u else 0
  have hA (u : ℝ) : AEStronglyMeasurable (A u) volume := by
    by_cases hu : u ∈ Ioo L U
    · simp only [A, if_pos hu]
      first
      | exact ((hm u hu).sub (hm t ht)).const_smul ((u - t)⁻¹)
      | simpa [slope_def_module] using ((hm u hu).sub (hm t ht)).const_smul ((u - t)⁻¹)
    · simp only [A, if_neg hu]
      exact aestronglyMeasurable_const
  have hlim : ∀ᵐ v : ℝ ∂volume, Tendsto (fun u => A u v) (𝓝[≠] t) (𝓝 (g v)) := by
    apply ae_of_all
    intro v
    apply (hasDerivAt_iff_tendsto_slope.mp (hd v)).congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (s := ({t} : Set ℝ)ᶜ)
      (isOpen_Ioo.mem_nhds ht)] with u hu
    simp [A, hu]
  first
  | exact aestronglyMeasurable_of_tendsto_ae _ hA hlim
  | exact aestronglyMeasurable_of_tendsto_ae hA hlim
  | exact aestronglyMeasurable_of_tendsto_ae _ (Eventually.of_forall hA) hlim
  | exact aestronglyMeasurable_of_tendsto_ae (Eventually.of_forall hA) hlim
  | exact?

noncomputable def packetBase (a q : ℂ) : ℂ := 1 / 4 + a + q * Complex.I / 2
noncomputable def packetTop (b q : ℂ) (v : ℝ) : ℂ :=
  5 / 4 + b + (q + (v : ℂ)) * Complex.I / 2
noncomputable def packetQuot (a c : ℂ) (v : ℝ) (q : ℂ) : ℂ :=
  Complex.Gamma (packetTop c q v) / Complex.Gamma (packetBase a q)
noncomputable def packetPair (a b c d : ℂ) (v : ℝ) (q : ℂ) : ℂ :=
  packetQuot a c v q * packetQuot b d v (-q)
noncomputable def mellinArg (v : ℝ) : ℂ := 2 + (v : ℂ) * Complex.I
noncomputable def mellinKernel (x v : ℝ) : ℂ :=
  Complex.exp (16 * mellinArg v ^ 2) * ((x : ℂ) ^ (-mellinArg v) / mellinArg v)

private theorem mellinKernel_cont {x : ℝ} (hx : 1 ≤ x) : Continuous (mellinKernel x) := by
  have hn : (x : ℂ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by linarith)
  have hc : Continuous mellinArg := by unfold mellinArg; fun_prop
  have hne (v : ℝ) : mellinArg v ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    norm_num [mellinArg] at h'
  have hp : Continuous (fun v => (x : ℂ) ^ (-mellinArg v)) := by
    first
    | simp only [Complex.cpow_def_of_ne_zero hn]; unfold mellinArg; fun_prop
    | simp only [Complex.cpow_def, if_neg hn]; unfold mellinArg; fun_prop
  have he : Continuous (fun v => Complex.exp (16 * mellinArg v ^ 2)) := by
    unfold mellinArg
    fun_prop
  exact he.mul (hp.div hc hne)

private theorem packetPair_cont_v {a b c d : ℂ} (hc : ‖c‖ ≤ 1/16) (hd : ‖d‖ ≤ 1/16)
    (t : ℝ) : Continuous (fun v => packetPair a b c d v (t : ℂ)) := by
  have H (e q : ℂ) (he : ‖e‖ ≤ 1/16) (hq : q.im = 0) :
      Continuous (fun v => Complex.Gamma (packetTop e q v)) := by
    have hc' : Continuous (packetTop e q) := by unfold packetTop; fun_prop
    apply continuous_iff_continuousAt.mpr
    intro v
    have hr : 0 < (packetTop e q v).re := by
      have hh := (abs_le.mp ((Complex.abs_re_le_norm e).trans he)).1
      norm_num [packetTop, Complex.mul_re, hq] <;> linarith
    have hn (j : ℕ) : packetTop e q v ≠ -(j : ℂ) := by
      intro h
      rw [h] at hr
      simp at hr
    exact (Complex.differentiableAt_Gamma _ hn).continuousAt.comp hc'.continuousAt
  exact ((H c (t : ℂ) hc (by simp)).div_const _).mul
    ((H d (-(t : ℂ)) hd (by simp)).div_const _)

theorem integrated_mellin_packet_bounds
    {T x : ℝ} {a b c d : ℂ} (hx : 1 ≤ x) (hc : ‖c‖ ≤ 1/16) (hd : ‖d‖ ≤ 1/16)
    (B : ℕ → ℝ)
    (hjet : ∀ j t, t ∈ Ioo T (2*T) → ∀ v : ℝ,
      HasDerivAt (fun y : ℝ => iteratedDeriv j (packetPair a b c d v) (y : ℂ))
        (iteratedDeriv (j+1) (packetPair a b c d v) (t : ℂ)) t)
    (hbound : ∀ j t, t ∈ Ioo T (2*T) → ∀ v : ℝ,
      ‖mellinKernel x v * iteratedDeriv j (packetPair a b c d v) (t : ℂ)‖ ≤
        B j * Real.exp (-v^2)) :
    let W := fun t : ℝ => ∫ v : ℝ, mellinKernel x v * packetPair a b c d v (t : ℂ)
    ∀ j t, t ∈ Ioo T (2*T) →
      iteratedDeriv j W t =
        (∫ v : ℝ, mellinKernel x v * iteratedDeriv j (packetPair a b c d v) (t : ℂ)) ∧
      ‖iteratedDeriv j W t‖ ≤ B j * ∫ v : ℝ, Real.exp (-v^2) := by
  let F (j : ℕ) (t v : ℝ) :=
    mellinKernel x v * iteratedDeriv j (packetPair a b c d v) (t : ℂ)
  have H j t (ht : t ∈ Ioo T (2*T)) (v : ℝ) :
      HasDerivAt (fun y => F j y v) (F (j+1) t v) t := (hjet j t ht v).const_mul _
  have hm (j : ℕ) : ∀ t ∈ Ioo T (2*T), AEStronglyMeasurable (F j t) volume := by
    induction j with
    | zero =>
      intro t _
      simpa only [F, iteratedDeriv_zero] using
        ((mellinKernel_cont hx).mul (packetPair_cont_v (a := a) (b := b) hc hd t)).aestronglyMeasurable
    | succ j ih =>
      intro t ht
      exact jet_meas_step ht (F j) (F (j+1) t) ih (H j t ht)
  simpa only [F, iteratedDeriv_zero] using gaussian_integrated_jet F B hm H hbound



end Problem

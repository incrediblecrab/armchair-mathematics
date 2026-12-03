import Mathlib

namespace Problem

def P : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H], ¬ FiniteDimensional ℂ H → ∀ T : H →L[ℂ] H,
  ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧ ∀ x ∈ M, T x ∈ M


namespace GramTest

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

noncomputable def synth (v : ℕ → H) (n : ℕ) : EuclideanSpace ℂ (Fin n) →L[ℂ] H :=
  ∑ i : Fin n, (EuclideanSpace.proj i).smulRight (v (i : ℕ))

theorem synth_apply (v : ℕ → H) (n : ℕ) (a : EuclideanSpace ℂ (Fin n)) :
    synth v n a = ∑ i : Fin n, a i • v (i : ℕ) := by
  simp [synth, ContinuousLinearMap.smulRight_apply]

theorem normal_solution [FiniteDimensional ℂ K] (B : K →L[ℂ] H)
    (ε : ℝ) (hε : 0 < ε) (e : H) :
    ∃ a : K, ContinuousLinearMap.adjoint B (B a) + (ε : ℂ) • a =
      ContinuousLinearMap.adjoint B e := by
  let S := (ContinuousLinearMap.adjoint B).comp B + (ε : ℂ) • ContinuousLinearMap.id ℂ K
  have ker0 (a : K) (ha : S a = 0) : a = 0 := by
    change ContinuousLinearMap.adjoint B (B a) + (ε : ℂ) • a = 0 at ha
    have hi : ‖B a‖ ^ 2 + ε * ‖a‖ ^ 2 = 0 := by
      simpa [inner_add_right, ContinuousLinearMap.adjoint_inner_right, inner_smul_right,
        inner_self_eq_norm_sq_to_K, pow_two, Complex.mul_re] using
        congrArg (fun y : K => (inner ℂ a y).re) ha
    by_contra hn
    linarith [sq_nonneg ‖B a‖, mul_pos hε (sq_pos_of_pos (norm_pos_iff.mpr hn))]
  have hinj : Function.Injective S := by
    intro a b hab
    apply sub_eq_zero.mp
    apply ker0
    rw [map_sub, hab, sub_self]
  have hs : Function.Surjective S.toLinearMap := LinearMap.injective_iff_surjective.mp hinj
  exact hs (ContinuousLinearMap.adjoint B e)

theorem normalized_readout (B : K →L[ℂ] H) (ε : ℝ) (hε : 0 < ε) (e : H) (a : K)
    (ha : ContinuousLinearMap.adjoint B (B a) + (ε : ℂ) • a =
      ContinuousLinearMap.adjoint B e) :
    ∃ z : H, e = B (ContinuousLinearMap.adjoint B z) + (ε : ℂ) • z ∧
      ε * (inner ℂ z e).re = ‖e‖ ^ 2 - (inner ℂ a (ContinuousLinearMap.adjoint B e)).re := by
  have he0 : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have hscalar : (ε : ℂ) • a =
      ContinuousLinearMap.adjoint B e - ContinuousLinearMap.adjoint B (B a) := by
    rw [← ha]
    abel
  let z := (ε : ℂ)⁻¹ • (e - B a)
  have hb : ContinuousLinearMap.adjoint B z = a := by
    change ContinuousLinearMap.adjoint B ((ε : ℂ)⁻¹ • (e - B a)) = a
    rw [map_smul, map_sub, ← hscalar, smul_smul, inv_mul_cancel₀ he0, one_smul]
  have hr : (ε : ℂ) • z = e - B a := by
    change (ε : ℂ) • ((ε : ℂ)⁻¹ • (e - B a)) = _
    rw [smul_smul, mul_inv_cancel₀ he0, one_smul]
  refine ⟨z, ?_, ?_⟩
  · rw [hb, hr]
    abel
  · have hi := congrArg (fun y : H => (inner ℂ y e).re) hr
    simpa [inner_smul_left, inner_sub_left, inner_self_eq_norm_sq_to_K,
      ContinuousLinearMap.adjoint_inner_right, pow_two, Complex.mul_re] using hi

theorem cost (B : K →L[ℂ] H) (ε : ℝ) (hε : 0 ≤ ε) (e z : H)
    (hz : e = B (ContinuousLinearMap.adjoint B z) + (ε : ℂ) • z) (h : K) :
    ‖e - B (ContinuousLinearMap.adjoint B z + h)‖ ^ 2 +
        ε * ‖ContinuousLinearMap.adjoint B z + h‖ ^ 2 =
      ε * (inner ℂ z e).re + ‖B h‖ ^ 2 + ε * ‖h‖ ^ 2 := by
  let b := ContinuousLinearMap.adjoint B z
  have hz' : e = B b + (ε : ℂ) • z := hz
  have hzb (k : K) : inner ℂ z (B k) = inner ℂ b k :=
    (ContinuousLinearMap.adjoint_inner_left B k z).symm
  have hres : e - B (b + h) = (ε : ℂ) • z - B h := by
    rw [hz', map_add]
    abel
  change ‖e - B (b + h)‖ ^ 2 + ε * ‖b + h‖ ^ 2 =
    ε * (inner ℂ z e).re + ‖B h‖ ^ 2 + ε * ‖h‖ ^ 2
  rw [hres, norm_sub_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ), hz',
    inner_add_right, inner_smul_right, inner_smul_left, hzb h, hzb b,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, norm_smul]
  simp [pow_two, Complex.mul_re, Real.norm_eq_abs, abs_of_nonneg hε]
  ring

private theorem sum_prefix {G : Type*} [AddCommMonoid G] (c : ℕ →₀ ℂ)
    (f : ℕ → ℂ → G) (hf : ∀ i, f i 0 = 0) {n : ℕ}
    (hn : c.support ⊆ Finset.range n) :
    (∑ i : Fin n, f (i : ℕ) (c (i : ℕ))) = c.sum f := by
  classical
  calc
    _ = ∑ i ∈ Finset.range n, f i (c i) := Fin.sum_univ_eq_sum_range _ _
    _ = ∑ i ∈ c.support, f i (c i) := by
      symm
      apply Finset.sum_subset hn
      intro i _ hnot
      have hci : c i = 0 := by simpa using hnot
      rw [hci, hf]
    _ = _ := rfl

theorem finite_gram_limit (v : ℕ → H) (e : H) (eps : ℕ → ℝ)
    (hpos : ∀ n, 0 < eps n) (hlim : Filter.Tendsto eps Filter.atTop (nhds 0))
    (a : (n : ℕ) → EuclideanSpace ℂ (Fin n))
    (ha : ∀ n, ContinuousLinearMap.adjoint (synth v n) (synth v n (a n)) +
      (eps n : ℂ) • a n = ContinuousLinearMap.adjoint (synth v n) e) :
    Filter.Tendsto
      (fun n => ‖e‖ ^ 2 - (inner ℂ (a n) (ContinuousLinearMap.adjoint (synth v n) e)).re)
      Filter.atTop (nhds (Metric.infDist e (Submodule.span ℂ (Set.range v) : Set H) ^ 2)) := by
  classical
  let V := Submodule.span ℂ (Set.range v)
  let d := Metric.infDist e (V : Set H)
  let g := fun n => ‖e‖ ^ 2 - (inner ℂ (a n) (ContinuousLinearMap.adjoint (synth v n) e)).re
  change Filter.Tendsto g Filter.atTop (nhds (d ^ 2))
  choose z hz hg using fun n => normalized_readout (synth v n) (eps n) (hpos n) e (a n) (ha n)
  let b := fun n => ContinuousLinearMap.adjoint (synth v n) (z n)
  have h0 (n : ℕ) : ‖e - synth v n (b n)‖ ^ 2 ≤ g n := by
    have hh := cost _ _ (hpos n).le _ _ (hz n) 0
    simp only [add_zero, map_zero, norm_zero, zero_pow (by decide : 2 ≠ 0),
      mul_zero] at hh
    change ‖e - synth v n (b n)‖ ^ 2 + eps n * ‖b n‖ ^ 2 = _ at hh
    rw [hg n] at hh
    linarith [mul_nonneg (hpos n).le (sq_nonneg ‖b n‖)]
  have hu (n : ℕ) (t : EuclideanSpace ℂ (Fin n)) :
      g n ≤ ‖e - synth v n t‖ ^ 2 + eps n * ‖t‖ ^ 2 := by
    have hh := cost _ _ (hpos n).le _ _ (hz n) (t - b n)
    change ‖e - synth v n (b n + (t - b n))‖ ^ 2 + eps n * ‖b n + (t - b n)‖ ^ 2 =
      _ + ‖synth v n (t - b n)‖ ^ 2 + eps n * ‖t - b n‖ ^ 2 at hh
    rw [show b n + (t - b n) = t by abel, hg n] at hh
    change _ = g n + _ + _ at hh
    linarith [sq_nonneg ‖synth v n (t - b n)‖, mul_nonneg (hpos n).le (sq_nonneg ‖t - b n‖)]
  have hd : 0 ≤ d := Metric.infDist_nonneg
  apply tendsto_order.2
  constructor
  · intro l hl
    apply Filter.Eventually.of_forall
    intro n
    have hm : synth v n (b n) ∈ V := by
      rw [synth_apply]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i : ℕ), rfl⟩)
    have hdist : d ≤ ‖e - synth v n (b n)‖ := by
      simpa only [dist_eq_norm] using
        (Metric.infDist_le_dist_of_mem (x := e) (s := (V : Set H)) hm)
    exact hl.trans_le (((sq_le_sq₀ hd (norm_nonneg _)).2 hdist).trans (h0 n))
  · intro r hr
    have hr' : 0 < r := (sq_nonneg d).trans_lt hr
    have hdr : d < Real.sqrt r := by
      by_contra! h
      have hs := (sq_le_sq₀ (Real.sqrt_nonneg r) hd).2 h
      rw [Real.sq_sqrt hr'.le] at hs
      exact (not_le_of_gt hr) hs
    obtain ⟨y, hy, hdy⟩ :=
      (Metric.infDist_lt_iff (s := (V : Set H)) ⟨0, V.zero_mem⟩).mp hdr
    have hm : y ∈ (Finsupp.linearCombination ℂ v).range := by
      rw [Finsupp.range_linearCombination]
      exact hy
    obtain ⟨c, hc⟩ := hm
    rw [Finsupp.linearCombination_apply] at hc
    let p : ℝ := c.sum (fun _ z => ‖z‖ ^ 2)
    have hres : ‖e - y‖ ^ 2 < r := by
      rw [dist_eq_norm] at hdy
      simpa only [Real.sq_sqrt hr'.le] using
        ((sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg r)).2 hdy)
    have ht : Filter.Tendsto (fun n => ‖e - y‖ ^ 2 + eps n * p)
        Filter.atTop (nhds (‖e - y‖ ^ 2 + 0 * p)) :=
      tendsto_const_nhds.add (hlim.mul tendsto_const_nhds)
    have ht' : Filter.Tendsto (fun n => ‖e - y‖ ^ 2 + eps n * p)
        Filter.atTop (nhds (‖e - y‖ ^ 2)) := by simpa using ht
    filter_upwards [Filter.eventually_ge_atTop (c.support.sup id + 1),
      (tendsto_order.1 ht').2 r hres] with n hn hnt
    have hsub : c.support ⊆ Finset.range n := by
      intro i hi
      have h : i ≤ c.support.sup id := Finset.le_sup (f := id) hi
      exact Finset.mem_range.mpr (by omega)
    let t : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun i : Fin n => c (i : ℕ)
    have h1 : synth v n t = y := by
      rw [synth_apply, ← hc]
      exact sum_prefix c (fun i z => z • v i) (fun i => zero_smul _ _) hsub
    have h2 : ‖t‖ ^ 2 = p := by
      rw [EuclideanSpace.norm_sq_eq]
      exact sum_prefix c (fun _ z => ‖z‖ ^ 2) (by simp) hsub
    have hh := hu n t
    rw [h1, h2] at hh
    exact hh.trans_lt hnt

end GramTest



end Problem

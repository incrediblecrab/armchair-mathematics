import Mathlib

namespace Problem

def P : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H], ¬ FiniteDimensional ℂ H → ∀ T : H →L[ℂ] H,
  ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧ ∀ x ∈ M, T x ∈ M


section GramPrefix

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

noncomputable def gramSynth (v : ℕ → H) (n : ℕ) : EuclideanSpace ℂ (Fin n) →L[ℂ] H :=
  ∑ i : Fin n, (EuclideanSpace.proj i).smulRight (v (i : ℕ))

theorem gramSynth_apply (v : ℕ → H) (n : ℕ) (a : EuclideanSpace ℂ (Fin n)) :
    gramSynth v n a = ∑ i : Fin n, a i • v (i : ℕ) := by
  simp [gramSynth, ContinuousLinearMap.smulRight_apply]

theorem gramSynth_mem (v : ℕ → H) (n : ℕ) (a : EuclideanSpace ℂ (Fin n)) :
    gramSynth v n a ∈ Submodule.span ℂ (Set.range v) := by
  rw [gramSynth_apply]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i : ℕ), rfl⟩)

noncomputable def gramCoeffs (c : ℕ →₀ ℂ) (n : ℕ) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n => c (i : ℕ)

theorem gram_sum_support {G : Type*} [AddCommMonoid G] (c : ℕ →₀ ℂ)
    (f : ℕ → ℂ → G) (hf : ∀ i, f i 0 = 0) {n : ℕ}
    (hn : c.support ⊆ Finset.range n) :
    (∑ i : Fin n, f (i : ℕ) (c (i : ℕ))) = c.sum f := by
  classical
  calc
    _ = ∑ i ∈ Finset.range n, f i (c i) := Fin.sum_univ_eq_sum_range _ _
    _ = ∑ i ∈ c.support, f i (c i) := by
      symm
      apply Finset.sum_subset hn
      intro i hi hnot
      have hci : c i = 0 := by simpa using hnot
      rw [hci, hf]
    _ = _ := rfl

theorem gram_coeffs_exact (v : ℕ → H) (c : ℕ →₀ ℂ) {n : ℕ}
    (hn : c.support ⊆ Finset.range n) :
    gramSynth v n (gramCoeffs c n) = c.sum (fun i z => z • v i) ∧
      ‖gramCoeffs c n‖ ^ 2 = c.sum (fun _ z => ‖z‖ ^ 2) := by
  constructor
  · rw [gramSynth_apply]
    exact gram_sum_support c (fun i z => z • v i) (fun i => zero_smul _ _) hn
  · rw [EuclideanSpace.norm_sq_eq]
    exact gram_sum_support c (fun _ z => ‖z‖ ^ 2) (by simp) hn

theorem gram_support_eventually (c : ℕ →₀ ℂ) :
    ∀ᶠ n in Filter.atTop, c.support ⊆ Finset.range n := by
  filter_upwards [Filter.eventually_ge_atTop (c.support.sup id + 1)] with n hn
  intro i hi
  have h : i ≤ c.support.sup id := Finset.le_sup (f := id) hi
  exact Finset.mem_range.mpr (by omega)

theorem gram_prefix_limit (v : ℕ → H) (e : H) (eps g : ℕ → ℝ)
    (heps : Filter.Tendsto eps Filter.atTop (nhds 0))
    (hlower : ∀ n, ∃ a : EuclideanSpace ℂ (Fin n), ‖e - gramSynth v n a‖ ^ 2 ≤ g n)
    (hupper : ∀ n (a : EuclideanSpace ℂ (Fin n)),
      g n ≤ ‖e - gramSynth v n a‖ ^ 2 + eps n * ‖a‖ ^ 2) :
    Filter.Tendsto g Filter.atTop
      (nhds (Metric.infDist e (Submodule.span ℂ (Set.range v) : Set H) ^ 2)) := by
  let V := Submodule.span ℂ (Set.range v)
  let d := Metric.infDist e (V : Set H)
  change Filter.Tendsto g Filter.atTop (nhds (d ^ 2))
  have hd : 0 ≤ d := Metric.infDist_nonneg
  apply tendsto_order.2
  constructor
  · intro l hl
    apply Filter.Eventually.of_forall
    intro n
    obtain ⟨a, ha⟩ := hlower n
    have hm : gramSynth v n a ∈ V := gramSynth_mem v n a
    have hdist : d ≤ ‖e - gramSynth v n a‖ := by
      simpa only [dist_eq_norm] using
        (Metric.infDist_le_dist_of_mem (x := e) (s := (V : Set H)) hm)
    exact hl.trans_le (((sq_le_sq₀ hd (norm_nonneg _)).2 hdist).trans ha)
  · intro b hb
    have hb' : 0 < b := (sq_nonneg d).trans_lt hb
    have hdb : d < Real.sqrt b := by
      by_contra! h
      have hs := (sq_le_sq₀ (Real.sqrt_nonneg b) hd).2 h
      rw [Real.sq_sqrt hb'.le] at hs
      exact (not_le_of_gt hb) hs
    obtain ⟨y, hy, hdy⟩ :=
      (Metric.infDist_lt_iff (s := (V : Set H)) ⟨0, V.zero_mem⟩).mp hdb
    have hm : y ∈ (Finsupp.linearCombination ℂ v).range := by
      rw [Finsupp.range_linearCombination]
      exact hy
    obtain ⟨c, hc⟩ := hm
    rw [Finsupp.linearCombination_apply] at hc
    let p : ℝ := c.sum (fun _ z => ‖z‖ ^ 2)
    have hres : ‖e - y‖ ^ 2 < b := by
      rw [dist_eq_norm] at hdy
      simpa only [Real.sq_sqrt hb'.le] using
        ((sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg b)).2 hdy)
    have ht : Filter.Tendsto (fun n => ‖e - y‖ ^ 2 + eps n * p)
        Filter.atTop (nhds (‖e - y‖ ^ 2 + 0 * p)) :=
      tendsto_const_nhds.add (heps.mul tendsto_const_nhds)
    have ht' : Filter.Tendsto (fun n => ‖e - y‖ ^ 2 + eps n * p)
        Filter.atTop (nhds (‖e - y‖ ^ 2)) := by simpa using ht
    filter_upwards [gram_support_eventually c, (tendsto_order.1 ht').2 b hres] with n hn hnt
    obtain ⟨h1, h2⟩ := gram_coeffs_exact v c hn
    have hu := hupper n (gramCoeffs c n)
    rw [h1, hc, h2] at hu
    exact hu.trans_lt hnt

end GramPrefix



end Problem

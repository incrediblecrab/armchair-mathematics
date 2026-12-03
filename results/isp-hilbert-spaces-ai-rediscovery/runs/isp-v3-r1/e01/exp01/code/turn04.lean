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
  simp [gramSynth, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply]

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

end GramPrefix

#check Finsupp.range_linearCombination
#check Finsupp.linearCombination_apply
#check Metric.infDist_le_dist_of_mem
#check Metric.infDist_lt_iff
#check Metric.infDist_zero_iff_mem_closure
#check EuclideanSpace.inner_single_left



end Problem

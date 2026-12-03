import Mathlib

namespace Problem

def P : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H], ¬ FiniteDimensional ℂ H → ∀ T : H →L[ℂ] H,
  ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧ ∀ x ∈ M, T x ∈ M


theorem gram_limit_of_comparison {ι : Type*} (residual penalty : ι → ℝ)
    (degree : ι → ℕ) {g eps : ℕ → ℝ} {d : ℝ}
    (heps : Filter.Tendsto eps Filter.atTop (nhds 0))
    (hlower : ∀ n, d ≤ g n)
    (happrox : ∀ b, d < b → ∃ a, residual a < b)
    (hupper : ∀ a n, degree a ≤ n → g n ≤ residual a + eps n * penalty a) :
    Filter.Tendsto g Filter.atTop (nhds d) := by
  apply tendsto_order.2
  constructor
  · intro l hl
    exact Filter.Eventually.of_forall fun n => hl.trans_le (hlower n)
  · intro b hb
    obtain ⟨a, ha⟩ := happrox b hb
    have hc : Filter.Tendsto (fun n => residual a + eps n * penalty a)
        Filter.atTop (nhds (residual a + 0 * penalty a)) :=
      tendsto_const_nhds.add (heps.mul tendsto_const_nhds)
    have hc' : Filter.Tendsto (fun n => residual a + eps n * penalty a)
        Filter.atTop (nhds (residual a)) := by simpa using hc
    filter_upwards [Filter.eventually_ge_atTop (degree a),
      (tendsto_order.1 hc').2 b ha] with n hn hn'
    exact (hupper a n hn).trans_lt hn'

#check @norm_add_sq
#check @norm_sub_sq
#check @ContinuousLinearMap.adjoint_inner_left
#check @ContinuousLinearMap.adjoint_inner_right
#check @inner_smul_left
#check @inner_smul_right
#check @inner_self_eq_norm_sq_to_K



end Problem

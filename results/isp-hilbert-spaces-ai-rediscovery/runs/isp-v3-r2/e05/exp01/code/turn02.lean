import Mathlib

namespace Problem

def P : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H], ¬ FiniteDimensional ℂ H → ∀ T : H →L[ℂ] H,
  ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧ ∀ x ∈ M, T x ∈ M


-- from e01/library/l00
open Filter Topology

theorem compact_polynomial_gap {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) (e : H) (S : Set H) (hS : IsCompact S) (c : ℝ)
    (h : ∀ n : ℕ, ∃ x ∈ S, ∀ p : Polynomial ℂ, p.natDegree ≤ n →
      c ≤ ‖e - (Polynomial.aeval T p) x‖) :
    ∃ x ∈ S, ∀ p : Polynomial ℂ, c ≤ ‖e - (Polynomial.aeval T p) x‖ := by
  choose v hv hgap using h
  obtain ⟨x, hx, φ, hφ, hlim⟩ := hS.tendsto_subseq hv
  refine ⟨x, hx, fun p => ?_⟩
  have hc : IsClosed {z : H | c ≤ ‖e - (Polynomial.aeval T p) z‖} :=
    isClosed_le continuous_const (continuous_const.sub (Polynomial.aeval T p).continuous).norm
  apply hc.mem_of_tendsto hlim
  filter_upwards [eventually_ge_atTop p.natDegree] with k hk
  exact hgap (φ k) p (hk.trans (hφ.id_le k))

theorem invariant_of_annihilated_orbit
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) (f : H →L[ℂ] ℂ) {e x : H}
    (he : f e ≠ 0) (hx : x ≠ 0) (ho : ∀ k : ℕ, f ((T ^ k) x) = 0) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ v ∈ M, T v ∈ M := by
  let L (k : ℕ) := f.comp (T ^ k)
  let M : Submodule ℂ H := ⨅ k, LinearMap.ker (L k).toLinearMap
  have hm (v : H) : v ∈ M ↔ ∀ k : ℕ, f ((T ^ k) v) = 0 := by
    simp [M, L, LinearMap.mem_ker]
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · have hset : (M : Set H) = ⋂ k : ℕ, {v : H | L k v = 0} := by
      ext v
      exact (hm v).trans Set.mem_iInter.symm
    rw [hset]
    exact isClosed_iInter (fun k => isClosed_eq (L k).continuous continuous_const)
  · intro hb
    have h := (hm x).2 ho
    exact hx (by simpa [hb] using h)
  · intro ht
    have h : e ∈ M := ht ▸ Submodule.mem_top
    exact he (by simpa using (hm e).1 h 0)
  · intro v hv
    apply (hm (T v)).2
    intro k
    simpa [pow_succ] using (hm v).1 hv (k+1)

#check WeakDual.eval
#check WeakDual.eval_continuous
#check WeakDual.continuous_eval
#check WeakDual.toStrongDual
#check ContinuousLinearMap.toWeakDual
#check StrongDual.toWeakDual
#check WeakDual.coe_toStrongDual
#check InnerProductSpace.toDual_apply_apply
#check Submodule.orthogonalProjectionOnto
#check OrthogonalFamily
#check OrthonormalBasis.repr_apply_apply
#check Submodule.orthogonal_orthogonal_eq_closure
#check IsCompact.inter_right
#check IsCompact.elim_finite_subcover



end Problem

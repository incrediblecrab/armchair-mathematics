```lean
theorem disk_preimages_coherent {E : Type} (A : E → E) (hA : Function.Injective A)
    (x : E) (v : ℕ → E) (hv : ∀ n : ℕ, (A^[n]) (v n) = x) :
    v 0 = x ∧ ∀ n : ℕ, A (v (n + 1)) = v n := by
  refine ⟨hv 0, fun n => (hA.iterate n) ?_⟩
  calc
    (A^[n]) (A (v (n + 1))) = (A^[n + 1]) (v (n + 1)) := by
      rw [Function.iterate_succ_apply]
    _ = x := hv (n + 1)
    _ = (A^[n]) (v n) := (hv n).symm

theorem disk_scalar_overlap {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (A : H →L[ℂ] H) (x u : H) (f g : H →L[ℂ] ℂ)
    (hu : A u = x) (hg : g.comp A = f) : f u = g x := by
  rw [← hg, ← hu]
  rfl

#check Summable.of_norm_bounded
#check summable_geometric_of_lt_one
#check Summable.tsum_eq_zero_add
#check ContinuousLinearMap.map_tsum
#check HasSum.mapL
#check Summable.tsum_add
#check tsum_mul_left
#check tsum_smul_const
#check tsum_const_smul
#check NormedSpace.exp
#check Differentiable.apply_eq_apply_of_bounded
#check Complex.liouville_theorem
```

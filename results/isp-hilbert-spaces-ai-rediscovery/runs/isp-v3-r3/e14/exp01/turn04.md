```lean
open scoped BigOperators

def momentSynthesis {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n : ℕ} (a : Fin n → E) (c : Fin n → ℂ) : E := ∑ i, c i • a i

def momentBudget {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n : ℕ} (a : Fin n → E) (L : ℝ) : Set E :=
  momentSynthesis a '' {c : Fin n → ℂ | ∑ i, ‖c i‖ ≤ L}

theorem momentBudget_compact {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n : ℕ} (a : Fin n → E) (L : ℝ) (hL : 0 ≤ L) : IsCompact (momentBudget a L) := by
  let S := {c : Fin n → ℂ | ∑ i, ‖c i‖ ≤ L}
  have hc : IsClosed S := isClosed_le (by fun_prop) continuous_const
  have hb : S ⊆ Metric.closedBall (0 : Fin n → ℂ) L := by
    intro c h
    change ∑ i, ‖c i‖ ≤ L at h
    rw [Metric.mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg hL).mpr
    intro i
    exact (Finset.single_le_sum (f := fun j => ‖c j‖)
      (fun j _ => norm_nonneg _) (Finset.mem_univ i)).trans h
  have hS : IsCompact S := (isCompact_closedBall _ _).of_isClosed_subset hc hb
  apply hS.image
  unfold momentSynthesis
  fun_prop

theorem momentBudget_convex {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n : ℕ} (a : Fin n → E) (L : ℝ) : Convex ℝ (momentBudget a L) := by
  rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ s t hs ht hst
  refine ⟨fun i => s • c i + t • d i, ?_, ?_⟩
  · change ∑ i, ‖c i‖ ≤ L at hc
    change ∑ i, ‖d i‖ ≤ L at hd
    change ∑ i, ‖s • c i + t • d i‖ ≤ L
    calc
      _ ≤ ∑ i, (s * ‖c i‖ + t * ‖d i‖) := by
        apply Finset.sum_le_sum
        intro i _
        simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs, abs_of_nonneg ht]
          using norm_add_le (s • c i) (t • d i)
      _ = s * (∑ i, ‖c i‖) + t * (∑ i, ‖d i‖) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ s * L + t * L := add_le_add (mul_le_mul_of_nonneg_left hc hs)
        (mul_le_mul_of_nonneg_left hd ht)
      _ = L := by rw [← add_mul, hst, one_mul]
  · simp [momentSynthesis, add_smul, smul_assoc, Finset.smul_sum, Finset.sum_add_distrib]

#check norm_eq_iInf_iff_real_inner_le_zero
#check norm_eq_iInf_iff_inner_le_zero
#check RCLike.re_to_complex
#check real_inner_eq_re_inner
#check Complex.inner_smul_left
#check real_inner_smul_right
#check IsMinOn.le
#check Complex.normSq_eq_norm_sq
#check Complex.norm_conj
#check Finset.sum_ite_eq'
```

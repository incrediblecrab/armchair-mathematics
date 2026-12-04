```lean
open Filter Topology

theorem flag_separated_strong_limits_give_invariant
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (C : ℕ → H →L[ℂ] H) (B : ℝ)
    (hB : ∀ n, ‖C n‖ ≤ B)
    (hC : ∀ z : H, Tendsto (fun n => C n z) atTop (𝓝 (T z)))
    (u v : ℕ → H) (x y : H) (hx : x ≠ 0) (hy : y ≠ 0)
    (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y))
    (hsep : ∀ n k : ℕ, inner ℂ (v n) (((C n) ^ k) (u n)) = 0) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ z ∈ M, T z ∈ M := by
  have mixed {z : ℕ → H} {a : H} (hz : Tendsto z atTop (𝓝 a)) :
      Tendsto (fun n => C n (z n)) atTop (𝓝 (T a)) := by
    have hsmall : Tendsto (fun n => ‖C n (z n - a)‖) atTop (𝓝 0) := by
      apply squeeze_zero (fun n => norm_nonneg _)
        (fun n => ((C n).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hB n) (norm_nonneg _)))
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hz).const_mul B
    have hs : Tendsto (fun n => C n (z n - a)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hsmall
    simpa only [map_sub, sub_add_cancel, zero_add] using hs.add (hC a)
  have hp (k : ℕ) :
      Tendsto (fun n => (C n ^ k) (u n)) atTop (𝓝 ((T ^ k) x)) := by
    induction k with
    | zero => simpa using hu
    | succ k ih => simpa only [pow_succ', mul_apply_eq_comp] using mixed ih
  have hxy (k : ℕ) : inner ℂ y ((T ^ k) x) = 0 := by
    have hk := hp k
    have h : Tendsto (fun n => inner ℂ (v n) ((C n ^ k) (u n))) atTop
        (𝓝 (inner ℂ y ((T ^ k) x))) := by fun_prop (disch := assumption)
    exact tendsto_nhds_unique h (by simpa only [hsep] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0)))
  let M : Submodule ℂ H :=
    { carrier := {z : H | ∀ k : ℕ, inner ℂ y ((T ^ k) z) = 0}
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb k
        simp only [map_add, inner_add_right, ha k, hb k, add_zero]
      smul_mem' := by
        intro c a ha k
        simp only [map_smul, inner_smul_right, ha k, mul_zero] }
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · change IsClosed {z : H | ∀ k : ℕ, inner ℂ y ((T ^ k) z) = 0}
    rw [Set.setOf_forall]
    exact isClosed_iInter fun k => isClosed_eq (by fun_prop) continuous_const
  · intro hm
    have hmem : x ∈ M := hxy
    exact hx (by simpa [hm] using hmem)
  · intro hm
    have hmem : y ∈ M := by simp [hm]
    exact hy (by simpa using hmem 0)
  · intro z hz k
    simpa only [pow_succ, mul_apply_eq_comp] using hz (k + 1)
```

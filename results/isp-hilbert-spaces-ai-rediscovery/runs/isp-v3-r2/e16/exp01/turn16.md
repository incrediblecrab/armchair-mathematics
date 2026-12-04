```lean
open Filter Topology
open scoped BigOperators

-- For d = 3^m, W^(d-1)/β_m has one edge of weight 1 from
-- head 0 to head d-1. Starting at i+1, the path instead uses
-- the wrap A and omits the edge of weight w i.
theorem cut_last_power_energy
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {r : ℕ} (A : V →L[ℂ] V) (w : Fin r → ℂ) (hw : ∀ i, w i ≠ 0)
    (ε : ℝ) (hε : 0 ≤ ε) (hA : ∀ i, ‖A‖ ≤ ε * ‖w i‖)
    (x : Fin (r+1) → V) :
    let E := ‖x 0‖ ^ 2 + ∑ i : Fin r, ‖(w i)⁻¹ • A (x i.succ)‖ ^ 2
    ‖x 0‖ ^ 2 ≤ E ∧
      E ≤ ‖x 0‖ ^ 2 + ε ^ 2 * ∑ i : Fin r, ‖x i.succ‖ ^ 2 := by
  dsimp only
  constructor
  · exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · apply add_le_add le_rfl
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hw' : 0 < ‖w i‖ := norm_pos_iff.mpr (hw i)
    have h : ‖(w i)⁻¹ • A (x i.succ)‖ ≤ ε * ‖x i.succ‖ := by
      rw [norm_smul, norm_inv, ← div_eq_inv_mul]
      apply (div_le_iff₀ hw').mpr
      calc
        ‖A (x i.succ)‖ ≤ ‖A‖ * ‖x i.succ‖ := A.le_opNorm _
        _ ≤ (ε * ‖w i‖) * ‖x i.succ‖ :=
          mul_le_mul_of_nonneg_right (hA i) (norm_nonneg _)
        _ = _ := by ring
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h 2

-- A necessary condition even for varying uniformly bounded commuting
-- transfers approximating the second product only on the first one.
theorem cut_no_bounded_prefix_transfer
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) (u v : H)
    (hsep : ∀ K : ℝ, ∃ k : ℕ, K * ‖(T ^ k) u‖ < ‖(T ^ k) v‖) :
    ¬ ∃ (B : ℕ → H →L[ℂ] H) (K : ℝ),
      (∀ n, Commute T (B n)) ∧ (∀ n, ‖B n‖ ≤ K) ∧
      Tendsto (fun n => B n u) atTop (𝓝 v) := by
  rintro ⟨B, K, hc, hb, hv⟩
  obtain ⟨k, hk⟩ := hsep K
  apply hk.not_ge
  have ht := (((T ^ k).continuous.tendsto v).comp hv).norm
  apply le_of_tendsto ht
  apply Eventually.of_forall
  intro n
  have he : (T ^ k) (B n u) = B n ((T ^ k) u) :=
    congrArg (fun L : H →L[ℂ] H => L u) ((hc n).pow_left k).eq
  change ‖(T ^ k) (B n u)‖ ≤ _
  rw [he]
  exact ((B n).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hb n) (norm_nonneg _))
```

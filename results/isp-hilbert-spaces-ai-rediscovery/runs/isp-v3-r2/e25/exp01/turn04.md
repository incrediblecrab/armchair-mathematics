```lean
open scoped BigOperators

theorem finite_chain_transport_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B L : ℕ → H →L[ℂ] H) (a b : ℕ → ℝ) (u v : ℕ → H) (n : ℕ)
    (ha : ∀ i < n, 0 ≤ a i) (hb : ∀ i < n, 0 < b i)
    (hu : ∀ i < n, B i (u i) = (a i : ℂ) • u (i+1))
    (hv : ∀ i < n, (B i).adjoint (v (i+1)) = (b i : ℂ) • v i)
    (hL : ∀ i < n, B i * L i = L (i+1) * B i)
    (hun : ‖u n‖ ≤ 1) (hvn : ‖v n‖ ≤ 1) :
    ‖inner ℂ (v 0) (L 0 (u 0))‖ ≤ (∏ i ∈ Finset.range n, a i / b i) * ‖L n‖ := by
  let m (i : ℕ) := inner ℂ (v i) (L i (u i))
  have step (i : ℕ) (hi : i < n) : m i = ((a i / b i : ℝ) : ℂ) * m (i+1) := by
    have he : B i (L i (u i)) = L (i+1) (B i (u i)) :=
      congrArg (fun A : H →L[ℂ] H => A (u i)) (hL i hi)
    have hne : (b i : ℂ) ≠ 0 := by exact_mod_cast (hb i hi).ne'
    rw [Complex.ofReal_div, div_mul_eq_mul_div, eq_div_iff hne, mul_comm _ (b i : ℂ)]
    calc
      _ = inner ℂ ((b i : ℂ) • v i) (L i (u i)) := by simp [m]
      _ = inner ℂ ((B i).adjoint (v (i+1))) (L i (u i)) := by rw [hv i hi]
      _ = inner ℂ (v (i+1)) (B i (L i (u i))) :=
        ContinuousLinearMap.adjoint_inner_left (B i) _ _
      _ = _ := by rw [he, hu i hi, map_smul, inner_smul_right]
  have iter (k : ℕ) (hk : k ≤ n) :
      m 0 = ((∏ i ∈ Finset.range k, a i / b i : ℝ) : ℂ) * m k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, Complex.ofReal_mul, mul_assoc, ← step k hk]
      exact ih (Nat.le_of_succ_le hk)
  have hp : 0 ≤ ∏ i ∈ Finset.range n, a i / b i := Finset.prod_nonneg fun i hi =>
    div_nonneg (ha i (Finset.mem_range.mp hi)) (hb i (Finset.mem_range.mp hi)).le
  have he := congrArg (fun z : ℂ => ‖z‖) (iter n le_rfl)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp] at he
  change ‖m 0‖ ≤ _
  rw [he]
  apply mul_le_mul_of_nonneg_left _ hp
  calc
    ‖m n‖ ≤ ‖v n‖ * ‖L n (u n)‖ := norm_inner_le_norm _ _
    _ ≤ 1 * (‖L n‖ * 1) := mul_le_mul hvn
      (((L n).le_opNorm _).trans (mul_le_mul_of_nonneg_left hun (norm_nonneg _)))
      (norm_nonneg _) zero_le_one
    _ = _ := by ring

theorem transported_pin_forces_positive_ratio
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B L : ℕ → H →L[ℂ] H) (a b : ℕ → ℝ) (u v : ℕ → H)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i)
    (hu : ∀ i, B i (u i) = (a i : ℂ) • u (i+1))
    (hv : ∀ i, (B i).adjoint (v (i+1)) = (b i : ℂ) • v i)
    (hub : ∀ i, ‖u i‖ ≤ 1) (hvb : ∀ i, ‖v i‖ ≤ 1)
    (hL : ∀ i, B i * L i = L (i+1) * B i)
    {C : ℝ} (hC : 0 < C) (hbound : ∀ n, ‖L n‖ ≤ C)
    (hpin : inner ℂ (v 0) (L 0 (u 0)) ≠ 0) :
    ∃ η : ℝ, 0 < η ∧ ∀ n, η ≤ ∏ i ∈ Finset.range n, a i / b i := by
  refine ⟨_, div_pos (norm_pos_iff.mpr hpin) hC, fun n => (div_le_iff₀ hC).mpr ?_⟩
  apply (finite_chain_transport_bound B L a b u v n (fun i _ => ha i)
    (fun i _ => hb i) (fun i _ => hu i) (fun i _ => hv i)
    (fun i _ => hL i) (hub n) (hvb n)).trans
  exact mul_le_mul_of_nonneg_left (hbound n)
    (Finset.prod_nonneg fun i _ => div_nonneg (ha i) (hb i).le)

theorem dyadic_block_matrix_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T S : H →L[ℂ] H) (hST : Commute S T) (u v : ℕ → H)
    (hub : ∀ i, ‖u i‖ ≤ 1) (hvb : ∀ i, ‖v i‖ ≤ 1)
    (hu : ∀ i, T (u i) = (((1 / 2 : ℝ) ^ (2 * i) : ℝ) : ℂ) • u (i+1))
    (hv : ∀ i, T.adjoint (v (i+1)) = (((1 / 2 : ℝ) ^ i : ℝ) : ℂ) • v i)
    (N : ℕ) :
    ‖inner ℂ (v 0) (S (u 0))‖ ≤ (1 / 2 : ℝ)^N * ‖S‖ := by
  have h := finite_chain_transport_bound (fun _ => T) (fun _ => S)
    (fun i => (1 / 2 : ℝ)^(2*i)) (fun i => (1 / 2 : ℝ)^i) u v (N+1)
    (fun i _ => by positivity) (fun i _ => by positivity)
    (fun i _ => hu i) (fun i _ => hv i) (fun _ _ => hST.eq.symm) (hub _) (hvb _)
  have hquot (i : ℕ) : (1 / 2 : ℝ)^(2*i) / (1 / 2 : ℝ)^i = (1 / 2 : ℝ)^i := by
    rw [two_mul, pow_add]
    exact mul_div_cancel_right₀ _ (by positivity)
  simp only [hquot, Finset.prod_range_succ] at h
  have hpre (k : ℕ) : (∏ i ∈ Finset.range k, (1 / 2 : ℝ)^i) ≤ 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ]
      calc
        _ ≤ 1 * (1 / 2 : ℝ)^k := mul_le_mul_of_nonneg_right ih (by positivity)
        _ ≤ 1 := by simpa only [one_mul] using
                      (pow_le_one₀ (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num) (n := k))
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (hpre N) (by positivity : 0 ≤ (1 / 2 : ℝ)^N)
```

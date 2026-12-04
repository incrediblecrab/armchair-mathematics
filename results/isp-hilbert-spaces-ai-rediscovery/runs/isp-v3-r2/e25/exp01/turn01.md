```lean
open scoped BigOperators

theorem paired_chain_identity
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : ℕ → H →L[ℂ] H) (a b : ℕ → ℝ) (u v : ℕ → H)
    (hb : ∀ i, 0 < b i)
    (hu : ∀ i, B i (u i) = (a i : ℂ) • u (i + 1))
    (hv : ∀ i, (B i).adjoint (v (i + 1)) = (b i : ℂ) • v i)
    (S : H →L[ℂ] H) (hS : ∀ i, Commute S (B i)) (n : ℕ) :
    inner ℂ (v 0) (S (u 0)) =
      ((∏ i ∈ Finset.range n, a i / b i : ℝ) : ℂ) *
        inner ℂ (v n) (S (u n)) := by
  have step (i : ℕ) : inner ℂ (v i) (S (u i)) =
      ((a i / b i : ℝ) : ℂ) * inner ℂ (v (i + 1)) (S (u (i + 1))) := by
    have hc : B i (S (u i)) = S (B i (u i)) :=
      congrArg (fun L : H →L[ℂ] H => L (u i)) (hS i).eq.symm
    have hb' : (b i : ℂ) ≠ 0 := by exact_mod_cast (hb i).ne'
    rw [Complex.ofReal_div, div_mul_eq_mul_div, eq_div_iff hb', mul_comm _ (b i : ℂ)]
    calc
      _ = inner ℂ ((b i : ℂ) • v i) (S (u i)) := by simp [inner_smul_left]
      _ = inner ℂ ((B i).adjoint (v (i + 1))) (S (u i)) := by rw [hv i]
      _ = inner ℂ (v (i + 1)) (B i (S (u i))) :=
        ContinuousLinearMap.adjoint_inner_left (B i) _ _
      _ = _ := by rw [hc, hu i, map_smul, inner_smul_right]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Complex.ofReal_mul, mul_assoc, ← step n]
    exact ih

theorem paired_chains_hyperinvariant
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (lam : ℕ → ℂ) (a b : ℕ → ℝ) (u v : ℕ → H)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hu : ∀ i, (T - lam i • (1 : H →L[ℂ] H)) (u i) = (a i : ℂ) • u (i + 1))
    (hv : ∀ i, (T - lam i • (1 : H →L[ℂ] H)).adjoint (v (i + 1)) =
      (b i : ℂ) • v i)
    (hub : ∀ i, ‖u i‖ ≤ 1) (hvb : ∀ i, ‖v i‖ ≤ 1)
    (hu₀ : u 0 ≠ 0) (hv₀ : v 0 ≠ 0)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, (∏ i ∈ Finset.range n, a i / b i) < ε) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ S : H →L[ℂ] H, Commute S T → ∀ x ∈ M, S x ∈ M := by
  have horth (S : H →L[ℂ] H) (hS : Commute S T) :
      inner ℂ (v 0) (S (u 0)) = 0 := by
    have hcomm (i : ℕ) : Commute S (T - lam i • (1 : H →L[ℂ] H)) := by
      change S * (T - lam i • 1) = (T - lam i • 1) * S
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hS.eq]
    by_contra hn
    have hpos : 0 < ‖S‖ + 1 := by positivity
    obtain ⟨n, hn'⟩ := hsmall _ (div_pos (norm_pos_iff.mpr hn) hpos)
    have hp : 0 ≤ ∏ i ∈ Finset.range n, a i / b i :=
      Finset.prod_nonneg fun i _ => div_nonneg (ha i).le (hb i).le
    have he := congrArg (fun z : ℂ => ‖z‖)
      (paired_chain_identity _ a b u v hb hu hv S hcomm n)
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp] at he
    have hbound : ‖inner ℂ (v n) (S (u n))‖ ≤ ‖S‖ := by
      calc
        _ ≤ ‖v n‖ * ‖S (u n)‖ := norm_inner_le_norm _ _
        _ ≤ 1 * (‖S‖ * 1) := mul_le_mul (hvb n)
          ((S.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hub n) (norm_nonneg S)))
          (norm_nonneg _) zero_le_one
        _ = _ := by ring
    have hle := he.trans_le (mul_le_mul_of_nonneg_left
      (hbound.trans (by linarith : ‖S‖ ≤ ‖S‖ + 1)) hp)
    exact (not_lt_of_ge hle) ((lt_div_iff₀ hpos).mp hn')
  let M : Submodule ℂ H :=
    { carrier := {x | ∀ S : H →L[ℂ] H, Commute S T → inner ℂ (v 0) (S x) = 0}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy S hS
        rw [map_add, inner_add_right, hx S hS, hy S hS, add_zero]
      smul_mem' := by
        intro c x hx S hS
        rw [map_smul, inner_smul_right, hx S hS, mul_zero] }
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · change IsClosed {x : H | ∀ S : H →L[ℂ] H, Commute S T → inner ℂ (v 0) (S x) = 0}
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun S => isClosed_iInter fun _ =>
      isClosed_eq (continuous_const.inner S.continuous) continuous_const
  · intro hM
    have hmem : u 0 ∈ M := horth
    rw [hM, Submodule.mem_bot] at hmem
    exact hu₀ hmem
  · intro hM
    have hmem : v 0 ∈ M := by simp [hM]
    have he := hmem (1 : H →L[ℂ] H) (by change 1 * T = T * 1; simp)
    exact hv₀ (by simpa using he)
  · intro S hS x hx R hR
    exact hx (R * S) (hR.mul_left hS)
```

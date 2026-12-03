```lean
theorem invariant_of_common_block_separator
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (x : ℕ → H) (a v : H) (hv : v ≠ 0)
    (δ C : ℝ) (hδ : 0 < δ) (hx : ∀ n, ‖x n‖ ≤ C)
    (ha : ∀ n, δ ≤ ‖inner ℂ a (x n)‖)
    (hblock : ∀ n k : ℕ, k ≤ n → inner ℂ v (((T : H → H)^[k]) (x n)) = 0) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ y ∈ M, T y ∈ M := by
  let S : Submodule ℂ H :=
    { carrier := {y | ∃ N : ℕ, ∀ n ≥ N, inner ℂ y (x n) = 0}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro y z ⟨i, hi⟩ ⟨j, hj⟩
        refine ⟨max i j, fun n hn => ?_⟩
        rw [inner_add_left, hi n ((le_max_left i j).trans hn),
          hj n ((le_max_right i j).trans hn), add_zero]
      smul_mem' := by
        rintro c y ⟨i, hi⟩
        exact ⟨i, fun n hn => by rw [inner_smul_left, hi n hn, mul_zero]⟩ }
  have hpair (k : ℕ) (z : H) :
      inner ℂ (((T.adjoint : H → H)^[k]) v) z =
        inner ℂ v (((T : H → H)^[k]) z) := by
    induction k generalizing z with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply' (T.adjoint : H → H), T.adjoint_inner_left,
        ih, Function.iterate_succ_apply]
  have hs : orbitSpan T.adjoint v ≤ S := by
    apply Submodule.span_le.mpr
    rintro y ⟨k, rfl⟩
    exact ⟨k, fun n hn => (hpair k (x n)).trans (hblock n k hn)⟩
  let K := orbitClosure T.adjoint v
  have hclosed : IsClosed (K : Set H) := orbitClosure_closed _ _
  have hfar : (orbitSpan T.adjoint v : Set H) ⊆ {y : H | δ ≤ ‖a - y‖ * C} := by
    intro y hy
    obtain ⟨N, hN⟩ := hs hy
    calc
      δ ≤ ‖inner ℂ a (x N)‖ := ha N
      _ = ‖inner ℂ (a - y) (x N)‖ := by rw [inner_sub_left, hN N le_rfl, sub_zero]
      _ ≤ ‖a - y‖ * ‖x N‖ := norm_inner_le_norm _ _
      _ ≤ ‖a - y‖ * C := mul_le_mul_of_nonneg_left (hx N) (norm_nonneg _)
  have hc : IsClosed {y : H | δ ≤ ‖a - y‖ * C} :=
    isClosed_le continuous_const (by fun_prop)
  have hproper : K ≠ ⊤ := by
    intro h
    have hm : a ∈ K := by rw [h]; trivial
    have hh : δ ≤ ‖a - a‖ * C := closure_minimal hfar hc hm
    exact hδ.not_ge (by simpa using hh)
  haveI : IsClosed (K : Set H) := hclosed
  letI : CompleteSpace K := IsClosed.completeSpace_coe
  refine ⟨Kᗮ, K.isClosed_orthogonal, fun h => hproper (Submodule.orthogonal_eq_bot_iff.mp h),
    ?_, ?_⟩
  · intro h
    have hm : v ∈ K := iterate_mem_orbitClosure T.adjoint v 0
    rw [(K.orthogonal_eq_top_iff).mp h] at hm
    exact hv (by simpa using hm)
  · intro y hy
    apply (K.mem_orthogonal _).mpr
    intro w hw
    rw [← T.adjoint_inner_left]
    exact (K.mem_orthogonal _).mp hy _ (orbitClosure_invariant T.adjoint v hw)
```

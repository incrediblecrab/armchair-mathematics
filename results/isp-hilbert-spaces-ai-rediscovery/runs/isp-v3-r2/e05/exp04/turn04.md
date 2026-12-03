```lean
theorem commuting_coercivity_bound
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (N A : H →L[ℂ] H) (hcomm : Commute A N)
    (hstep : ∀ y : H, ‖y‖ ≤ ‖N y‖ + ‖A y‖)
    (k : ℕ) (hk : ‖N ^ k‖ ≤ 1 / 2) (x : H) :
    ‖x‖ ≤ (2 * ∑ i ∈ Finset.range k, ‖N ^ i‖) * ‖A x‖ := by
  have iter (n : ℕ) :
      ‖x‖ ≤ ‖(N ^ n) x‖ + (∑ i ∈ Finset.range n, ‖N ^ i‖) * ‖A x‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      have he : A ((N ^ n) x) = (N ^ n) (A x) :=
        congrArg (fun L : H →L[ℂ] H => L x) (hcomm.pow_right n).eq
      have hp : N ((N ^ n) x) = (N ^ (n + 1)) x := by rw [pow_succ']; rfl
      have hs := hstep ((N ^ n) x)
      rw [he, hp] at hs
      have hb := (N ^ n).le_opNorm (A x)
      rw [Finset.sum_range_succ, add_mul]
      linarith
  have ht := ((N ^ k).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right hk (norm_nonneg x))
  have hi := iter k
  linarith
```

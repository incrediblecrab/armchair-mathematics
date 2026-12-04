```lean
-- The all-tags coefficient pairing on squarefree monomials is hyperbolic:
-- pair each subset missing the first tag with its complement.
theorem hcProbe_strict_bound {K I J : Type*} [Field K] [CharP K 2]
    [Fintype K] [Fintype I] [Nonempty I] [Fintype J]
    (E : ((I → K) × (I → K)) → (J → K)) (w : J → K)
    (h : ∀ x y, ∑ j, w j * E x j * E y j =
      ∑ i, (x.1 i * y.2 i + x.2 i * y.1 i)) :
    2 * Fintype.card I < Fintype.card J := by
  classical
  have hinj : Function.Injective E := by
    intro x y he
    have hh (z : (I → K) × (I → K)) :
        ∑ i, (x.1 i * z.2 i + x.2 i * z.1 i) =
        ∑ i, (y.1 i * z.2 i + y.2 i * z.1 i) := by
      rw [← h x z, ← h y z, he]
    apply Prod.ext
    · funext i
      simpa [mul_ite] using hh (0, fun j => if j = i then 1 else 0)
    · funext i
      simpa [mul_ite] using hh (fun j => if j = i then 1 else 0, 0)
  obtain ⟨j₀, hw⟩ : ∃ j, w j ≠ 0 := by
    by_contra! hz
    let i₀ : I := Classical.arbitrary I
    let d (i : I) : K := if i = i₀ then 1 else 0
    have hh := h (d, 0) (0, d)
    simp [hz, d, mul_ite, ite_mul] at hh
  let v (j : J) : K := if j = j₀ then 1 else 0
  have hout (x : (I → K) × (I → K)) : E x ≠ v := by
    intro hx
    have hc (i : I) : x.1 i * x.2 i + x.2 i * x.1 i = 0 := by
      rw [mul_comm (x.2 i) (x.1 i), CharTwo.add_self_eq_zero]
    apply hw
    simpa [hx, v, hc, mul_ite, ite_mul] using h x x
  let f : Option ((I → K) × (I → K)) → (J → K) :=
    fun | none => v | some x => E x
  have hf : Function.Injective f := by
    intro a b hab
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some y => exact ((hout y) hab.symm).elim
    | some x =>
      cases b with
      | none => exact ((hout x) hab).elim
      | some y => exact congrArg some (hinj hab)
  have hc : Fintype.card K ^ (Fintype.card I + Fintype.card I) + 1 ≤
      Fintype.card K ^ Fintype.card J := by
    simpa [Fintype.card_fun, pow_add] using Fintype.card_le_of_injective f hf
  by_contra! hle
  have hj : Fintype.card J ≤ Fintype.card I + Fintype.card I := by omega
  exact Nat.not_succ_le_self _ (hc.trans (Nat.pow_le_pow_right Fintype.card_pos hj))
```

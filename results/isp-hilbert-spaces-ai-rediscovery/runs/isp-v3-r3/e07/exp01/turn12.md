```lean
abbrev ShiftClosedInv {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) :=
  {K : Submodule ℂ H // IsClosed (K : Set H) ∧ ∀ x ∈ K, T x ∈ K}

theorem shift_graph_orderIso
    {H E : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : H →L[ℂ] H) (B : E →L[ℂ] E) (J : H →L[ℂ] E) (R : E →L[ℂ] H)
    (hleft : ∀ x, R (J x) = x) (hinter : ∀ x, B (J x) = J (S x)) :
    Nonempty (ShiftClosedInv S ≃o
      {N : ShiftClosedInv B // N.1 ≤ LinearMap.range J.toLinearMap}) := by
  have back (K : Submodule ℂ H) (x : H) :
      J x ∈ K.map J.toLinearMap ↔ x ∈ K := by
    constructor
    · rintro ⟨w, hw, he⟩
      have h : w = x := (show Function.LeftInverse R J from hleft).injective he
      exact h ▸ hw
    · intro hx
      exact ⟨x, hx, rfl⟩
  let push (K : ShiftClosedInv S) :
      {N : ShiftClosedInv B // N.1 ≤ LinearMap.range J.toLinearMap} := by
    refine ⟨⟨K.1.map J.toLinearMap, ?_, ?_⟩, ?_⟩
    · have he : (K.1.map J.toLinearMap : Set E) =
          R ⁻¹' (K.1 : Set H) ∩ {y | J (R y) = y} := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          constructor
          · change R (J x) ∈ K.1
            rw [hleft]
            exact hx
          · exact congrArg J (hleft x)
        · rintro ⟨hr, hy⟩
          exact ⟨R y, hr, hy⟩
      rw [he]
      exact (K.2.1.preimage R.continuous).inter
        (isClosed_eq (J.continuous.comp R.continuous) continuous_id)
    · rintro y ⟨x, hx, rfl⟩
      exact ⟨S x, K.2.2 x hx, (hinter x).symm⟩
    · rintro y ⟨x, _, rfl⟩
      exact ⟨x, rfl⟩
  let pull (N : {N : ShiftClosedInv B // N.1 ≤ LinearMap.range J.toLinearMap}) :
      ShiftClosedInv S := by
    refine ⟨N.1.1.comap J.toLinearMap, N.1.2.1.preimage J.continuous, ?_⟩
    intro x hx
    change J (S x) ∈ N.1.1
    rw [← hinter]
    exact N.1.2.2 (J x) hx
  refine ⟨{ toFun := push, invFun := pull, left_inv := ?_, right_inv := ?_,
            map_rel_iff' := ?_ }⟩
  · intro K
    apply Subtype.ext
    ext x
    exact back K.1 x
  · intro N
    apply Subtype.ext
    apply Subtype.ext
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      obtain ⟨x, rfl⟩ := N.2 hy
      exact ⟨x, hy, rfl⟩
  · intro K L
    change K.1.map J.toLinearMap ≤ L.1.map J.toLinearMap ↔ K.1 ≤ L.1
    constructor
    · intro h x hx
      exact (back L.1 x).mp (h ((back K.1 x).mpr hx))
    · exact Submodule.map_mono
```

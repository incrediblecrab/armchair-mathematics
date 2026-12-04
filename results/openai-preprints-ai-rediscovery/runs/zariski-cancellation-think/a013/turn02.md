```lean
open MvPolynomial

private noncomputable def sfEquiv3 {R : Type} [CommRing R]
    (p q : Fin 3 → MvPolynomial (Fin 3) R)
    (hp : ∀ k, aeval p (q k) = X k)
    (hq : ∀ k, aeval q (p k) = X k) :
    MvPolynomial (Fin 3) R ≃ₐ[R] MvPolynomial (Fin 3) R :=
  AlgEquiv.ofAlgHom (aeval p) (aeval q)
    (by
      apply MvPolynomial.algHom_ext
      intro k
      change aeval p (aeval q (X k)) = X k
      rw [aeval_X, hp])
    (by
      apply MvPolynomial.algHom_ext
      intro k
      change aeval q (aeval p (X k)) = X k
      rw [aeval_X, hq])

set_option maxHeartbeats 1500000 in
private theorem sf_coordinate_of_unimodular_syzygy
    {R : Type} [CommRing R] (a b r m n i j : R)
    (hr : a * m + b * n = r ^ 2) (hd : i * n - j * m = 1) :
    ∃ E : MvPolynomial (Fin 3) R ≃ₐ[R] MvPolynomial (Fin 3) R,
      E (X 0) = X 0 + C r * X 0 ^ 2 - C a * X 1 - C b * X 2 := by
  classical
  let S := MvPolynomial (Fin 3) R
  have det : (C i : S) * C n - C j * C m = 1 := by
    simpa only [map_sub, map_mul, map_one] using congrArg (C : R →+* S) hd
  have sq : (C a : S) * C m + C b * C n = C r ^ 2 := by
    simpa only [map_add, map_mul, map_pow] using congrArg (C : R →+* S) hr
  let p : Fin 3 → S := ![X 0, C n * X 1 - C m * X 2, C i * X 2 - C j * X 1]
  let q : Fin 3 → S := ![X 0, C i * X 1 + C m * X 2, C j * X 1 + C n * X 2]
  let L := sfEquiv3 p q (by
    intro k
    fin_cases k <;> simp [p, q] <;>
      first | linear_combination (X (1 : Fin 3)) * det
            | linear_combination (X (2 : Fin 3)) * det) (by
    intro k
    fin_cases k <;> simp [p, q] <;>
      first | linear_combination (X (1 : Fin 3)) * det
            | linear_combination (X (2 : Fin 3)) * det)
  let k₁ (t v : S) := t ^ 2 - C r * v
  let f₁ (t v : S) := t + C r * k₁ t v
  let g₁ (t v : S) := v + k₁ t v * (f₁ t v + t)
  let k₂ (t v : S) := -(t ^ 2) + C r * v
  let f₂ (t v : S) := t + C r * k₂ t v
  let g₂ (t v : S) := v + k₂ t v * (f₂ t v + t)
  let u : Fin 3 → S := ![f₁ (X 0) (X 2), X 1, g₁ (X 0) (X 2)]
  let v : Fin 3 → S := ![f₂ (X 0) (X 2), X 1, g₂ (X 0) (X 2)]
  let N := sfEquiv3 u v (by
    intro k
    fin_cases k <;> simp [u, v, g₁, g₂, f₁, f₂, k₁, k₂] <;> ring) (by
    intro k
    fin_cases k <;> simp [u, v, g₁, g₂, f₁, f₂, k₁, k₂] <;> ring)
  let c : S := C a * C i + C b * C j
  let s : Fin 3 → S := ![X 0 - c * X 1, X 1, X 2]
  let t : Fin 3 → S := ![X 0 + c * X 1, X 1, X 2]
  let T := sfEquiv3 s t (by
    intro k
    fin_cases k <;> simp [s, t, c] <;> ring) (by
    intro k
    fin_cases k <;> simp [s, t, c] <;> ring)
  refine ⟨(T.trans N).trans L, ?_⟩
  change aeval p (aeval u (aeval s (X 0))) = _
  simp [p, u, s, c, f₁, k₁]
  linear_combination (C i * X 2 - C j * X 1) * sq - (C a * X 1 + C b * X 2) * det

/-- On any base where `x,z` generate the unit ideal, the sixfold's defining
polynomial is itself a coordinate, not just a stably rectifiable polynomial. -/
theorem sixfold_coordinate_off_xz
    {R : Type} [CommRing R] (x y z h : R) (hxz : IsCoprime x z) :
    ∃ E : MvPolynomial (Fin 3) R ≃ₐ[R] MvPolynomial (Fin 3) R,
      E (X 0) = X 0 + C (x * h - y * z) * X 0 ^ 2 -
        C (x * z - y ^ 2) * X 1 - C (x * h ^ 2 - 2 * y * z * h + z ^ 3) * X 2 := by
  obtain ⟨i, j, hij⟩ := hxz
  apply sf_coordinate_of_unimodular_syzygy _ _ _ (-(z ^ 2)) x (i * (1 + j * z)) (j ^ 2)
  · ring
  · linear_combination (1 + j * z) * hij
```

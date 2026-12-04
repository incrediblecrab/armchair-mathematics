```lean
open scoped Polynomial

theorem exchange_fixedPoint_quotients {R : Type*} [CommRing R] (p q : R[X]) :
    Nonempty ((R[X] ⧸ Ideal.span {Polynomial.X - Polynomial.aeval q p}) ≃ₐ[R]
      (R[X] ⧸ Ideal.span {Polynomial.X - Polynomial.aeval p q})) := by
  let S (v : R[X]) : R[X] →ₐ[R] R[X] := Polynomial.aeval v
  have sX (v : R[X]) : S v Polynomial.X = v := Polynomial.aeval_X v
  let I (u v : R[X]) : Ideal R[X] := Ideal.span {Polynomial.X - S v u}
  let π (u v : R[X]) := Ideal.Quotient.mkₐ R (I u v)
  let m (u v : R[X]) := (π v u).comp (S u)
  have cycle (u v : R[X]) : (m v u).comp (S u) = π u v := by
    apply Polynomial.algHom_ext
    change π u v (S v (S u Polynomial.X)) = π u v Polynomial.X
    rw [sX]
    exact (Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_singleton _))).symm
  have kills (u v r : R[X]) (hr : r ∈ I u v) : m u v r = 0 := by
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hr
    rw [ht, map_mul, map_sub]
    change (π v u (S u Polynomial.X) - m u v (S v u)) * m u v t = 0
    rw [sX, show m u v (S v u) = π v u u from DFunLike.congr_fun (cycle v u) u,
      sub_self, zero_mul]
  let L (u v : R[X]) := Ideal.Quotient.liftₐ (I u v) (m u v) (kills u v)
  have lift_mk (u v r : R[X]) : L u v (π u v r) = m u v r :=
    DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp (I u v) (m u v) (kills u v)) r
  have inv (u v : R[X]) : (L v u).comp (L u v) = AlgHom.id R _ := by
    apply AlgHom.ext
    intro z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mkₐ_surjective R (I u v) z
    change L v u (L u v (π u v r)) = π u v r
    rw [lift_mk]
    change L v u (π v u (S u r)) = π u v r
    rw [lift_mk]
    exact DFunLike.congr_fun (cycle u v) r
  exact ⟨AlgEquiv.ofAlgHom (L p q) (L q p) (inv q p) (inv p q)⟩
```

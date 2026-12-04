```lean
open scoped Polynomial

noncomputable abbrev exchangeGraphRelation {R : Type*} [CommRing R] (p q : R[X]) :
    (R[X])[X] :=
  Polynomial.C (Polynomial.X : R[X]) -
    Polynomial.aeval (Polynomial.X + Polynomial.C q : (R[X])[X]) p

theorem exchange_graph_parameter {R : Type*} [CommRing R] (p q : R[X]) :
    ∃ e : (((R[X])[X]) ⧸ Ideal.span {exchangeGraphRelation p q}) ≃ₐ[R] R[X],
      e (Ideal.Quotient.mk _ Polynomial.X) = Polynomial.X - Polynomial.aeval p q := by
  let S := (R[X])[X]
  let t : S := Polynomial.X + Polynomial.C q
  let g : R[X] := Polynomial.X - Polynomial.aeval p q
  let m : S →ₐ[R] R[X] :=
    Polynomial.eval₂AlgHom (Polynomial.aeval p) g (fun _ => Commute.all _ _)
  have mC (v : R[X]) : m (Polynomial.C v) = Polynomial.aeval p v := by
    first
    | change Polynomial.eval₂ (Polynomial.aeval p : R[X] →ₐ[R] R[X]).toRingHom
        g (Polynomial.C v) = _
      rw [Polynomial.eval₂_C] <;> rfl
    | simpa [S, m, Polynomial.eval₂AlgHom_apply]
  have mX : m Polynomial.X = g := by
    first
    | change Polynomial.eval₂ (Polynomial.aeval p : R[X] →ₐ[R] R[X]).toRingHom
        g Polynomial.X = g
      rw [Polynomial.eval₂_X]
    | simpa [S, m, Polynomial.eval₂AlgHom_apply]
  have mt : m t = Polynomial.X := by
    change m (Polynomial.X + Polynomial.C q) = _
    rw [map_add, mX, mC]
    exact sub_add_cancel _ _
  have mid : m.comp (Polynomial.aeval t) = AlgHom.id R (R[X]) := by
    apply Polynomial.algHom_ext
    change m (Polynomial.aeval t Polynomial.X) = Polynomial.X
    rw [Polynomial.aeval_X, mt]
  have mh : m (exchangeGraphRelation p q) = 0 := by
    change m (Polynomial.C Polynomial.X - Polynomial.aeval t p) = 0
    rw [map_sub, mC, Polynomial.aeval_X,
      show m (Polynomial.aeval t p) = p from DFunLike.congr_fun mid p, sub_self]
  let I : Ideal S := Ideal.span {exchangeGraphRelation p q}
  let π := Ideal.Quotient.mkₐ R I
  have kills (v : S) (hv : v ∈ I) : m v = 0 := by
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hv
    rw [hd, map_mul, mh, zero_mul]
  let l := Ideal.Quotient.liftₐ I m kills
  have hl (v : S) : l (π v) = m v :=
    DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp I m kills) v
  let b : R[X] →ₐ[R] S ⧸ I := Polynomial.aeval (π t)
  have bX : b Polynomial.X = π t := Polynomial.aeval_X _
  have bn : b = π.comp (Polynomial.aeval t) := by
    apply Polynomial.algHom_ext
    change b Polynomial.X = π (Polynomial.aeval t Polynomial.X)
    rw [bX, Polynomial.aeval_X]
  have rel : π (Polynomial.C (Polynomial.X : R[X])) = π (Polynomial.aeval t p) :=
    Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_singleton (exchangeGraphRelation p q)))
  have bc : b.comp (Polynomial.aeval p) =
      π.comp (Polynomial.CAlgHom : R[X] →ₐ[R] S) := by
    apply Polynomial.algHom_ext
    change b (Polynomial.aeval p Polynomial.X) = π (Polynomial.C Polynomial.X)
    rw [Polynomial.aeval_X]
    exact (DFunLike.congr_fun bn p).trans rel.symm
  have bC (v : R[X]) : b (Polynomial.aeval p v) = π (Polynomial.C v) :=
    DFunLike.congr_fun bc v
  have bg : b g = π Polynomial.X := by
    change b (Polynomial.X - Polynomial.aeval p q) = _
    rw [map_sub, bX, bC]
    change π (Polynomial.X + Polynomial.C q) - π (Polynomial.C q) = _
    rw [map_add, add_sub_cancel_right]
  have bm (v : S) : b (m v) = π v := by
    induction v using Polynomial.induction_on' with
    | add f h hf hh => simp only [map_add, hf, hh]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow, mC, mX, bg, bC]
  have lb : l.comp b = AlgHom.id R _ := by
    apply Polynomial.algHom_ext
    change l (b Polynomial.X) = Polynomial.X
    rw [bX, hl, mt]
  have bl : b.comp l = AlgHom.id R _ := by
    apply AlgHom.ext
    intro v
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective R I v
    change b (l (π f)) = π f
    rw [hl, bm]
  exact ⟨AlgEquiv.ofAlgHom l b lb bl, (hl Polynomial.X).trans mX⟩
```

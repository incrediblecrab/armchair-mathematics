```lean
open scoped Polynomial
open MvPolynomial

/-- The triangular model over an arbitrary coefficient ring has exactly the graph
kernel, even if the divisor is reducible or nonreduced. -/
theorem triangular_repair_kernel {A : Type*} [CommRing A] (d f : A) :
    RingHom.ker ((Ideal.Quotient.mkₐ A (Ideal.span {Polynomial.C d})).comp
      (Polynomial.aeval (Polynomial.C f + Polynomial.C d * Polynomial.X : A[X]))) =
      Ideal.span ({Polynomial.C d, Polynomial.X - Polynomial.C f} : Set A[X]) := by
  let v : A[X] := Polynomial.C f + Polynomial.C d * Polynomial.X
  let S := Polynomial.aeval v
  let Q := Ideal.Quotient.mkₐ A (Ideal.span {Polynomial.C d})
  let I := Ideal.span ({Polynomial.C d, Polynomial.X - Polynomial.C f} : Set A[X])
  have sC (a : A) : S (Polynomial.C a) = Polynomial.C a := S.commutes a
  have sX : S Polynomial.X = v := Polynomial.aeval_X _
  have diviff (p : A[X]) : p ∈ RingHom.ker (Q.comp S) ↔ Polynomial.C d ∣ S p :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have hin : I ≤ RingHom.ker (Q.comp S) := by
    apply Ideal.span_le.mpr
    intro g hg
    apply (diviff g).mpr
    rcases Set.mem_insert_iff.mp hg with h | h
    · subst g
      rw [sC]
    · obtain rfl := Set.mem_singleton_iff.mp h
      rw [map_sub, sX, sC]
      exact ⟨Polynomial.X, by dsimp [v]; ring⟩
  refine le_antisymm ?_ hin
  intro p hp
  obtain ⟨q, hq⟩ : Polynomial.X - Polynomial.C f ∣ p - Polynomial.C (p.eval f) := by
    apply Polynomial.dvd_iff_isRoot.mpr
    change (p - Polynomial.C (p.eval f)).eval f = 0
    simp
  have hL : Polynomial.X - Polynomial.C f ∈ I := Ideal.subset_span (by simp)
  have hc : Polynomial.C d ∈ I := Ideal.subset_span (by simp)
  have hrem : p - Polynomial.C (p.eval f) ∈ I :=
    hq ▸ I.mul_mem_right q hL
  have hconst : Polynomial.C (p.eval f) ∈ RingHom.ker (Q.comp S) := by
    simpa only [sub_sub_cancel] using (RingHom.ker (Q.comp S)).sub_mem hp (hin hrem)
  obtain ⟨w, hw⟩ := (diviff _).mp hconst
  rw [sC] at hw
  have hd := congrArg (Polynomial.eval (0 : A)) hw
  simp only [Polynomial.eval_C, Polynomial.eval_mul] at hd
  have hmem : Polynomial.C (p.eval f) ∈ I := by
    rw [hd, map_mul]
    exact I.mul_mem_right _ hc
  exact sub_add_cancel p (Polynomial.C (p.eval f)) ▸ I.add_mem hrem hmem

#check MvPolynomial.coeff_pderiv
#check MvPolynomial.totalDegree_le_iff
#check MvPolynomial.le_totalDegree
#check MvPolynomial.mem_support_iff
#check MvPolynomial.totalDegree_pderiv_lt
#check MvPolynomial.pderiv_eq_zero_iff
#check Finsupp.sum_add_index
#check Finsupp.sum_single_index
#check Finsupp.single_add_erase
#check MvPolynomial.totalDegree_eq_zero_iff_eq_C
#check Nat.find_min'
```

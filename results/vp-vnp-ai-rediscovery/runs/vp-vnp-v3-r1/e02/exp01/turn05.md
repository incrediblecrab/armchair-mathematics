```lean
theorem finiteType_field_specializes {k E L : Type} [Field k] [Field E] [Field L]
    [Algebra k E] [Algebra k L] [IsAlgClosed L] [Algebra.FiniteType k E] :
    Nonempty (E →ₐ[k] L) := by
  let _ : Module.Finite k E := finite_of_finite_type_of_isJacobsonRing k E
  exact ⟨IsAlgClosed.lift⟩

theorem finite_adjoin_specializes {k K L : Type} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [IsAlgClosed L] (T : Finset K) :
    Nonempty (Algebra.adjoin k (T : Set K) →ₐ[k] L) := by
  classical
  let A := Algebra.adjoin k (T : Set K)
  let _ : Algebra.FiniteType k A := A.fg_iff_finiteType.mp (Subalgebra.fg_adjoin_finset T)
  obtain ⟨M, hM⟩ := Ideal.exists_maximal A
  let _ : M.IsMaximal := hM
  let _ : Field (A ⧸ M) := Ideal.Quotient.field M
  let π := Ideal.Quotient.mkₐ k M
  let _ : Algebra.FiniteType k (A ⧸ M) :=
    Algebra.FiniteType.of_surjective π Ideal.Quotient.mk_surjective
  obtain ⟨ψ⟩ := finiteType_field_specializes (k := k) (E := A ⧸ M) (L := L)
  exact ⟨ψ.comp π⟩

theorem totalDegree_fieldMap {k K V : Type} [Field k] [Field K] (φ : k →+* K)
    (p : MvPolynomial V k) : (map φ p).totalDegree = p.totalDegree := by
  classical
  have hs : (map φ p).support = p.support := by
    ext d
    rw [MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, coeff_map]
    exact not_congr ⟨fun h => φ.injective (h.trans (map_zero φ).symm),
      fun h => h ▸ map_zero φ⟩
  unfold MvPolynomial.totalDegree
  rw [hs]
```

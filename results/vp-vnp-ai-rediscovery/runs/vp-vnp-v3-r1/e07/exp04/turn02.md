```lean
theorem bp_rank_factor {K I J : Type} [Field K] [Fintype I] [Fintype J]
    (A : Matrix I J K) :
    ∃ (U : Matrix I (Fin A.rank) K) (W : Matrix (Fin A.rank) J K), A = U * W := by
  classical
  let S := Submodule.span K (Set.range A.col)
  let c (j : J) : S := ⟨A.col j, Submodule.subset_span ⟨j, rfl⟩⟩
  let b := Module.finBasis K S
  have h : A.rank = Module.finrank K S := A.rank_eq_finrank_span_cols
  rw [h]
  refine ⟨fun i u => (b u).val i, fun u j => b.repr (c j) u, ?_⟩
  ext i j
  have hh := congrArg (fun x : S => x.val i) (b.sum_repr (c j))
  simpa [Matrix.mul_apply, c, Matrix.col, Finset.sum_apply, mul_comm] using hh.symm

noncomputable def bpLinear {K V I : Type} [CommSemiring K] [Fintype I]
    (L : I → MvPolynomial V K) (u : I → K) : MvPolynomial V K :=
  ∑ i, C (u i) * L i

noncomputable def bpRead {K V I J : Type} [CommSemiring K] [Fintype I] [Fintype J]
    (L : I → MvPolynomial V K) (R : J → MvPolynomial V K)
    (A : Matrix I J K) : MvPolynomial V K :=
  ∑ i, ∑ j, C (A i j) * (L i * R j)

theorem bp_cycle_sum {I J T M : Type} [Fintype I] [Fintype J] [Fintype T]
    [AddCommMonoid M] (H : I → J → T → M) :
    (∑ i, ∑ j, ∑ k, H i j k) = ∑ k, ∑ i, ∑ j, H i j k := by
  calc
    _ = ∑ i, ∑ k, ∑ j, H i j k := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem bpRead_mul {K V I J T : Type} [CommSemiring K]
    [Fintype I] [Fintype J] [Fintype T]
    (L : I → MvPolynomial V K) (R : J → MvPolynomial V K)
    (U : Matrix I T K) (W : Matrix T J K) :
    bpRead L R (U * W) =
      ∑ k, bpLinear L (fun i => U i k) * bpLinear R (W k) := by
  classical
  simp only [bpRead, bpLinear, Matrix.mul_apply, map_sum, map_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [bp_cycle_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

#check Matrix.rank_le_card_width
#check Matrix.rank_le_card_height
#check Module.Basis.sum_repr
#check MvPolynomial.isHomogeneous_iff_totalDegree
#check MvPolynomial.IsHomogeneous.mem_support
#check MvPolynomial.isHomogeneous_monomial
#check Finsupp.finite_of_degree
#check Finsupp.degree
#check Finsupp.finite_of_mem_degree
#check MvPolynomial.pderiv
#check MvPolynomial.pderiv_mul
#check MvPolynomial.pderiv_X
#check Ideal.height_add_one_le_of_lt
#check Ideal.height_strictMono
#check Ideal.height_mono
#check Ideal.exists_minimalPrimes_le
#check Ideal.nonempty_minimalPrimes
#check Ideal.mem_minimalPrimes
#check Ideal.IsPrime.mem_or_mem
#check Ideal.span_singleton_prime
#check MvPolynomial.idealSpanX
#check MvPolynomial.ker_killCompl
```

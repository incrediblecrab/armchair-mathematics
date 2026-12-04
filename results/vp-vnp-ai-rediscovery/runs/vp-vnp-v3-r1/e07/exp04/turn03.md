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
  let ev : S →ₗ[K] K := (LinearMap.proj i).comp S.subtype
  have hh := congrArg ev (b.sum_repr (c j))
  change A i j = ∑ u, ev (b u) * (b.repr (c j)) u
  calc
    _ = ev (c j) := rfl
    _ = ∑ u, (b.repr (c j)) u * ev (b u) := by
      simpa only [map_sum, map_smul, smul_eq_mul] using hh.symm
    _ = _ := Finset.sum_congr rfl fun _ _ => mul_comm _ _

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
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem bp_budget_iff {K V D : Type} [Field K] [Fintype D]
    {I J : D → Type} [∀ z, Fintype (I z)] [∀ z, Fintype (J z)]
    (L : ∀ z, I z → MvPolynomial V K) (R : ∀ z, J z → MvPolynomial V K)
    (p : MvPolynomial V K) (t : ℕ) :
    (∃ A : ∀ z, Matrix (I z) (J z) K,
      (∑ z, (A z).rank) ≤ t ∧ p = ∑ z, bpRead (L z) (R z) (A z)) ↔
    ∃ (m : D → ℕ) (u : ∀ z, Fin (m z) → I z → K) (w : ∀ z, Fin (m z) → J z → K),
      (∑ z, m z) ≤ t ∧
        p = ∑ z, ∑ k, bpLinear (L z) (u z k) * bpLinear (R z) (w z k) := by
  classical
  constructor
  · rintro ⟨A, ht, hp⟩
    choose U W h using fun z => bp_rank_factor (A z)
    refine ⟨fun z => (A z).rank, fun z k i => U z i k, W, ht, hp.trans ?_⟩
    exact Finset.sum_congr rfl fun z _ =>
      (congrArg (bpRead (L z) (R z)) (h z)).trans (bpRead_mul _ _ _ _)
  · rintro ⟨m, u, w, ht, hp⟩
    let U (z : D) : Matrix (I z) (Fin (m z)) K := fun i k => u z k i
    refine ⟨fun z => U z * w z, le_trans (Finset.sum_le_sum fun z _ => ?_) ht, hp.trans ?_⟩
    · exact (Matrix.rank_mul_le_left _ _).trans (by simpa using (U z).rank_le_card_width)
    · exact Finset.sum_congr rfl fun z _ => (bpRead_mul (L z) (R z) (U z) (w z)).symm

example {R : Type} [CommRing R] [IsNoetherianRing R] {p q : Ideal R}
    [p.IsPrime] [q.IsPrime] (h : p < q) : p.height + 1 ≤ q.height := by exact?

#check MvPolynomial.degreeOf_mul_eq
#check MvPolynomial.degreeOf_mul
#check MvPolynomial.degreeOf_add_le
#check MvPolynomial.degreeOf_eq_zero_iff
#check MvPolynomial.degreeOf_X
#check MvPolynomial.degreeOf_le_iff
#check MvPolynomial.notMem_vars_iff_degreeOf_eq_zero
#check MvPolynomial.pderiv_eq_zero_of_notMem_vars
#check MvPolynomial.totalDegree_eq_zero_iff
#check MvPolynomial.isUnit_iff
#check MvPolynomial.IsHomogeneous.coeff_eq_zero
#check Finset.finsuppAntidiag
#check Finset.mem_finsuppAntidiag
#check Finsupp.le_degree
#check Ideal.Quotient.mkₐ
#check RingHom.ker_isPrime
#check MvPolynomial.aeval_X
#check Ideal.minimalPrimes
```

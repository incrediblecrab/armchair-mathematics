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
    let W (z : D) : Matrix (Fin (m z)) (J z) K := w z
    have hr (z : D) : (U z * W z).rank ≤ m z := by
      exact (Matrix.rank_mul_le_left (U z) (W z)).trans (by simpa using (U z).rank_le_card_width)
    exact ⟨fun z => U z * W z, (Finset.sum_le_sum fun z _ => hr z).trans ht,
      hp.trans (Finset.sum_congr rfl fun z _ => (bpRead_mul (L z) (R z) (U z) (W z)).symm)⟩

section
variable {K V : Type} [Field K]
noncomputable def bpCoord (K : Type) [Field K] (s : Finset V) : Ideal (MvPolynomial V K) :=
  Ideal.span (X '' (s : Set V))

noncomputable def bpKill (K : Type) [Field K] (s : Finset V) :
    MvPolynomial V K →ₐ[K] MvPolynomial V K := by
  classical
  exact aeval (fun v => if v ∈ s then 0 else X v)

theorem bpCoord_eq_ker (s : Finset V) :
    bpCoord K s = RingHom.ker (bpKill K s).toRingHom := by
  classical
  let q := Ideal.Quotient.mkₐ K (bpCoord K s)
  have he : q.comp (bpKill K s) = q := by
    ext1 v
    by_cases hv : v ∈ s
    · have hq : q (X v) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.subset_span ⟨v, hv, rfl⟩)
      simp [bpKill, hv, hq]
    · simp [bpKill, hv]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨v, hv, rfl⟩
    change bpKill K s (X v) = 0
    simpa [bpKill] using hv
  · intro p hp
    change bpKill K s p = 0 at hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q p = 0
    rw [← he, AlgHom.comp_apply, hp, map_zero]

theorem bpCoord_height [Fintype V] (s : Finset V) :
    (s.card : ℕ∞) ≤ (bpCoord K s).height := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert v s hv ih =>
    letI : (bpCoord K s).IsPrime := by rw [bpCoord_eq_ker]; apply RingHom.ker_isPrime
    letI : (bpCoord K (insert v s)).IsPrime := by rw [bpCoord_eq_ker]; apply RingHom.ker_isPrime
    have hlt : bpCoord K s < bpCoord K (insert v s) := by
      apply lt_of_le_of_ne
      · exact Ideal.span_mono (Set.image_mono (by intro x hx; exact Finset.mem_insert_of_mem hx))
      · intro he
        have hx : X v ∈ bpCoord K (insert v s) :=
          Ideal.subset_span ⟨v, Finset.mem_insert_self _ _, rfl⟩
        rw [← he, bpCoord_eq_ker] at hx
        change bpKill K s (X v) = 0 at hx
        simpa [bpKill, hv] using hx
    rw [Finset.card_insert_of_notMem hv, Nat.cast_add, Nat.cast_one]
    exact (add_le_add_right ih _).trans (Ideal.height_add_one_le_of_lt_of_isPrime hlt)

#check Ideal.minimalPrimes
#check Ideal.MinimalPrime
#check Ideal.IsPrime.mul_mem_iff_mem_or_mem
#check Ideal.IsPrime.prod_mem_iff
#check Ideal.mul_mem_left
#check Ideal.mul_mem_right
#check Ideal.Quotient.eq_zero_iff_mem
#check Set.ncard_range_le
#check Set.Finite.ncard_le_of_surjective
#check Fintype.card_le_of_injective
#check Finset.card_filter
#check ENat.coe_le_coe
#check MvPolynomial.constantCoeff
#check MvPolynomial.constantCoeff_eq
#check MvPolynomial.coeff_zero_eq_constantCoeff
#check MvPolynomial.pderiv_sum
#check Pi.single_eq_same
#check Pi.single_eq_of_ne
end
```

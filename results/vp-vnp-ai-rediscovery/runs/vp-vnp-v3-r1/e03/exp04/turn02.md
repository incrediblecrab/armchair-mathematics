```lean
section CoordinateAlgebra

variable {F E V I : Type} [Field F] [Field E] [Algebra F E] [Fintype I]

noncomputable def polyCoord (b : Module.Basis I F E) (i : I) (p : MvPolynomial V E) :
    MvPolynomial V F :=
  ∑ m ∈ p.support, monomial m (b.coord i (p.coeff m))

theorem coeff_polyCoord (b : Module.Basis I F E) (i : I) (p : MvPolynomial V E)
    (m : V →₀ ℕ) : (polyCoord b i p).coeff m = b.coord i (p.coeff m) := by
  classical
  by_cases hm : m ∈ p.support
  · simp [polyCoord, coeff_sum, coeff_monomial, hm]
  · have h0 : p.coeff m = 0 := by simpa only [mem_support_iff, not_not] using hm
    simp [polyCoord, coeff_sum, coeff_monomial, hm, h0]

noncomputable def assembleCoords (b : Module.Basis I F E) (u : I → MvPolynomial V F) :
    MvPolynomial V E :=
  ∑ i, C (b i) * map (algebraMap F E) (u i)

theorem assemble_polyCoord (b : Module.Basis I F E) (p : MvPolynomial V E) :
    assembleCoords b (fun i => polyCoord b i p) = p := by
  classical
  apply MvPolynomial.ext
  intro m
  simpa [assembleCoords, coeff_sum, coeff_C_mul, coeff_map, coeff_polyCoord,
    Module.Basis.coord_apply, Algebra.smul_def, mul_comm] using b.sum_repr (p.coeff m)

theorem polyCoord_assemble (b : Module.Basis I F E) (u : I → MvPolynomial V F) (i : I) :
    polyCoord b i (assembleCoords b u) = u i := by
  classical
  apply MvPolynomial.ext
  intro m
  rw [coeff_polyCoord]
  simp only [assembleCoords, coeff_sum, coeff_C_mul, coeff_map]
  have h (j : I) : b j * algebraMap F E ((u j).coeff m) = (u j).coeff m • b j := by
    rw [Algebra.smul_def, mul_comm]
  simp [h, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

theorem polyCoord_add (b : Module.Basis I F E) (i : I) (p q : MvPolynomial V E) :
    polyCoord b i (p + q) = polyCoord b i p + polyCoord b i q := by
  ext m
  simp [coeff_polyCoord]

theorem polyCoord_sum (b : Module.Basis I F E) (i : I) {J : Type} (t : Finset J)
    (p : J → MvPolynomial V E) :
    polyCoord b i (∑ j ∈ t, p j) = ∑ j ∈ t, polyCoord b i (p j) := by
  apply MvPolynomial.ext
  intro m
  simp [coeff_polyCoord, coeff_sum]

theorem coord_mul_scalar (b : Module.Basis I F E) (i : I) (x y : E) :
    b.coord i (x*y) =
      ∑ j, ∑ k, ((b.coord j x) * (b.coord k y)) * b.coord i (b j * b k) := by
  calc
    _ = b.coord i ((∑ j, b.repr x j • b j) * ∑ k, b.repr y k • b k) := by
      simp only [b.sum_repr]
    _ = _ := by
      simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
        map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply, mul_assoc]

noncomputable def bitEval {K W : Type} [Field K] {r : ℕ} (e : Fin r → Bool) :
    MvPolynomial (W ⊕ Fin r) K →ₐ[K] MvPolynomial W K :=
  aeval (Sum.elim X fun i => if e i then 1 else 0)

theorem bitEval_map (r : ℕ) (e : Fin r → Bool)
    (p : MvPolynomial (V ⊕ Fin r) F) :
    bitEval e (map (algebraMap F E) p) = map (algebraMap F E) (bitEval e p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [bitEval]
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    rcases v with v | j
    · simp [bitEval] at hp ⊢
      rw [hp]
    · cases h : e j <;> simp [bitEval, h] at hp ⊢ <;> exact hp

theorem polyCoord_bitEval (b : Module.Basis I F E) (i : I) (r : ℕ)
    (e : Fin r → Bool) (p : MvPolynomial (V ⊕ Fin r) E) :
    polyCoord b i (bitEval e p) = bitEval e (polyCoord b i p) := by
  have he : bitEval e p = assembleCoords b (fun j => bitEval e (polyCoord b j p)) := by
    conv_lhs => rw [← assemble_polyCoord b p]
    simp only [assembleCoords, map_sum, map_mul, bitEval_map]
    simp [bitEval]
  rw [he, polyCoord_assemble]

theorem polyCoord_bitSum (b : Module.Basis I F E) (i : I) (r : ℕ)
    (p : MvPolynomial (V ⊕ Fin r) E) :
    polyCoord b i (∑ e : Fin r → Bool, bitEval e p) =
      ∑ e : Fin r → Bool, bitEval e (polyCoord b i p) := by
  simp only [polyCoord_sum, polyCoord_bitEval]

end CoordinateAlgebra

#check MvPolynomial.totalDegree
#check MvPolynomial.coeff_sum
#check Module.Basis.coord_apply
#check Finsupp.single_apply
#check Finset.sum_comm
#check MvPolynomial.totalDegree_le_of_support_subset
#check MvPolynomial.coeff_X
#check MvPolynomial.coeff_C
```

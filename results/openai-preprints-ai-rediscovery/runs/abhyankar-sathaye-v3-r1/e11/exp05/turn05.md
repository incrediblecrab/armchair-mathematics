```lean
open scoped Polynomial
open MvPolynomial

section GenericJacobian

private theorem slice_pair_representation {A : Type*} [CommRing A] (f u z : A)
    (hz : z ∈ Ideal.span ({f, u} : Set A)) :
    ∃ a b : A, z = a * f + b * u := by
  let I : Ideal A :=
    { carrier := {w | ∃ a b : A, w = a * f + b * u}
      zero_mem' := ⟨0, 0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
        exact ⟨a+c, b+d, by ring⟩
      smul_mem' := by
        rintro c _ ⟨a, b, rfl⟩
        exact ⟨c*a, c*b, by simp only [smul_eq_mul]; ring⟩ }
  have h : Ideal.span ({f, u} : Set A) ≤ I := by
    apply Ideal.span_le.mpr
    intro w hw
    rcases Set.mem_insert_iff.mp hw with e | e
    · subst w
      exact ⟨1, 0, by simp⟩
    · obtain rfl := Set.mem_singleton_iff.mp e
      exact ⟨0, 1, by simp⟩
  exact h hz

private theorem slice_deriv_aeval {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (D : Derivation K A A) (t : A) (p : K[X]) :
    D (Polynomial.aeval t p) = Polynomial.aeval t p.derivative * D t := by
  refine Polynomial.recOnHorner
    (M := fun q => D (Polynomial.aeval t q) = Polynomial.aeval t q.derivative * D t)
    p ?_ ?_ ?_
  · simp
  · intro q a _ _ ih
    simp [ih]
  · intro q _ ih
    simp only [map_mul, Polynomial.aeval_X, Derivation.leibniz, smul_eq_mul, ih,
      Polynomial.derivative_mul, Polynomial.derivative_X, map_add, map_one]
    ring

set_option maxHeartbeats 600000 in
theorem slice_jacobian_unit_on_generic_line {K : Type*} [Field K]
    (f u : MvPolynomial (Fin 3) K)
    (q : MvPolynomial (Fin 3) K →ₐ[K] K[X])
    (hker : RingHom.ker q = Ideal.span ({f, u} : Set _))
    (t : MvPolynomial (Fin 3) K) (ht : q t = Polynomial.X) :
    IsUnit (q ((Matrix.of fun i j : Fin 3 =>
      pderiv j ((![f, u, t] : Fin 3 → MvPolynomial (Fin 3) K) i)).det)) := by
  classical
  let R := MvPolynomial (Fin 3) K
  let J : Matrix (Fin 3) (Fin 3) R := Matrix.of fun i j =>
    pderiv j ((![f, u, t] : Fin 3 → R) i)
  have heval (p : K[X]) : q (Polynomial.aeval t p) = p := by
    have h : q.comp (Polynomial.aeval t) = AlgHom.id K K[X] := by
      apply Polynomial.algHom_ext
      change q (Polynomial.aeval t Polynomial.X) = Polynomial.X
      rw [Polynomial.aeval_X, ht]
    exact DFunLike.congr_fun h p
  have hf : q f = 0 := show f ∈ RingHom.ker q from
    hker ▸ Ideal.subset_span (by simp)
  have hu : q u = 0 := show u ∈ RingHom.ker q from
    hker ▸ Ideal.subset_span (by simp)
  have hrep (i : Fin 3) : ∃ a b : R,
      X i - Polynomial.aeval t (q (X i)) = a * f + b * u := by
    apply slice_pair_representation
    rw [← hker]
    change q (X i - Polynomial.aeval t (q (X i))) = 0
    rw [map_sub, heval, sub_self]
  choose a b hab using hrep
  let M : Matrix (Fin 3) (Fin 3) K[X] := Matrix.of fun i =>
    ![q (a i), q (b i), (q (X i)).derivative]
  have hinv : M * q.toRingHom.mapMatrix J = 1 := by
    ext i j
    have h := congrArg (fun r : R => q (pderiv j r)) (hab i)
    change q (pderiv j (X i - Polynomial.aeval t (q (X i)))) =
      q (pderiv j (a i * f + b i * u)) at h
    rw [map_sub, slice_deriv_aeval, map_sub, map_mul, heval] at h
    simp only [map_add, Derivation.leibniz, smul_eq_mul, map_mul, hf, hu,
      zero_mul, mul_zero, zero_add, add_zero] at h
    have hx : q (pderiv j (X i)) = (1 : Matrix (Fin 3) (Fin 3) K[X]) i j := by
      by_cases hij : i = j
      · subst j
        simp [MvPolynomial.pderiv_X]
      · simp [MvPolynomial.pderiv_X, Matrix.one_apply, hij, Ne.symm hij, Pi.single_apply]
    rw [hx] at h
    simp only [Matrix.mul_apply, Fin.sum_univ_three, M, J, Matrix.of_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply]
    change q (a i) * q (pderiv j f) + q (b i) * q (pderiv j u) +
        (q (X i)).derivative * q (pderiv j t) = _
    linear_combination -h
  have hdet := congrArg Matrix.det hinv
  rw [Matrix.det_mul, Matrix.det_one, ← RingHom.map_det] at hdet
  exact isUnit_of_mul_isUnit_right (hdet.symm ▸ isUnit_one)

end GenericJacobian
```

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

private theorem slice_param_eval {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (q : A →ₐ[K] K[X]) (t : A) (ht : q t = Polynomial.X) (p : K[X]) :
    q (Polynomial.aeval t p) = p := by
  have h : q.comp (Polynomial.aeval t) = AlgHom.id K K[X] := by
    apply Polynomial.algHom_ext
    change q (Polynomial.aeval t Polynomial.X) = Polynomial.X
    rw [Polynomial.aeval_X, ht]
  exact DFunLike.congr_fun h p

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
  have heval := slice_param_eval q t ht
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
    apply Matrix.ext
    intro i j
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

noncomputable def sliceJac {K : Type*} [Field K] (f u : MvPolynomial (Fin 3) K) :
    Derivation K (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K) :=
  (pderiv 1 f * pderiv 2 u - pderiv 2 f * pderiv 1 u) • pderiv 0 +
  (pderiv 2 f * pderiv 0 u - pderiv 0 f * pderiv 2 u) • pderiv 1 +
  (pderiv 0 f * pderiv 1 u - pderiv 1 f * pderiv 0 u) • pderiv 2

private theorem sliceJac_apply {K : Type*} [Field K] (f u w : MvPolynomial (Fin 3) K) :
    sliceJac f u w =
      (pderiv 1 f * pderiv 2 u - pderiv 2 f * pderiv 1 u) * pderiv 0 w +
      (pderiv 2 f * pderiv 0 u - pderiv 0 f * pderiv 2 u) * pderiv 1 w +
      (pderiv 0 f * pderiv 1 u - pderiv 1 f * pderiv 0 u) * pderiv 2 w := rfl

theorem slice_generic_jacobian_translation {K : Type*} [Field K]
    (f u : MvPolynomial (Fin 3) K)
    (q : MvPolynomial (Fin 3) K →ₐ[K] K[X])
    (hker : RingHom.ker q = Ideal.span ({f, u} : Set _))
    (t : MvPolynomial (Fin 3) K) (ht : q t = Polynomial.X) :
    ∃ a : K, a ≠ 0 ∧ ∀ g, q (sliceJac f u g) = Polynomial.C a * (q g).derivative := by
  classical
  let D := sliceJac f u
  have hDf : D f = 0 := by rw [show D f = _ from sliceJac_apply f u f]; ring
  have hDu : D u = 0 := by rw [show D u = _ from sliceJac_apply f u u]; ring
  have hdet : D t = (Matrix.of fun i j : Fin 3 =>
      pderiv j ((![f, u, t] : Fin 3 → MvPolynomial (Fin 3) K) i)).det := by
    change sliceJac f u t = _
    rw [sliceJac_apply, Matrix.det_fin_three]
    simp [Matrix.of_apply] <;> ring
  have htunit : IsUnit (q (D t)) := hdet ▸ slice_jacobian_unit_on_generic_line f u q hker t ht
  obtain ⟨a, ha, hea⟩ := Polynomial.isUnit_iff.mp htunit
  have hc : q (D t) = Polynomial.C a := hea.symm
  have hf : q f = 0 := show f ∈ RingHom.ker q from hker ▸ Ideal.subset_span (by simp)
  have hu : q u = 0 := show u ∈ RingHom.ker q from hker ▸ Ideal.subset_span (by simp)
  have heval := slice_param_eval q t ht
  refine ⟨a, ha.ne_zero, fun g => ?_⟩
  have hg : g - Polynomial.aeval t (q g) ∈ Ideal.span ({f, u} : Set _) := by
    rw [← hker]
    change q (g - Polynomial.aeval t (q g)) = 0
    rw [map_sub, heval, sub_self]
  obtain ⟨v, w, hvw⟩ := slice_pair_representation f u _ hg
  have H := congrArg (fun r => q (D r)) hvw
  change q (D (g - Polynomial.aeval t (q g))) = q (D (v*f + w*u)) at H
  rw [map_sub, slice_deriv_aeval, map_sub, map_mul, heval, hc] at H
  simp only [map_add, Derivation.leibniz, smul_eq_mul, map_mul, hDf, hDu, map_zero,
    hf, hu, mul_zero, zero_mul, add_zero, sub_eq_zero] at H
  exact H.trans (mul_comm _ _)

end GenericJacobian
```

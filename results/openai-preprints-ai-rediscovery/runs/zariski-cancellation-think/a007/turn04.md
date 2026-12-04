```lean
set_option maxHeartbeats 1500000 in
open MvPolynomial in
theorem cancellation_of_weighted_dilation_stable_base
    (n : ℕ) (A : Type) [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ)
    (k : Fin (n + 1) → ℕ) (hk : ∀ j, 0 < k j)
    (hstable : ∀ (t : ℂ) (a : A), ∃ b : A,
      (MvPolynomial.aeval (fun j => C (t ^ k j) * X j)) (e (Polynomial.C a)) =
        e (Polynomial.C b)) :
    Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) := by
  classical
  let R := MvPolynomial (Fin (n + 1)) ℂ
  let s : R := e Polynomial.X
  let D : R → R := fun p => e (Polynomial.derivative (e.symm p))
  let T (t : ℂ) : R →ₐ[ℂ] R := MvPolynomial.aeval fun j => C (t ^ k j) * X j
  have TX (t : ℂ) (j : Fin (n + 1)) : T t (X j) = C (t ^ k j) * X j :=
    aeval_X _ _
  have hbase (a : A) : D (e (Polynomial.C a)) = 0 := by simp [D]
  have hC (c : ℂ) : D (C c) = 0 := by
    change e (Polynomial.derivative (e.symm (algebraMap ℂ _ c))) = 0
    rw [AlgEquiv.commutes]
    simp [Polynomial.algebraMap_apply]
  have hadd (p q : R) : D (p + q) = D p + D q := by simp [D]
  have hmul (p q : R) : D (p * q) = D p * q + p * D q := by
    simp [D, Polynomial.derivative_mul, mul_comm, add_comm]
  have hDs : D s = 1 := by simp [D, s]
  have hone : (∑ j, D (X j) * pderiv j s) = 1 := by
    calc
      _ = ∑ j : Fin (n + 1), D (X j) * (AlgHom.id ℂ R) (pderiv j s) := by rfl
      _ = D s := (qc_chain (AlgHom.id ℂ R) D hC hadd hmul s).symm
      _ = 1 := hDs
  obtain ⟨i, hi⟩ : ∃ i : Fin (n + 1), eval (0 : Fin (n + 1) → ℂ) (D (X i)) ≠ 0 := by
    by_contra! h
    have H := congrArg (eval (0 : Fin (n + 1) → ℂ)) hone
    exact (zero_ne_one : (0 : ℂ) ≠ 1) (by
      simpa only [map_sum, map_mul, h, zero_mul, Finset.sum_const_zero, map_one] using H)

  have hchain (t : ℂ) (p : R) : D (T t p) = D (T t s) * T t (D p) := by
    have step (q : R) (hq : D (T t q) = D (T t s) * T t (D q)) :
        D (T t (q * s)) = D (T t s) * T t (D (q * s)) := by
      simp only [map_mul, hmul, hq, hDs, mul_one, map_add]
      ring
    obtain ⟨p, rfl⟩ := e.surjective p
    induction p using Polynomial.induction_on with
    | C a =>
      obtain ⟨b, hb⟩ := hstable t a
      change T t (e (Polynomial.C a)) = e (Polynomial.C b) at hb
      simp only [hb, hbase, map_zero, mul_zero]
    | add p q hp hq => simp only [map_add, hadd, hp, hq, mul_add]
    | monomial m a ih =>
      simpa only [s, pow_succ, map_mul, ← mul_assoc] using step _ ih

  let v : R := D (X i)
  let c : ℂ := eval (0 : Fin (n + 1) → ℂ) v
  have hc : c ≠ 0 := hi
  have hscale (t : ℂ) : C (t ^ k i) * v = D (T t s) * T t v := by
    simpa only [TX, hmul, hC, zero_mul, zero_add, v] using hchain t (X i)
  have hTE (x : Fin (n + 1) → ℂ) (t : ℂ) (p : R) :
      eval x (T t p) = eval (fun j => t ^ k j * x j) p := by
    have H : (MvPolynomial.aeval x).comp (T t) =
        MvPolynomial.aeval (fun j => t ^ k j * x j) := by
      apply MvPolynomial.algHom_ext
      intro j
      change eval x (T t (X j)) = eval (fun l => t ^ k l * x l) (X j)
      simp [TX]
    exact DFunLike.congr_fun H p

  have hval (x : Fin (n + 1) → ℂ) (hx : eval x v ≠ 0) : eval x v = c := by
    let path : R →ₐ[ℂ] Polynomial ℂ :=
      MvPolynomial.aeval fun j => Polynomial.X ^ k j * Polynomial.C (x j)
    have pathX (j : Fin (n + 1)) :
        path (X j) = Polynomial.X ^ k j * Polynomial.C (x j) := aeval_X _ _
    let g := path v
    have hg (t : ℂ) : g.eval t = eval (fun j => t ^ k j * x j) v := by
      have H : (Polynomial.aeval t).comp path =
          MvPolynomial.aeval (fun j => t ^ k j * x j) := by
        apply MvPolynomial.algHom_ext
        intro j
        change (path (X j)).eval t = eval (fun l => t ^ k l * x l) (X j)
        simp [pathX] <;> ring
      exact DFunLike.congr_fun H v
    have hg0 : g.eval 0 = c := by
      simpa [c, fun j => (hk j).ne', Pi.zero_def] using hg 0
    have hg1 : g.eval 1 = eval x v := by simpa using hg 1
    have hd : g.degree = 0 := by
      by_contra hn
      obtain ⟨t, ht⟩ := IsAlgClosed.exists_root g hn
      change g.eval t = 0 at ht
      have ht0 : t ≠ 0 := by
        rintro rfl
        exact hc (hg0.symm.trans ht)
      have H := congrArg (eval x) (hscale t)
      simp only [map_mul, eval_C, hTE, ← hg t, ht, mul_zero] at H
      exact (mul_ne_zero (pow_ne_zero _ ht0) hx) H
    have hz : g.natDegree = 0 := by simp [Polynomial.natDegree, hd]
    calc
      eval x v = g.eval 1 := hg1.symm
      _ = g.eval 0 := by rw [Polynomial.eq_C_of_natDegree_eq_zero hz]; simp
      _ = c := hg0
  have hprod : v * (v - C c) = 0 := by
    apply MvPolynomial.funext
    intro x
    simp only [map_mul, map_sub, eval_C, map_zero]
    by_cases hz : eval x v = 0
    · simp [hz]
    · simp [hval x hz]
  have hv : D (X i) = C c := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp hprod).resolve_left
    intro hz
    apply hc
    change eval (0 : Fin (n + 1) → ℂ) v = 0
    rw [hz, map_zero]

  let p : R := C c⁻¹ * X i
  have hDp : D p = 1 := by
    change D (C c⁻¹ * X i) = 1
    rw [hmul, hC, zero_mul, zero_add, hv, ← map_mul, inv_mul_cancel₀ hc, map_one]
  let q := e.symm p - Polynomial.X
  have hdq : Polynomial.derivative q = 0 := by
    have hp : Polynomial.derivative (e.symm p) = 1 := by
      apply e.injective
      simpa only [map_one] using hDp
    simp [q, Polynomial.derivative_sub, hp]

  let ι : A →+* R := e.toAlgHom.toRingHom.comp Polynomial.C
  have hι : Function.Injective ι := e.injective.comp Polynomial.C_injective
  have hdm : Polynomial.derivative (q.map ι) = 0 := by
    ext j : 1
    have H := congrArg ι (congrArg (fun z : Polynomial A => z.coeff j) hdq)
    simpa [Polynomial.coeff_derivative] using H
  have hqmap : q.map ι = (Polynomial.C (q.coeff 0)).map ι := by
    simpa only [Polynomial.map_C, Polynomial.coeff_map] using
      (Polynomial.eq_C_of_derivative_eq_zero hdm)
  have hq : q = Polynomial.C (q.coeff 0) := by
    ext j : 1
    apply hι
    simpa only [Polynomial.coeff_map] using
      congrArg (fun z : Polynomial R => z.coeff j) hqmap
  change e.symm p - Polynomial.X = Polynomial.C (q.coeff 0) at hq
  have hx : Polynomial.X + Polynomial.C (q.coeff 0) = e.symm p := by
    linear_combination -hq
  let E := ((Polynomial.algEquivAevalXAddC (q.coeff 0)).restrictScalars ℂ).trans e
  apply cancellation_of_quadratic_slice n A E
  have hE : E Polynomial.X = p := by
    change e (Polynomial.algEquivAevalXAddC (q.coeff 0) Polynomial.X) = p
    rw [Polynomial.algEquivAevalXAddC_apply, Polynomial.aeval_X, hx, e.apply_symm_apply]
  rw [hE]
  change (C c⁻¹ * X i : R).totalDegree ≤ 2
  exact (totalDegree_mul _ _).trans (by simp)
```

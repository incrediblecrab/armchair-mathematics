```lean
open MvPolynomial

private theorem tangent_unit_constant {ι : Type} (u : MvPolynomial ι ℂ)
    (hu : IsUnit u) : u = C (eval 0 u) := by
  classical
  apply MvPolynomial.funext
  intro y
  let F : MvPolynomial ι ℂ →ₐ[ℂ] Polynomial ℂ :=
    aeval fun i => Polynomial.C (y i) * Polynomial.X
  have hC (c : ℂ) : F (C c) = Polynomial.C c := F.commutes c
  have hX (i : ι) : F (X i) = Polynomial.C (y i) * Polynomial.X := aeval_X _ _
  have hF (t : ℂ) (p : MvPolynomial ι ℂ) :
      (F p).eval t = eval (fun i => y i * t) p := by
    induction p using MvPolynomial.induction_on with
    | C c => simp [hC]
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp, hX]
  obtain ⟨z, hz⟩ := hu.map F
  have hm : (z : Polynomial ℂ) * (↑(z⁻¹) : Polynomial ℂ) = 1 := z.mul_inv
  have hn := Polynomial.natDegree_mul z.ne_zero (z⁻¹).ne_zero
  rw [hm, Polynomial.natDegree_one] at hn
  have hz0 : (F u).natDegree = 0 := by rw [← hz]; omega
  have he := Polynomial.eq_C_of_natDegree_eq_zero hz0
  have h01 : (F u).eval 1 = (F u).eval 0 := by rw [he]; simp
  simpa [hF] using h01

set_option maxHeartbeats 3200000 in
theorem cancellation_of_tangent_linear_parts
    (n : ℕ) (A : Type) [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ)
    (x : Fin (n + 1) → ℂ)
    (h : ∀ a : A, ∃ b : A,
      (∑ i, C (eval x (pderiv i (e (Polynomial.C a)))) * X i) =
        e (Polynomial.C b)) :
    Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) := by
  classical
  let s := e Polynomial.X
  let D := fun p : MvPolynomial (Fin (n + 1)) ℂ =>
    e (Polynomial.derivative (e.symm p))
  have hc (c : ℂ) : D (C c) = 0 := by
    change e (Polynomial.derivative (e.symm (algebraMap ℂ _ c))) = 0
    rw [AlgEquiv.commutes]
    simp [Polynomial.algebraMap_apply]
  have chain (q : MvPolynomial (Fin (n + 1)) ℂ) :
      D q = ∑ i, D (X i) * pderiv i q :=
    qc_chain (AlgHom.id ℂ _) D hc (by intro p r; simp [D])
      (by
        intro p r
        change D (p * r) = D p * r + p * D r
        simp only [D, map_mul, Polynomial.derivative_mul, map_add,
          e.apply_symm_apply] <;> ring) q
  have hDs : D s = 1 := by simp [D, s]
  let T := fun q : MvPolynomial (Fin (n + 1)) ℂ =>
    ∑ i, D (X i) * C (eval x (pderiv i q))
  have tbase (a : A) : T (e (Polynomial.C a)) = 0 := by
    obtain ⟨b, hb⟩ := h a
    let l := fun j => eval x (pderiv j (e (Polynomial.C a)))
    change rfLin l = e (Polynomial.C b) at hb
    have hh := chain (rfLin l)
    simp only [rfLin_pd] at hh
    change D (rfLin l) = T (e (Polynomial.C a)) at hh
    rw [← hh, hb]
    simp [D]
  have tX (i : Fin (n + 1)) : T (X i) = D (X i) := by
    simp [T, pderiv_X, Pi.single_apply, apply_ite]
  have tadd (p q : MvPolynomial (Fin (n + 1)) ℂ) :
      T (p + q) = T p + T q := by
    simp [T, mul_add, Finset.sum_add_distrib]
  have tmul (p q : MvPolynomial (Fin (n + 1)) ℂ) :
      T (p * q) = T p * C (eval x q) + T q * C (eval x p) := by
    simp only [T, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
    ring
  have factor (q : Polynomial A) :
      T (e q) = C (eval x (e q.derivative)) * T s := by
    have step (p : Polynomial A)
        (hp : T (e p) = C (eval x (e p.derivative)) * T s) :
        T (e (p * Polynomial.X)) =
          C (eval x (e (Polynomial.derivative (p * Polynomial.X)))) * T s := by
      rw [map_mul, tmul, hp]
      simp only [s, Polynomial.derivative_mul, Polynomial.derivative_X, mul_one,
        one_mul, map_add, map_mul] <;> ring
    induction q using Polynomial.induction_on with
    | C c => simp only [tbase, Polynomial.derivative_C, map_zero, zero_mul]
    | add p q hp hq =>
      simp only [Polynomial.derivative_add, map_add, tadd, hp, hq, add_mul]
    | monomial k a ih => simpa only [pow_succ, ← mul_assoc] using step _ ih
  let v := fun i : Fin (n + 1) => eval x (D (X i))
  have di (i : Fin (n + 1)) : D (X i) = C (v i) * T s := by
    have hi := factor (e.symm (X i))
    rw [e.apply_symm_apply, tX] at hi
    exact hi
  let dir := ∑ i, C (v i) * pderiv i s
  have hprod : dir * T s = 1 := by
    calc
      _ = ∑ i, (C (v i) * T s) * pderiv i s := by
        simp only [dir, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => mul_right_comm _ _ _
      _ = ∑ i, D (X i) * pderiv i s :=
        Finset.sum_congr rfl fun i _ => congrArg (· * pderiv i s) (di i).symm
      _ = D s := (chain s).symm
      _ = 1 := hDs
  have hu : IsUnit dir := ⟨⟨dir, T s, hprod, (mul_comm _ _).trans hprod⟩, rfl⟩
  have hxdir : eval x dir = 1 := by
    simpa only [dir, v, map_sum, map_mul, eval_C, map_one] using
      congrArg (eval x) ((chain s).symm.trans hDs)
  have hz := tangent_unit_constant dir hu
  have h0 : eval 0 dir = 1 := by
    simpa only [hxdir, eval_C] using (congrArg (eval x) hz).symm
  have hd : dir = 1 := hz.trans (by rw [h0, map_one])
  obtain ⟨E, hE⟩ := qc_rectify s v hd
  exact qc_descend (e.trans E) hE
```

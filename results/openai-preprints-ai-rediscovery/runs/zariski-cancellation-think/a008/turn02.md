```lean
open MvPolynomial

private noncomputable def dilScale : Polynomial ℂ →ₐ[ℂ] Polynomial ℂ :=
  Polynomial.aeval (Polynomial.C 2 * Polynomial.X)

private theorem dilScale_C (c : ℂ) : dilScale (Polynomial.C c) = Polynomial.C c :=
  Polynomial.aeval_C _ _

private theorem dilScale_X : dilScale Polynomial.X = Polynomial.C 2 * Polynomial.X :=
  Polynomial.aeval_X _

private theorem dilScale_coeff (p : Polynomial ℂ) :
    ∀ j : ℕ, (dilScale p).coeff j = 2 ^ j * p.coeff j := by
  have step (r : Polynomial ℂ)
      (hr : ∀ j : ℕ, (dilScale r).coeff j = 2 ^ j * r.coeff j) :
      ∀ j : ℕ, (dilScale (r * Polynomial.X)).coeff j =
        2 ^ j * (r * Polynomial.X).coeff j := by
    have he : dilScale (r * Polynomial.X) =
        (Polynomial.C 2 * dilScale r) * Polynomial.X := by
      rw [map_mul, dilScale_X]
      ring
    intro j
    rw [he]
    cases j <;> simp [Polynomial.coeff_mul_X, Polynomial.coeff_C_mul, hr, pow_succ] <;> ring
  induction p using Polynomial.induction_on with
  | C c =>
    intro j
    cases j <;> simp [dilScale_C, Polynomial.coeff_C]
  | add p q hp hq =>
    intro j
    simp only [map_add, Polynomial.coeff_add, hp, hq, mul_add]
  | monomial n a ih =>
    simpa only [pow_succ, ← mul_assoc] using step _ ih

private theorem dil_line_rigidity (p m : Polynomial ℂ) (a : ℂ)
    (ha : a ≠ 0) (h0 : p.coeff 0 ≠ 0)
    (he : Polynomial.C a * p = m * dilScale p) : p.natDegree = 0 := by
  have hp : p ≠ 0 := by rintro rfl; simp at h0
  have hl : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hs : (dilScale p).coeff p.natDegree ≠ 0 := by
    rw [dilScale_coeff]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hl
  have ha' : Polynomial.C a ≠ 0 := by simpa using ha
  have hm : m ≠ 0 := by
    intro hz
    exact (mul_ne_zero ha' hp) (by simpa [hz] using he)
  have hp' : dilScale p ≠ 0 := by intro hz; simp [hz] at hs
  have hd := congrArg Polynomial.natDegree he
  rw [Polynomial.natDegree_mul ha' hp, Polynomial.natDegree_C, zero_add,
    Polynomial.natDegree_mul hm hp'] at hd
  have hle := Polynomial.le_natDegree_of_ne_zero hs
  have hm0 : m.natDegree = 0 := by omega
  have he' : Polynomial.C a * p = Polynomial.C (m.coeff 0) * dilScale p :=
    he.trans (congrArg (fun z => z * dilScale p) (Polynomial.eq_C_of_natDegree_eq_zero hm0))
  have hc (j : ℕ) : a * p.coeff j = m.coeff 0 * (2 ^ j * p.coeff j) := by
    simpa only [Polynomial.coeff_C_mul, dilScale_coeff] using
      congrArg (fun z : Polynomial ℂ => z.coeff j) he'
  have ha0 : a = m.coeff 0 := mul_right_cancel₀ h0 (by simpa using hc 0)
  have ht : (1 : ℂ) = 2 ^ p.natDegree := by
    apply mul_right_cancel₀ hl
    apply mul_left_cancel₀ ha
    simpa only [one_mul, ← ha0] using hc p.natDegree
  by_contra hn
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [hk, pow_succ] at ht
  have hnat : (1 : ℕ) = 2 ^ k * 2 := by exact_mod_cast ht
  omega

theorem cancellation_of_single_weighted_dilation
    (n : ℕ) (A : Type) [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ)
    (k : Fin (n + 1) → ℕ) (hk : ∀ i, 0 < k i)
    (hstable : ∀ a : A, ∃ b : A,
      (MvPolynomial.aeval (fun i => C ((2 : ℂ) ^ k i) * X i)) (e (Polynomial.C a)) =
        e (Polynomial.C b)) :
    Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) := by
  classical
  let R := MvPolynomial (Fin (n + 1)) ℂ
  let T : R →ₐ[ℂ] R := aeval fun i => C ((2 : ℂ) ^ k i) * X i
  let D : R → R := fun p => e (Polynomial.derivative (e.symm p))
  let m := D (T (e Polynomial.X))
  have TX (i : Fin (n + 1)) : T (X i) = C ((2 : ℂ) ^ k i) * X i := aeval_X _ _
  have De (p : Polynomial A) : D (e p) = e (Polynomial.derivative p) := by simp [D]
  have Ds : D (e Polynomial.X) = 1 := by simp [De]
  have DC (c : ℂ) : D (C c) = 0 := by
    change e (Polynomial.derivative (e.symm (algebraMap ℂ R c))) = 0
    rw [AlgEquiv.commutes]
    simp [Polynomial.algebraMap_apply]
  have Da (p q : R) : D (p + q) = D p + D q := by simp [D]
  have Dm (p q : R) : D (p * q) = D p * q + p * D q := by
    simp [D, Polynomial.derivative_mul, mul_comm, add_comm]
  have chain (p : Polynomial A) : D (T (e p)) = m * T (D (e p)) := by
    have step (r : Polynomial A) (hr : D (T (e r)) = m * T (D (e r))) :
        D (T (e (r * Polynomial.X))) = m * T (D (e (r * Polynomial.X))) := by
      simp only [map_mul, Dm, hr, Ds, mul_one, map_add]
      dsimp only [m]
      ring
    induction p using Polynomial.induction_on with
    | C c =>
      obtain ⟨b, hb⟩ := hstable c
      change T (e (Polynomial.C c)) = e (Polynomial.C b) at hb
      simp only [hb, De, Polynomial.derivative_C, map_zero, mul_zero]
    | add p q hp hq =>
      simp only [map_add, Da, hp, hq, mul_add]
    | monomial j a ih =>
      simpa only [pow_succ, ← mul_assoc] using step _ ih
  have hsemi (p : R) : D (T p) = m * T (D p) := by
    simpa only [e.apply_symm_apply] using chain (e.symm p)
  have eigen (i : Fin (n + 1)) :
      C ((2 : ℂ) ^ k i) * D (X i) = m * T (D (X i)) := by
    rw [← hsemi, TX, Dm, DC, zero_mul, zero_add]
  obtain ⟨i, hi⟩ : ∃ i : Fin (n + 1), eval (0 : Fin (n + 1) → ℂ) (D (X i)) ≠ 0 := by
    by_contra! hz
    have h := qc_chain (AlgHom.id ℂ R) D DC Da Dm (e Polynomial.X)
    have h' := congrArg (eval (0 : Fin (n + 1) → ℂ)) h
    have hz' (j : Fin (n + 1)) : constantCoeff (D (X j)) = 0 := by
      simpa using hz j
    simp [Ds, map_sum, hz'] at h'
  let c := eval (0 : Fin (n + 1) → ℂ) (D (X i))
  have hdi : D (X i) = C c := by
    apply MvPolynomial.funext
    intro x
    rw [eval_C]
    let F : R →ₐ[ℂ] Polynomial ℂ :=
      aeval fun j => Polynomial.C (x j) * Polynomial.X ^ k j
    have FC (b : ℂ) : F (C b) = Polynomial.C b := F.commutes b
    have FX (j : Fin (n + 1)) :
        F (X j) = Polynomial.C (x j) * Polynomial.X ^ k j := aeval_X _ _
    have hFT : F.comp T = dilScale.comp F := by
      apply MvPolynomial.algHom_ext
      intro j
      change F (T (X j)) = dilScale (F (X j))
      simp only [TX, map_mul, FX, FC, map_pow, dilScale_C, dilScale_X, mul_pow]
      ring
    have ft (p : R) : F (T p) = dilScale (F p) := DFunLike.congr_fun hFT p
    have spec (u : ℂ) (p : R) :
        (F p).eval u = eval (fun j => x j * u ^ k j) p := by
      induction p using MvPolynomial.induction_on with
      | C b => simp [FC]
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p j hp => simp [map_mul, FX, hp]
    have hz : (fun j => x j * (0 : ℂ) ^ k j) = 0 := by
      funext j
      simp [(hk j).ne']
    have h0 : (F (D (X i))).coeff 0 ≠ 0 := by
      have h : (F (D (X i))).eval 0 ≠ 0 := by rw [spec, hz]; exact hi
      have hcoeff : (F (D (X i))).coeff 0 = (F (D (X i))).eval 0 := by
        first
        | exact Polynomial.coeff_zero_eq_eval_zero _
        | exact?
        | symm; exact?
      rwa [hcoeff]
    have hd := dil_line_rigidity (F (D (X i))) (F m) ((2 : ℂ) ^ k i)
      (pow_ne_zero _ (by norm_num)) h0 (by
        simpa only [map_mul, FC, ft] using congrArg F (eigen i))
    have hsame : (F (D (X i))).eval 1 = (F (D (X i))).eval 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd] <;> simp
    simpa only [spec, hz, one_pow, mul_one, c] using hsame
  let v : R := C c⁻¹ * X i
  have hv : Polynomial.derivative (e.symm v) = 1 := by
    apply e.injective
    rw [map_one]
    change D v = 1
    simp only [v, Dm, DC, hdi, zero_mul, zero_add, ← map_mul,
      inv_mul_cancel₀ (show c ≠ 0 from hi), map_one]
  let q := e.symm v - Polynomial.X
  have hq : Polynomial.derivative q = 0 := by simp [q, Polynomial.derivative_sub, hv]
  have he : e.symm v = Polynomial.X + Polynomial.C (q.coeff 0) := by
    let ι : A →+* R := e.toAlgHom.toRingHom.comp Polynomial.C
    have hι : Function.Injective ι := by
      intro a b hab
      have hC : Polynomial.C a = Polynomial.C b := e.injective hab
      simpa only [Polynomial.coeff_C_zero] using
        congrArg (fun z : Polynomial A => z.coeff 0) hC
    have hd : Polynomial.derivative (q.map ι) = 0 := by
      calc
        _ = (Polynomial.derivative q).map ι := by
          apply Polynomial.ext
          intro j
          simp [Polynomial.coeff_derivative]
        _ = 0 := by simp [hq]
    have hmap : q.map ι = (Polynomial.C (q.coeff 0)).map ι := by
      simpa only [Polynomial.map_C, Polynomial.coeff_map] using
        Polynomial.eq_C_of_derivative_eq_zero hd
    have h : q = Polynomial.C (q.coeff 0) := by
      apply Polynomial.ext
      intro j
      apply hι
      simpa only [Polynomial.coeff_map] using
        congrArg (fun z : Polynomial R => z.coeff j) hmap
    change e.symm v - Polynomial.X = Polynomial.C (q.coeff 0) at h
    linear_combination h
  let E := ((Polynomial.algEquivAevalXAddC (q.coeff 0)).restrictScalars ℂ).trans e
  apply cancellation_of_quadratic_slice n A E
  have hE : E Polynomial.X = v := by
    change e (Polynomial.algEquivAevalXAddC (q.coeff 0) Polynomial.X) = v
    rw [Polynomial.algEquivAevalXAddC_apply, Polynomial.aeval_X, ← he, e.apply_symm_apply]
  rw [hE]
  exact (totalDegree_mul _ _).trans (by simp)
```

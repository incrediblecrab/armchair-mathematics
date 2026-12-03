```lean
open MvPolynomial

private theorem pl_chain {B R : Type*} [CommRing B] [CommRing R] [Algebra B R]
    (δ : Derivation B R R) (h : R) (F : Polynomial B) :
    δ (Polynomial.aeval h F) = δ h * Polynomial.aeval h F.derivative := by
  let good := fun G : Polynomial B =>
    δ (Polynomial.aeval h G) = δ h * Polynomial.aeval h G.derivative
  have hc (b : B) : good (Polynomial.C b) := by simp [good]
  have hx : good Polynomial.X := by simp [good]
  have hm {G H : Polynomial B} (hg : good G) (hh : good H) : good (G * H) := by
    dsimp only [good] at *
    rw [map_mul, Derivation.leibniz, hg, hh, Polynomial.derivative_mul]
    simp only [map_add, map_mul, smul_eq_mul]
    ring
  have hpow (k : ℕ) : good (Polynomial.X ^ k) := by
    induction k with
    | zero => simpa using hc 1
    | succ k ih => simpa [pow_succ] using hm ih hx
  induction F using Polynomial.induction_on' with
  | add G H hg hh => simp [hg, hh, mul_add]
  | monomial n b =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    exact hm (hc b) (hpow n)

private theorem pc_constant {T : Type*} [CommRing T]
    (u : ℕ → T) (hu : ∀ k : ℕ, u k * ((k : T) + 1) = 1)
    (F : Polynomial T) (hd : F.derivative = 0) : F = Polynomial.C (F.coeff 0) := by
  ext k
  cases k with
  | zero => simp
  | succ k =>
    have H := congrArg (fun G : Polynomial T => G.coeff k) hd
    change F.derivative.coeff k = 0 at H
    rw [Polynomial.coeff_derivative] at H
    rw [Polynomial.coeff_C_succ]
    calc
      F.coeff (k + 1) = F.coeff (k + 1) * (((k : T) + 1) * u k) := by
        rw [mul_comm ((k : T) + 1), hu, mul_one]
      _ = 0 := by rw [← mul_assoc, H, zero_mul]

private theorem pc_injective {B : Type*} [CommRing B]
    (u : ℕ → B) (hu : ∀ k : ℕ, u k * ((k : B) + 1) = 1)
    (s h : MvPolynomial (Fin 2) B)
    (hj : pderiv 0 s * pderiv 1 h - pderiv 1 s * pderiv 0 h = 1) :
    Function.Injective (Polynomial.aeval (R := B) h) := by
  have vanish (n : ℕ) : ∀ F : Polynomial B, F.natDegree = n →
      Polynomial.aeval h F = 0 → F = 0 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro F hn hz
      have hd : Polynomial.aeval h F.derivative = 0 := by
        calc
          _ = (pderiv 0 s * pderiv 1 h - pderiv 1 s * pderiv 0 h) *
                Polynomial.aeval h F.derivative := by rw [hj, one_mul]
          _ = pderiv 0 s * pderiv 1 (Polynomial.aeval h F) -
                pderiv 1 s * pderiv 0 (Polynomial.aeval h F) := by
            rw [pl_chain, pl_chain]
            ring
          _ = 0 := by simp [hz]
      have hder : F.derivative = 0 := by
        by_cases H : F.natDegree = 0
        · obtain ⟨b, rfl⟩ := Polynomial.natDegree_eq_zero.mp H
          simp
        · exact ih _ (hn ▸ Polynomial.natDegree_derivative_lt H) _ rfl hd
      have hc := pc_constant u hu F hder
      have H := (congrArg (Polynomial.aeval h) hc).symm.trans hz
      change C (F.coeff 0) = (0 : MvPolynomial (Fin 2) B) at H
      have H0 : F.coeff 0 = 0 := by
        simpa using congrArg (constantCoeff : MvPolynomial (Fin 2) B →+* B) H
      exact hc.trans (by rw [H0, map_zero])
  intro F G hFG
  exact sub_eq_zero.mp (vanish _ (F - G) rfl (by rw [map_sub, hFG, sub_self]))

private theorem pc_extract {B A : Type*} [CommRing B] [CommRing A] [Algebra B A]
    (u : ℕ → B) (hu : ∀ k : ℕ, u k * ((k : B) + 1) = 1)
    (e : Polynomial A ≃ₐ[B] MvPolynomial (Fin 2) B)
    (s h : MvPolynomial (Fin 2) B)
    (hj : pderiv 0 s * pderiv 1 h - pderiv 1 s * pderiv 0 h = 1)
    (hk : ∀ f : MvPolynomial (Fin 2) B, e (Polynomial.derivative (e.symm f)) = 0 ↔
      ∃ F : Polynomial B, f = Polynomial.aeval h F) :
    Nonempty (A ≃ₐ[B] Polynomial B) := by
  let y := (e.symm h).coeff 0
  let m : A →ₐ[B] MvPolynomial (Fin 2) B := e.toAlgHom.comp Polynomial.CAlgHom
  have hm : Function.Injective m := e.injective.comp Polynomial.C_injective
  have hd := (hk h).mpr ⟨Polynomial.X, (Polynomial.aeval_X h).symm⟩
  have hd' : (e.symm h).derivative = 0 := e.injective (hd.trans (map_zero e).symm)
  have hc : e.symm h = Polynomial.C y := pc_constant (fun k => algebraMap B A (u k))
    (fun k => by simpa using congrArg (algebraMap B A) (hu k)) _ hd'
  have hy : m y = h := by
    change e (Polynomial.C y) = h
    rw [← hc, e.apply_symm_apply]
  have comm (F : Polynomial B) : m (Polynomial.aeval y F) = Polynomial.aeval h F := by
    induction F using Polynomial.induction_on' with
    | add F G hF hG => simp [hF, hG]
    | monomial n b => simp [← Polynomial.C_mul_X_pow_eq_monomial, hy, AlgHom.commutes]
  refine ⟨(AlgEquiv.ofBijective (Polynomial.aeval y) ⟨?_, ?_⟩).symm⟩
  · intro F G H
    exact pc_injective u hu s h hj
      ((comm F).symm.trans ((congrArg m H).trans (comm G)))
  · intro a
    obtain ⟨F, hF⟩ := (hk (m a)).mp (by
      change e (Polynomial.derivative (e.symm (e (Polynomial.C a)))) = 0
      simp)
    exact ⟨F, hm ((comm F).trans hF.symm)⟩
```

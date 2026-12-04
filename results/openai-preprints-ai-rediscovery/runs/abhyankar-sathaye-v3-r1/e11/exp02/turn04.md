```lean
open MvPolynomial
open scoped Polynomial

-- Membership of a chart coordinate in the contraction of (D^e) is
-- necessary and sufficient for dividing that coordinate alone by D^e.
theorem mixed_power_repair_iff {k R : Type*} [Field k] [CommRing R] [Algebra k R]
    {m : ℕ} (b : MvPolynomial (Fin m) k →ₐ[k] R)
    (ρ : R →ₐ[k] MvPolynomial (Fin m) k) (hs : ∀ a, ρ (b a) = a)
    (σ : MvPolynomial (Fin m) k ≃ₐ[k] MvPolynomial (Fin m) k)
    (i : Fin m) (D : R) (hD : ρ D = 1) (e : ℕ) :
    D^e ∣ b (σ (X i)) ↔
      ∃ b' : MvPolynomial (Fin m) k →ₐ[k] R,
        (∀ a, ρ (b' a) = a) ∧
        (∀ j, j ≠ i → b' (σ (X j)) = b (σ (X j))) ∧
        b (σ (X i)) = D^e * b' (σ (X i)) := by
  classical
  constructor
  · rintro ⟨v, hv⟩
    have hr : σ (X i) = ρ v := by
      simpa only [hs, map_mul, map_pow, hD, one_pow, one_mul] using congrArg ρ hv
    let vals (j : Fin m) := if j = i then v else b (σ (X j))
    let t : MvPolynomial (Fin m) k →ₐ[k] R := aeval vals
    have tx (j : Fin m) : t (X j) = vals j := aeval_X _ _
    have ht : ρ.comp t = σ.toAlgHom := by
      apply MvPolynomial.algHom_ext
      intro j
      change ρ (t (X j)) = σ (X j)
      by_cases hj : j = i
      · subst j
        simpa [tx, vals] using hr.symm
      · simp [tx, vals, hj, hs]
    let b' := t.comp σ.symm.toAlgHom
    have hb' (j : Fin m) : b' (σ (X j)) = vals j := by
      change t (σ.symm (σ (X j))) = vals j
      rw [AlgEquiv.symm_apply_apply, tx]
    refine ⟨b', fun a => ?_, fun j hj => ?_, ?_⟩
    · exact (DFunLike.congr_fun ht (σ.symm a)).trans (σ.apply_symm_apply a)
    · simp [hb', vals, hj]
    · simpa only [hb', vals, if_pos rfl] using hv
  · rintro ⟨b', _, _, hv⟩
    exact ⟨_, hv⟩

theorem mixed_repair_degree_saving {k ι : Type*} [Field k]
    (D v : MvPolynomial ι k) (hD : D ≠ 0) (hv : v ≠ 0) (e : ℕ) :
    (D^e * v).totalDegree = e * D.totalDegree + v.totalDegree := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ', mul_assoc, totalDegree_mul_of_isDomain hD
      (mul_ne_zero (pow_ne_zero e hD) hv), ih, Nat.succ_mul]
    omega

-- In the Laurent parameter U from turn 1, the old F=z is Z(U).
-- No rational function of Z(U) equals U, even allowing arbitrary
-- coefficients in the generic base field K.
theorem mixed_old_chart_not_birational {K : Type*} [Field K]
    (h : K) (hh : h ≠ 0) (p q : K[X]) (hp : p ≠ 0) :
    let Z : K[X] := (Polynomial.X - Polynomial.C 1) * Polynomial.X^4 *
      Polynomial.C (h⁻¹ ^ 2)
    Polynomial.X * p.comp Z ≠ q.comp Z := by
  let Z : K[X] := (Polynomial.X - Polynomial.C 1) * Polynomial.X^4 *
    Polynomial.C (h⁻¹ ^ 2)
  change Polynomial.X * p.comp Z ≠ q.comp Z
  have ha := Polynomial.X_sub_C_ne_zero (1 : K)
  have hb : (Polynomial.X : K[X])^4 ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  have hc : (Polynomial.C (h⁻¹ ^ 2) : K[X]) ≠ 0 :=
    Polynomial.C_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero hh))
  have hz : Z.natDegree = 5 := by
    rw [show Z = _ from rfl, Polynomial.natDegree_mul (mul_ne_zero ha hb) hc,
      Polynomial.natDegree_mul ha hb, Polynomial.natDegree_pow]
    simp
  have hn : p.comp Z ≠ 0 := by
    intro he
    by_cases h0 : p.natDegree = 0
    · have hC := Polynomial.eq_C_of_natDegree_eq_zero h0
      rw [hC, Polynomial.C_comp] at he
      exact hp (hC.trans he)
    · have hd := congrArg Polynomial.natDegree he
      rw [Polynomial.natDegree_comp, hz, Polynomial.natDegree_zero] at hd
      omega
  intro he
  have hd := congrArg Polynomial.natDegree he
  rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hn, Polynomial.natDegree_X,
    Polynomial.natDegree_comp, Polynomial.natDegree_comp, hz] at hd
  omega
```

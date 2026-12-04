```lean
open MvPolynomial

private theorem se_section_chain {m : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R]
    (b : MvPolynomial (Fin m) ℂ →ₐ[ℂ] R) (D : Derivation ℂ R R)
    (p : MvPolynomial (Fin m) ℂ) :
    D (b p) = ∑ k, b (pderiv k p) * D (b (X k)) := by
  classical
  have hx (i : Fin m) :
      (∑ k, b (pderiv k (X i)) * D (b (X k))) = D (b (X i)) := by
    rw [Finset.sum_eq_single i]
    · simp [MvPolynomial.pderiv_X]
    · intro k _ hki
      simp [MvPolynomial.pderiv_X, Ne.symm hki]
    · simp
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hb : b (C a) = algebraMap ℂ R a := b.commutes a
    simp [hb]
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul,
      Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hx]

noncomputable def seSectionMatrix {m : ℕ} (F : MvPolynomial (Fin (m+1)) ℂ)
    (b : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin (m+1)) ℂ) :
    Matrix (Fin (m+1)) (Fin (m+1)) (MvPolynomial (Fin (m+1)) ℂ) :=
  fun i j => Fin.cases (pderiv j F) (fun k => pderiv j (b (X k))) i

theorem se_section_jacobian_residue {m : ℕ} (F : MvPolynomial (Fin (m+1)) ℂ)
    (e : (MvPolynomial (Fin (m+1)) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin m) ℂ)
    (b : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin (m+1)) ℂ)
    (hsec : ∀ s, e (Ideal.Quotient.mk (Ideal.span {F}) (b s)) = s) :
    ∃ c : ℂ, c ≠ 0 ∧ F ∣ (seSectionMatrix F b).det - C c := by
  classical
  let R := MvPolynomial (Fin (m+1)) ℂ
  let A := MvPolynomial (Fin m) ℂ
  let ρ : R →ₐ[ℂ] A := e.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ (Ideal.span {F}))
  have ker (p q : R) : ρ p = ρ q ↔ F ∣ p-q := by
    change e (Ideal.Quotient.mk _ p) = e (Ideal.Quotient.mk _ q) ↔ _
    rw [e.injective.eq_iff, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  have hF : ρ F = 0 := by
    change e (Ideal.Quotient.mk _ F) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton F)), map_zero]
  let g (i : Fin (m+1)) := ρ (X i)
  have div (i : Fin (m+1)) : F ∣ X i - b (g i) := (ker _ _).mp (hsec _).symm
  choose u hu using div
  let B : Matrix (Fin (m+1)) (Fin (m+1)) A :=
    fun i j => Fin.cases (ρ (u i)) (fun k => ρ (b (pderiv k (g i)))) j
  let J := seSectionMatrix F b
  have hinv : B * ρ.toRingHom.mapMatrix J = 1 := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    change ρ (u i) * ρ (pderiv j F) +
      (∑ k, ρ (b (pderiv k (g i))) * ρ (pderiv j (b (X k)))) =
      (1 : Matrix (Fin (m+1)) (Fin (m+1)) A) i j
    have H := congrArg (fun p : R => ρ (pderiv j p)) (hu i)
    change ρ (pderiv j (X i - b (g i))) = ρ (pderiv j (F * u i)) at H
    rw [map_sub, se_section_chain b (pderiv j) (g i), Derivation.leibniz] at H
    simp only [map_sub, map_sum, smul_eq_mul, map_mul, map_add, hF, zero_mul, zero_add] at H
    rw [← H, sub_add_cancel]
    by_cases hij : i = j
    · subst j
      simp [MvPolynomial.pderiv_X]
    · simp [MvPolynomial.pderiv_X, Matrix.one_apply, hij, Ne.symm hij]
  have hdet := congrArg Matrix.det hinv
  rw [Matrix.det_mul, ← RingHom.map_det, Matrix.det_one] at hdet
  have he : B.det * ρ J.det = 1 := hdet
  obtain ⟨ha, hd⟩ := isUnit_iff_totalDegree_of_isReduced.mp
    (isUnit_of_mul_isUnit_right (he.symm ▸ isUnit_one))
  exact ⟨_, isUnit_iff_ne_zero.mp ha, (ker _ _).mp
    ((totalDegree_eq_zero_iff_eq_C.mp hd).trans (ρ.commutes _).symm)⟩

theorem se_section_transverse_derivation {m : ℕ} (F : MvPolynomial (Fin (m+1)) ℂ)
    (e : (MvPolynomial (Fin (m+1)) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin m) ℂ)
    (b : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin (m+1)) ℂ)
    (hsec : ∀ s, e (Ideal.Quotient.mk (Ideal.span {F}) (b s)) = s) :
    ∃ (D : Derivation ℂ (MvPolynomial (Fin (m+1)) ℂ) (MvPolynomial (Fin (m+1)) ℂ))
        (c : ℂ), c ≠ 0 ∧ (∀ s, D (b s) = 0) ∧
          D F = (seSectionMatrix F b).det ∧ F ∣ D F - C c := by
  classical
  let R := MvPolynomial (Fin (m+1)) ℂ
  let J := seSectionMatrix F b
  let row : Fin (m+1) → R := Fin.cases F (fun k => b (X k))
  have entry (i j : Fin (m+1)) : J i j = pderiv j (row i) := by
    refine Fin.cases ?_ (fun k => ?_) i <;> simp [J, seSectionMatrix, row]
  let D : Derivation ℂ R R := ∑ j, J.adjugate j 0 • pderiv j
  have sumD (s : Finset (Fin (m+1))) (r : R) :
      (∑ j ∈ s, J.adjugate j 0 • (pderiv j : Derivation ℂ R R)) r =
        ∑ j ∈ s, J.adjugate j 0 * pderiv j r := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj]
      exact congrArg (fun t : R => J.adjugate j 0 * pderiv j r + t) ih
  have action (i : Fin (m+1)) : D (row i) =
      (J.det • (1 : Matrix (Fin (m+1)) (Fin (m+1)) R)) i 0 := calc
    D (row i) = ∑ j, J.adjugate j 0 * pderiv j (row i) := sumD _ _
    _ = (J * J.adjugate) i 0 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun j _ => (mul_comm _ _).trans
        (congrArg (fun t : R => t * J.adjugate j 0) (entry i j).symm)
    _ = _ := congrArg (fun M : Matrix (Fin (m+1)) (Fin (m+1)) R => M i 0)
      (Matrix.mul_adjugate J)
  have dF : D F = J.det := by
    simpa [row, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using action 0
  have db (k : Fin m) : D (b (X k)) = 0 := by
    simpa [row, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using action k.succ
  obtain ⟨c, hc, hres⟩ := se_section_jacobian_residue F e b hsec
  refine ⟨D, c, hc, ?_, dF, dF.symm ▸ hres⟩
  intro s
  rw [se_section_chain b D s]
  simp [db]

theorem se_affine_of_filtered_residue {ι : Type*} (F G : MvPolynomial ι ℂ)
    (c : ℂ) (hres : F ∣ G - C c) (deg : MvPolynomial ι ℂ → ℕ)
    (hbound : deg (G - C c) ≤ deg F)
    (hmul : ∀ q, F * q ≠ 0 → deg (F*q) = deg F + deg q)
    (hzero : ∀ q, deg q = 0 → ∃ a : ℂ, q = C a) :
    ∃ a : ℂ, G = C c + C a * F := by
  obtain ⟨q,hq⟩ := hres
  by_cases hn : F*q = 0
  · rw [hn, sub_eq_zero] at hq
    exact ⟨0, by simpa using hq⟩
  rw [hq, hmul q hn] at hbound
  obtain ⟨a,ha⟩ := hzero q (by omega)
  exact ⟨a, by rw [ha] at hq; linear_combination hq⟩
```

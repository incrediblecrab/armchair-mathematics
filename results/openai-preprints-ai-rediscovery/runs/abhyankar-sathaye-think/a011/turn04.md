```lean
open MvPolynomial

local notation "Hcyl" =>
  (X 1 + (X 1)^2 * X 0 + (X 2)^2 + (X 3)^3 : MvPolynomial (Fin 5) ℂ)

set_option maxHeartbeats 800000 in
/-- Every nonzero displacement occurs between two points of the Russell cylinder.
Consequently no recovery tuple can factor, even just on the cylinder, through four
affine linear forms: take a common kernel direction of their linear parts. -/
theorem russell_recovery_secant_test (v : Fin 5 → ℂ) (hv : v ≠ 0) :
    ∃ a : Fin 5 → ℂ, eval a Hcyl = 0 ∧ eval (a + v) Hcyl = 0 ∧
      ∀ g : Fin 4 → MvPolynomial (Fin 5) ℂ,
        (∀ j, eval (a + v) (g j) = eval a (g j)) →
        ¬ ∃ p : Fin 5 → MvPolynomial (Fin 4) ℂ,
          ∀ i, Hcyl ∣ X i - MvPolynomial.aeval g (p i) := by
  classical
  let f (y x z w : ℂ) := x + x^2 * y + z^2 + w^3
  have readH (a : Fin 5 → ℂ) :
      eval a Hcyl = f (a 0) (a 1) (a 2) (a 3) := by
    simp only [f, map_add, map_mul, map_pow, MvPolynomial.eval_X]
  have pair (y x z w : ℂ) (h₀ : f y x z w = 0)
      (h₁ : f (y + v 0) (x + v 1) (z + v 2) (w + v 3) = 0) :
      ∃ a : Fin 5 → ℂ, eval a Hcyl = 0 ∧ eval (a + v) Hcyl = 0 := by
    let a : Fin 5 → ℂ := ![y, x, z, w, 0]
    exact ⟨a, (readH a).trans h₀, (readH (a + v)).trans h₁⟩
  obtain ⟨a, ha, hav⟩ :
      ∃ a : Fin 5 → ℂ, eval a Hcyl = 0 ∧ eval (a + v) Hcyl = 0 := by
    by_cases hx : v 1 = 0
    · by_cases hz : v 2 = 0
      · by_cases hw : v 3 = 0
        · exact pair 0 0 0 0 (by simp [f]) (by simp [f, hx, hz, hw])
        · -- On x = 1, translating w prescribes a quadratic equation for w.
          let q : Polynomial ℂ :=
            Polynomial.C (3 * v 3) * Polynomial.X^2 +
            Polynomial.C (3 * (v 3)^2) * Polynomial.X +
            Polynomial.C (v 0 + (v 3)^3)
          have hc : q.coeff 2 = 3 * v 3 := by
            simp [q, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X]
          have hn : q.natDegree ≠ 0 := by
            intro h
            have he := Polynomial.eq_C_of_natDegree_eq_zero (p := q) h
            have he' : q.coeff 2 = 0 :=
              (congrArg (fun t : Polynomial ℂ => t.coeff 2) he).trans (by simp)
            exact (mul_ne_zero (by norm_num : (3 : ℂ) ≠ 0) hw) (hc.symm.trans he')
          obtain ⟨w, hroot⟩ : ∃ w : ℂ, q.IsRoot w := by
            first
            | exact IsAlgClosed.exists_root q hn
            | exact (IsAlgClosed.splits q).exists_eval_eq_zero hn
            | by_contra hnone
              have emp : q.roots = 0 := by
                by_contra hne
                obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero hne
                exact hnone ⟨r, Polynomial.isRoot_of_mem_roots hr⟩
              have he : q = Polynomial.C q.leadingCoeff := by
                simpa [emp] using (IsAlgClosed.splits q).eq_prod_roots
              exact hn ((congrArg Polynomial.natDegree he).trans Polynomial.natDegree_C)
          have hr : 3 * v 3 * w^2 + 3 * (v 3)^2 * w + (v 0 + (v 3)^3) = 0 := by
            simpa only [Polynomial.IsRoot.def, q, Polynomial.eval_add, Polynomial.eval_mul,
              Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] using hroot
          refine pair (-(1 + w^3)) 1 0 w (by dsimp only [f]; ring) ?_
          simp only [f, hx, hz, add_zero, zero_add]
          linear_combination hr
      · let z := -(v 0 + (v 2)^2 + (v 3)^3) / (2 * v 2)
        refine pair (-(1 + z^2)) 1 z 0 (by dsimp only [f]; ring) ?_
        dsimp only [f, z]
        rw [hx]
        field_simp [hz] <;> ring
    · let y := -(v 1 + (v 2)^2 + (v 3)^3) / (v 1)^2 - v 0
      refine pair y 0 0 0 (by simp [f]) ?_
      dsimp only [f, y]
      field_simp [hx] <;> ring

  refine ⟨a, ha, hav, ?_⟩
  intro g hg
  rintro ⟨p, hp⟩
  let s := MvPolynomial.aeval g
  have agree (u : MvPolynomial (Fin 4) ℂ) :
      eval (a + v) (s u) = eval a (s u) := by
    induction u using MvPolynomial.induction_on with
    | C c =>
      have hc : s (C c) = C c := s.commutes c
      simp only [hc, MvPolynomial.eval_C]
    | add u t hu ht => simp only [map_add, hu, ht]
    | mul_X u i hu =>
      have hX : s (X i) = g i := MvPolynomial.aeval_X _ _
      simp only [map_mul, hX, hu, hg]
  have recover (b : Fin 5 → ℂ) (hb : eval b Hcyl = 0) (i : Fin 5) :
      b i = eval b (s (p i)) := by
    obtain ⟨d, hd⟩ := hp i
    simpa only [map_sub, map_mul, MvPolynomial.eval_X, hb, zero_mul, sub_eq_zero]
      using congrArg (eval b) hd
  have he : a + v = a := by
    funext i
    exact (recover _ hav i).trans ((agree (p i)).trans (recover _ ha i).symm)
  exact hv (add_left_cancel (show a + v = a + 0 from he.trans (add_zero a).symm))
```

```lean
open MvPolynomial in
/-- A necessary condition for a plane chart preserving the sixfold's trace
    `t = a*u + b*v`. The putative generators `U,V` are unrestricted. -/
theorem trace_preserving_chart_obstruction
    {R : Type} [CommRing R] [IsDomain R]
    (a b r : R) (ha : a ≠ 0) (hb : b ≠ 0)
    (hreg : ∀ c : R, a ∣ b * c → a ∣ c)
    (t U V : MvPolynomial (Fin 2) R)
    (ht : t = C a * X 0 + C b * X 1)
    (hrel : C a * U + C b * V = t + C r * t ^ 2)
    (hgen : Algebra.adjoin R ({t, U, V} : Set (MvPolynomial (Fin 2) R)) = ⊤) :
    ∃ m n : R, 2 * r = a * m + b * n := by
  classical
  let S := MvPolynomial (Fin 2) R
  let D := fun p : S => C b * pderiv (0 : Fin 2) p - C a * pderiv (1 : Fin 2) p
  have dC (c : R) : D (C c) = 0 := by simp [D]
  have da (p q : S) : D (p + q) = D p + D q := by
    simp only [D, map_add]
    ring
  have dm (p q : S) : D (p * q) = D p * q + p * D q := by
    simp only [D, Derivation.leibniz, smul_eq_mul]
    ring
  have dx : D (X 0) = C b := by simp [D, pderiv_X, Pi.single_apply]
  have dy : D (X 1) = -C a := by simp [D, pderiv_X, Pi.single_apply]
  have dt : D t = 0 := by
    simp only [ht, da, dm, dC, dx, dy]
    ring
  have rel : C a * D U + C b * D V = 0 := by
    simpa only [pow_two, da, dm, dC, dt, zero_mul, mul_zero, zero_add, add_zero]
      using congrArg D hrel

  let B : Subalgebra R S :=
    { carrier := {p | ∃ k l : S, D p = k * D U + l * D V}
      zero_mem' := ⟨0, 0, by simp [D]⟩
      one_mem' := ⟨0, 0, by simp [D]⟩
      algebraMap_mem' := fun c => ⟨0, 0, by
        change D (C c) = _
        simp [dC]⟩
      add_mem' := by
        rintro p q ⟨k, l, hp⟩ ⟨m, n, hq⟩
        exact ⟨k + m, l + n, by rw [da, hp, hq]; ring⟩
      mul_mem' := by
        rintro p q ⟨k, l, hp⟩ ⟨m, n, hq⟩
        exact ⟨k * q + p * m, l * q + p * n, by rw [dm, hp, hq]; ring⟩ }
  have hle : Algebra.adjoin R ({t, U, V} : Set S) ≤ B := by
    apply Algebra.adjoin_le
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with h | h | h
    · subst p
      exact ⟨0, 0, by simp [dt]⟩
    · subst p
      exact ⟨1, 0, by simp⟩
    · subst p
      exact ⟨0, 1, by simp⟩
  obtain ⟨k, l, hkl⟩ := hle (show X (0 : Fin 2) ∈ Algebra.adjoin R ({t, U, V} : Set S)
    by rw [hgen]; trivial)
  rw [dx] at hkl
  have hU : D U * (C b * k - C a * l) = C (b * b) := by
    rw [map_mul]
    linear_combination -(C b) * hkl - l * rel
  have hV : D V * (C a * l - C b * k) = C (a * b) := by
    rw [map_mul]
    linear_combination -(C a) * hkl - k * rel

  have flat (p q : S) (c : R) (hc : c ≠ 0) (hpq : p * q = C c) (j : Fin 2) :
      eval (0 : Fin 2 → R) (pderiv j p) = 0 := by
    let L : S →ₐ[R] Polynomial R := aeval fun i =>
      if i = j then Polynomial.X else 0
    have LC (v : R) : L (C v) = Polynomial.C v := L.commutes v
    have LX (i : Fin 2) : L (X i) = if i = j then Polynomial.X else 0 :=
      aeval_X _ _
    have jet (s : S) :
        (L s).coeff 0 = eval (0 : Fin 2 → R) s ∧
        (L s).coeff 1 = eval (0 : Fin 2 → R) (pderiv j s) := by
      induction s using MvPolynomial.induction_on with
      | C v => simp [LC]
      | add f g hf hg => simp [hf.1, hf.2, hg.1, hg.2]
      | mul_X f i hf =>
        by_cases hi : i = j
        · subst i
          simp [LX, Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_apply,
            Polynomial.coeff_mul_X, hf.1]
        · simp [LX, hi, Ne.symm hi, Derivation.leibniz, smul_eq_mul, pderiv_X,
            Pi.single_apply]
    have he := congrArg L hpq
    simp only [map_mul, LC] at he
    have hnz : L p * L q ≠ 0 := by rw [he]; simpa using hc
    have hn := congrArg Polynomial.natDegree he
    rw [Polynomial.natDegree_mul
      (show L p ≠ 0 by intro h; simp [h] at hnz)
      (show L q ≠ 0 by intro h; simp [h] at hnz), Polynomial.natDegree_C] at hn
    rw [← (jet p).2]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

  let H := fun (i j : Fin 2) (p : S) =>
    eval (0 : Fin 2 → R) (pderiv i (pderiv j p))
  have djet (i : Fin 2) (p : S) :
      eval (0 : Fin 2 → R) (pderiv i (D p)) = b * H i 0 p - a * H i 1 p := by
    simp [D, H, Derivation.leibniz, smul_eq_mul]
  have square (p : S) (hp : ∀ i : Fin 2, eval (0 : Fin 2 → R) (pderiv i (D p)) = 0) :
      ∃ s : R, H 0 0 p = a ^ 2 * s := by
    have e₀ := sub_eq_zero.mp ((djet 0 p).symm.trans (hp 0))
    have e₁ := sub_eq_zero.mp ((djet 1 p).symm.trans (hp 1))
    have hs : H 1 0 p = H 0 1 p :=
      congrArg (eval (0 : Fin 2 → R)) (pderiv_comm 1 0 p)
    rw [hs] at e₁
    obtain ⟨d, hd⟩ := hreg _ ⟨_, e₁⟩
    obtain ⟨e, he⟩ := hreg _ ⟨_, e₀⟩
    have hbe : b * e = a * d := by
      apply mul_left_cancel₀ ha
      calc
        a * (b * e) = b * (a * e) := by ring
        _ = b * H 0 0 p := by rw [he]
        _ = a * H 0 1 p := e₀
        _ = a * (a * d) := by rw [hd]
    obtain ⟨s, hs⟩ := hreg _ ⟨d, hbe⟩
    exact ⟨s, by rw [he, hs]; ring⟩

  obtain ⟨m, hm⟩ := square U (flat _ _ _ (mul_ne_zero hb hb) hU)
  obtain ⟨n, hn⟩ := square V (flat _ _ _ (mul_ne_zero ha hb) hV)
  have tx : pderiv (0 : Fin 2) t = C a := by
    simp [ht, Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_apply]
  have hh : a * H 0 0 U + b * H 0 0 V = (2 * r) * a ^ 2 := by
    have h := congrArg (H 0 0) hrel
    simp only [H, pow_two, map_add, Derivation.leibniz, smul_eq_mul, tx,
      pderiv_C, zero_mul, mul_zero, zero_add, add_zero, map_mul, eval_C] at h
    dsimp only [H]
    linear_combination h
  rw [hm, hn] at hh
  refine ⟨m, n, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 ha)
  linear_combination -hh
```

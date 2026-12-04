```lean
theorem se_locally_nilpotent_pole
    {k R : Type*} [CommRing k] [CommRing R] [IsDomain R] [CharZero R] [Algebra k R]
    (D : Derivation k R R) (F c : R) (hF : D F = c) (hc : c ≠ 0) (hDc : D c = 0)
    (hnil : ∀ r : R, ∃ N : ℕ, (fun x : R => D x)^[N] r = 0) :
    ∃ pole : R → ℕ, (∀ r z : R, D z = 0 → pole (r - z) ≤ pole r) ∧
      ∀ q : R, q ≠ 0 → pole q < pole (F * q) := by
  classical
  let T (n : ℕ) := (fun x : R => D x)^[n]
  have base (r : R) : T 0 r = r := rfl
  have step (n : ℕ) (r : R) : T (n + 1) r = D (T n r) :=
    Function.iterate_succ_apply' _ _ _
  have existsZero (r : R) : ∃ n : ℕ, T (n + 1) r = 0 := by
    obtain ⟨n, hn⟩ := hnil r
    exact ⟨n, (step n r).trans ((congrArg D hn).trans (map_zero D))⟩
  let pole (r : R) := Nat.find (existsZero r)
  have last (r : R) : T (pole r + 1) r = 0 := Nat.find_spec (existsZero r)
  have minimal (r : R) (n : ℕ) (h : T (n + 1) r = 0) : pole r ≤ n :=
    Nat.find_min' (existsZero r) h
  have live (r : R) (hr : r ≠ 0) : T (pole r) r ≠ 0 := by
    cases he : pole r with
    | zero => exact hr
    | succ n =>
      intro h
      have hh := minimal r n h
      omega
  have later (r : R) (n l : ℕ) (hn : T n r = 0) : T (n + l) r = 0 := by
    induction l with
    | zero => exact hn
    | succ l ih => exact (step (n + l) r).trans ((congrArg D ih).trans (map_zero D))
  have subconst (r z : R) (hz : D z = 0) (n : ℕ) :
      T (n + 1) (r - z) = T (n + 1) r := by
    induction n with
    | zero => simp only [step, base, map_sub, hz, sub_zero]
    | succ n ih =>
      exact (step (n + 1) _).trans ((congrArg D ih).trans (step (n + 1) _).symm)
  have prod (q : R) (n : ℕ) :
      T (n + 1) (F * q) = F * T (n + 1) q + (n + 1) • (c * T n q) := by
    induction n with
    | zero =>
      simp only [step, base, Derivation.leibniz, smul_eq_mul, hF, one_nsmul]
      ring
    | succ n ih =>
      rw [step (n + 1) (F * q), ih, map_add, map_nsmul]
      simp only [Derivation.leibniz, smul_eq_mul, hF, hDc, mul_zero, add_zero,
        ← step, succ_nsmul]
      ring
  refine ⟨pole, fun r z hz => minimal _ _ ((subconst r z hz _).trans (last r)), ?_⟩
  intro q hq
  have htop : T (pole q + 1) (F * q) ≠ 0 := by
    rw [prod, last q, mul_zero, zero_add, nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) (mul_ne_zero hc (live q hq))
  by_contra h
  have hle : pole (F * q) + 1 ≤ pole q + 1 := by omega
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hle
  exact htop (hl ▸ later (F * q) (pole (F * q) + 1) l (last _))

theorem se_coordinate_of_nilpotent_slice
    {m : ℕ} (F : MvPolynomial (Fin (m + 1)) ℂ)
    (e : (MvPolynomial (Fin (m + 1)) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin m) ℂ)
    (b : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin (m + 1)) ℂ)
    (hsec : ∀ s, e (Ideal.Quotient.mk (Ideal.span {F}) (b s)) = s)
    (D : Derivation ℂ (MvPolynomial (Fin (m + 1)) ℂ) (MvPolynomial (Fin (m + 1)) ℂ))
    (hb : ∀ s, D (b s) = 0) (c : ℂ) (hc : c ≠ 0) (hF : D F = MvPolynomial.C c)
    (hnil : ∀ r, ∃ N : ℕ, (fun x => D x)^[N] r = 0) : IsCoordinate (m + 1) F := by
  obtain ⟨pole, hconst, hgrow⟩ := se_locally_nilpotent_pole D F (MvPolynomial.C c)
    hF (by simpa using hc) (by change D (algebraMap ℂ _ c) = 0; simp) hnil
  exact Problem.isCoordinate_of_poleDescent F e b hsec pole (fun r s => hconst r _ (hb s)) hgrow
```

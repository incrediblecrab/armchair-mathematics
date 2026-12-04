```lean
open scoped Polynomial

noncomputable def sectionTime {K : Type*} [Field K] (a : K) (s : ℕ) : K[X] :=
  Polynomial.C a * (Polynomial.X ^ s * (Polynomial.X - Polynomial.C a⁻¹))

section
variable {K : Type*} [Field K]

theorem sectionTime_formula {a : K} (ha : a ≠ 0) (s : ℕ) :
    sectionTime a s = Polynomial.C a * Polynomial.X ^ (s + 1) - Polynomial.X ^ s := by
  calc
    sectionTime a s = Polynomial.C a * Polynomial.X ^ (s + 1) -
        (Polynomial.C a * Polynomial.C a⁻¹) * Polynomial.X ^ s := by
      unfold sectionTime
      rw [pow_succ]
      ring
    _ = _ := by rw [← map_mul, mul_inv_cancel₀ ha, map_one, one_mul]

theorem sectionTime_degree {a : K} (ha : a ≠ 0) (s : ℕ) :
    (sectionTime a s).natDegree = s + 1 := by
  have hc : (Polynomial.C a : K[X]) ≠ 0 := by simpa using ha
  have hx : (Polynomial.X : K[X]) ^ s ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  have hl := Polynomial.X_sub_C_ne_zero a⁻¹
  rw [sectionTime, Polynomial.natDegree_mul hc (mul_ne_zero hx hl),
    Polynomial.natDegree_mul hx hl, Polynomial.natDegree_C, Polynomial.natDegree_X_pow,
    Polynomial.natDegree_X_sub_C, zero_add]

theorem sectionTime_multiplicity [DecidableEq K] {a : K} (ha : a ≠ 0) (s : ℕ) (b : K) :
    Polynomial.rootMultiplicity b (sectionTime a s) =
      (if b = 0 then s else 0) + (if b = a⁻¹ then 1 else 0) := by
  have hc : (Polynomial.C a : K[X]) ≠ 0 := by simpa using ha
  have hmc : Polynomial.rootMultiplicity b (Polynomial.C a) = 0 :=
    Polynomial.rootMultiplicity_eq_zero (by simpa [Polynomial.IsRoot.def] using ha)
  have hmx : Polynomial.rootMultiplicity b (Polynomial.X : K[X]) =
      if b = 0 then 1 else 0 := by
    simpa using (Polynomial.rootMultiplicity_X_sub_C (x := b) (y := (0 : K)))
  have hx (i : ℕ) : (Polynomial.X : K[X]) ^ i ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  have hp (i : ℕ) : Polynomial.rootMultiplicity b (Polynomial.X ^ i : K[X]) =
      if b = 0 then i else 0 := by
    induction i with
    | zero =>
      have h : Polynomial.rootMultiplicity b (1 : K[X]) = 0 :=
        Polynomial.rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot.def])
      simp [h]
    | succ i ih =>
      rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (hx i) Polynomial.X_ne_zero),
        ih, hmx]
      by_cases hb : b = 0 <;> simp [hb]
  have hl := Polynomial.X_sub_C_ne_zero a⁻¹
  rw [sectionTime, Polynomial.rootMultiplicity_mul (mul_ne_zero hc (mul_ne_zero (hx s) hl)),
    Polynomial.rootMultiplicity_mul (mul_ne_zero (hx s) hl), hmc, zero_add, hp,
    Polynomial.rootMultiplicity_X_sub_C]

theorem section_no_rational_inverse (f p q : K[X]) (hf : 1 < f.natDegree)
    (hq : q.comp f ≠ 0) : p.comp f ≠ Polynomial.X * q.comp f := by
  intro h
  have hd := congrArg Polynomial.natDegree h
  rw [Polynomial.natDegree_comp, Polynomial.natDegree_mul Polynomial.X_ne_zero hq,
    Polynomial.natDegree_X, Polynomial.natDegree_comp] at hd
  have hm := congrArg (fun n : ℕ => n % f.natDegree) hd
  simp [Nat.add_mod, Nat.mod_eq_of_lt hf] at hm

theorem sectionTime_recovers_x_iff {a : K} (ha : a ≠ 0) (s : ℕ) :
    (∃ p q : K[X], q.comp (sectionTime a s) ≠ 0 ∧
      Polynomial.X * p.comp (sectionTime a s) = q.comp (sectionTime a s)) ↔ s = 0 := by
  constructor
  · rintro ⟨p, q, hq, h⟩
    by_contra hs
    have hd : 1 < (sectionTime a s).natDegree := by rw [sectionTime_degree ha]; omega
    have hp : p.comp (sectionTime a s) ≠ 0 := by
      intro hz
      exact hq (by rw [← h, hz, mul_zero])
    exact section_no_rational_inverse _ q p hd hp h.symm
  · rintro rfl
    have h : (Polynomial.X + 1).comp (sectionTime a 0) = Polynomial.X * Polynomial.C a := by
      calc
        _ = sectionTime a 0 + 1 := by rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp]
        _ = _ := by rw [sectionTime_formula ha, pow_one, pow_zero, sub_add_cancel, mul_comm]
    refine ⟨Polynomial.C a, Polynomial.X + 1, ?_, ?_⟩
    · rw [h]
      exact mul_ne_zero Polynomial.X_ne_zero (by simpa using ha)
    · rw [Polynomial.C_comp, h]

theorem sectionTime_denominator {a : K} (ha : a ≠ 0) (p q : K[X])
    (h : Polynomial.X * p.comp (sectionTime a 0) = q.comp (sectionTime a 0)) :
    Polynomial.X - Polynomial.C (-1 : K) ∣ q := by
  have he := congrArg (Polynomial.eval (0 : K)) h
  have h0 : (sectionTime a 0).eval 0 = -1 := by
    rw [sectionTime_formula ha, pow_one, pow_zero, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_X, mul_zero, Polynomial.eval_one, zero_sub]
  rw [Polynomial.eval_mul, Polynomial.eval_X, zero_mul, Polynomial.eval_comp, h0] at he
  exact Polynomial.dvd_iff_isRoot.mpr he.symm

end

#check IsLocalization.surj
#check IsLocalization.lift
#check IsLocalization.lift_eq
#check IsLocalization.map_units
#check IsFractionRing.injective
#check AdjoinRoot.powerBasis_dim
```

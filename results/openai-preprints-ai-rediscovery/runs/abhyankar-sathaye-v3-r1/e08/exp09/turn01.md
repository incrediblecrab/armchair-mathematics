```lean
open scoped Polynomial

noncomputable def sectionTime {K : Type*} [Field K] (a : K) (s : ℕ) : K[X] :=
  Polynomial.C a * (Polynomial.X ^ s * (Polynomial.X - Polynomial.C a⁻¹))

section
variable {K : Type*} [Field K]

-- With a = V - S², u = 1/x and s = r - 1, this is T as a polynomial in u.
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

-- Clearing a denominator cannot recover u if T has degree greater than one in u.
theorem section_no_rational_inverse (f p q : K[X]) (hf : 1 < f.natDegree)
    (hq : q.comp f ≠ 0) : p.comp f ≠ Polynomial.X * q.comp f := by
  intro h
  have hd := congrArg Polynomial.natDegree h
  rw [Polynomial.natDegree_comp, Polynomial.natDegree_mul Polynomial.X_ne_zero hq,
    Polynomial.natDegree_X, Polynomial.natDegree_comp] at hd
  have hm := congrArg (fun n : ℕ => n % f.natDegree) hd
  simp [Nat.add_mod, Nat.mod_eq_of_lt hf] at hm

end

#check Polynomial.rootMultiplicity_mul
#check Polynomial.rootMultiplicity_eq_zero
#check Polynomial.rootMultiplicity_X_sub_C
#check Polynomial.rootMultiplicity_pow
#check Polynomial.natDegree_comp
#check Polynomial.natDegree_add_eq_left_of_natDegree_lt
#check AdjoinRoot.powerBasis
```

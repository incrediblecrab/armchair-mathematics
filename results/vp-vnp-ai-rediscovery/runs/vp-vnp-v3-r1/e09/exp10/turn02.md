```lean
open scoped Classical

noncomputable def e3Euler {E R : Type} [CommRing R] (i : E) :
    MvPolynomial E R →+ MvPolynomial E R where
  toFun p := X i * pderiv i p
  map_zero' := by simp
  map_add' p q := by simp [mul_add]

theorem e3Euler_monomial {E R : Type} [CommRing R] (i : E)
    (d : E →₀ ℕ) (c : R) :
    e3Euler i (monomial d c) = monomial d (c * (d i : R)) := by
  classical
  change X i * pderiv i (monomial d c) = _
  rw [pderiv_monomial]
  by_cases h : d i = 0
  · simp [h]
  · rw [mul_comm, show (X i : MvPolynomial E R) = monomial (Finsupp.single i 1) 1 from rfl,
        monomial_mul, Finsupp.sub_add_single_one_cancel h, mul_one]

noncomputable def e3Keep {E R : Type} [CommRing R] (i : E) :
    MvPolynomial E R →+ MvPolynomial E R :=
  AddMonoidHom.id _ - (e3Euler i).comp (e3Euler i)

private theorem e3sq_one (z : ZMod 3) : z ≠ 0 → z * z = 1 := by
  fin_cases z <;> decide

theorem e3Keep_monomial {E R : Type} [CommRing R] [Algebra (ZMod 3) R]
    (i : E) (d : E →₀ ℕ) (c : R) :
    e3Keep i (monomial d c) = if 3 ∣ d i then monomial d c else 0 := by
  change monomial d c - e3Euler i (e3Euler i (monomial d c)) = _
  rw [e3Euler_monomial, e3Euler_monomial]
  by_cases h : 3 ∣ d i
  · have hz := (ZMod.natCast_eq_zero_iff (d i) 3).2 h
    have hr : (d i : R) = 0 := by
      simpa only [map_natCast, map_zero] using congrArg (algebraMap (ZMod 3) R) hz
    simp [h, hr]
  · have hz : (d i : ZMod 3) ≠ 0 := fun he => h ((ZMod.natCast_eq_zero_iff _ _).1 he)
    have hr : (d i : R) * (d i : R) = 1 := by
      simpa only [map_mul, map_one, map_natCast] using
        congrArg (algebraMap (ZMod 3) R) (e3sq_one _ hz)
    simp [h, mul_assoc, hr]

noncomputable def e3Many {E R : Type} [CommRing R] :
    List E → (MvPolynomial E R →+ MvPolynomial E R)
  | [] => AddMonoidHom.id _
  | i :: L => (e3Keep i).comp (e3Many L)

theorem e3Many_monomial {E R : Type} [CommRing R] [Algebra (ZMod 3) R]
    (L : List E) (d : E →₀ ℕ) (c : R) :
    e3Many L (monomial d c) =
      if ∀ i ∈ L, 3 ∣ d i then monomial d c else 0 := by
  classical
  induction L with
  | nil => simp [e3Many]
  | cons i L ih =>
    have hc : (∀ j ∈ i :: L, 3 ∣ d j) ↔ (3 ∣ d i) ∧ ∀ j ∈ L, 3 ∣ d j := by simp
    by_cases h : ∀ j ∈ L, 3 ∣ d j <;> simp [e3Many, ih, hc, h, e3Keep_monomial]

theorem e3Product_monomial {I E R : Type} [CommRing R] (s : Finset I)
    (d : I → E →₀ ℕ) (c : I → R) :
    (∏ i ∈ s, monomial (d i) (c i)) = monomial (∑ i ∈ s, d i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, ih, monomial_mul]

theorem e3Weighted {I E R : Type} [Fintype I] [CommRing R] [Algebra (ZMod 3) R]
    {J : I → Type} [∀ i, Fintype (J i)] (L : List E)
    (tag : ∀ i, J i → E) (wt : ∀ i, J i → R) :
    (eval (fun _ : E => (1 : R)))
      (e3Many L (∏ i, ∑ j, monomial (Finsupp.single (tag i j) 1) (wt i j))) =
    ∑ p : (i : I) → J i,
      if ∀ k ∈ L, 3 ∣ (∑ i, Finsupp.single (tag i (p i)) (1 : ℕ)) k
      then ∏ i, wt i (p i) else 0 := by
  classical
  rw [Fintype.prod_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [e3Product_monomial, e3Many_monomial]
  split <;> simp [eval_monomial, Finsupp.prod]

#check Finsupp.finsetSum_apply
#check Finset.card_filter
#check Finset.sum_boole
#check Finset.sum_ite_eq'
#check Finset.sum_subtype
#check Fintype.sum_equiv
#check Finset.mem_toList
```

```lean
namespace WireJet

abbrev A (V : Type) := MvPolynomial V (ZMod 2)
abbrev T (V : Type) := Polynomial (A V)

noncomputable def scale {V : Type} : A V →ₐ[ZMod 2] T V :=
  aeval (fun v => Polynomial.C (MvPolynomial.X v) * Polynomial.X)

theorem unscale {V : Type} (p : A V) : (scale p).eval 1 = p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    change (Polynomial.eval 1 (scale (MvPolynomial.C c))) = _
    simp [scale, Polynomial.algebraMap_apply]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, Polynomial.eval_mul, hp]
    simp [scale]

theorem scale_monomial {V : Type} (d : V →₀ ℕ) (c : ZMod 2) :
    ∃ a : A V, scale (monomial d c) =
      Polynomial.C a * Polynomial.X ^ (d.sum fun _ n => n) := by
  classical
  refine ⟨MvPolynomial.C c * ∏ v ∈ d.support, MvPolynomial.X v ^ d v, ?_⟩
  have hh (s : Finset V) : (∏ v ∈ s, (Polynomial.X : T V) ^ d v) =
      Polynomial.X ^ (∑ v ∈ s, d v) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simp [hi, ih, pow_add]
  rw [scale, aeval_monomial]
  change Polynomial.C (MvPolynomial.C c) *
    (∏ v ∈ d.support, (Polynomial.C (MvPolynomial.X v) * Polynomial.X) ^ d v) = _
  simp only [mul_pow, Finset.prod_mul_distrib, map_mul, map_prod, map_pow,
    hh, Finsupp.sum, mul_assoc]

theorem high_zero {V : Type} (p : A V) (j : ℕ) (hj : p.totalDegree < j) :
    (scale p).coeff j = 0 := by
  classical
  calc
    _ = ∑ d ∈ p.support, (scale (monomial d (p.coeff d))).coeff j := by
      simpa only [map_sum, Polynomial.finset_sum_coeff] using
        congrArg (fun z : A V => (scale z).coeff j) p.as_sum
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro d hd
      obtain ⟨a, ha⟩ := scale_monomial d (p.coeff d)
      have hh := (le_totalDegree hd).trans_lt hj
      simp [ha, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hh.ne, hh.ne']

theorem recover {V : Type} (p : A V) (q : T V) (B : ℕ) (hp : p.totalDegree < B)
    (h : ∀ j < B, (scale p).coeff j = q.coeff j) :
    p = ∑ j ∈ Finset.range B, q.coeff j := by
  classical
  have hs : (scale p).support ⊆ Finset.range B := by
    intro j hj
    apply Finset.mem_range.mpr
    by_contra! hn
    exact (Polynomial.mem_support_iff.mp hj) (high_zero p j (hp.trans_le hn))
  calc
    p = (scale p).eval 1 := (unscale p).symm
    _ = ∑ j ∈ (scale p).support, (scale p).coeff j := by
      simp [Polynomial.eval_eq_sum, Polynomial.sum_def]
    _ = ∑ j ∈ Finset.range B, (scale p).coeff j := by
      apply Finset.sum_subset hs
      intro i _ hi
      simpa using hi
    _ = _ := Finset.sum_congr rfl fun j hj => h j (Finset.mem_range.mp hj)

abbrev Jet (V : Type) (B : ℕ) := AdjoinRoot ((Polynomial.X : T V) ^ B)

noncomputable def cut (V : Type) (B : ℕ) : T V →+* Jet V B :=
  AdjoinRoot.mk ((Polynomial.X : T V) ^ B)

theorem nilpotent {V : Type} (B : ℕ) :
    (cut V B Polynomial.X) ^ B = 0 := by
  rw [← map_pow]
  exact AdjoinRoot.mk_self _

theorem recover_cut {V : Type} (p : A V) (q : T V) (B : ℕ) (hp : p.totalDegree < B)
    (h : cut V B (scale p) = cut V B q) :
    p = ∑ j ∈ Finset.range B, q.coeff j := by
  apply recover p q B hp
  have hz : cut V B (scale p - q) = 0 := by rw [map_sub, h, sub_self]
  have hi : scale p - q ∈ Ideal.span ({Polynomial.X ^ B} : Set (T V)) :=
    Ideal.Quotient.eq_zero_iff_mem.mp hz
  have hd : (Polynomial.X : T V) ^ B ∣ scale p - q := Ideal.mem_span_singleton.mp hi
  intro j hj
  apply sub_eq_zero.mp
  rw [← Polynomial.coeff_sub]
  first
  | exact (Polynomial.X_pow_dvd_iff.mp hd) j hj
  | obtain ⟨a, ha⟩ := hd
    rw [ha, mul_comm]
    simp [Polynomial.coeff_mul_X_pow', Nat.not_le.mpr hj]

-- The constant term can be tested before applying the quotient map. No
-- characteristic assumption on a quotient algebra needs to be inferred.
private theorem frob {V : Type} (x y : T V) (k : ℕ) :
    (x+y)^(2^k) = x^(2^k) + y^(2^k) := by
  have h2 : (2 : T V) = 0 := by
    simpa only [one_add_one_eq_two] using CharTwo.add_self_eq_zero (1 : T V)
  induction k with
  | zero => simp
  | succ k ih => simp only [pow_succ 2 k, pow_mul, ih, add_sq, h2, zero_mul, add_zero]

theorem assignment_cap {V : Type} {r : ℕ} (e : Fin r → Bool) (k : ℕ)
    (p : MvPolynomial (V ⊕ Fin r) (ZMod 2)) :
    let z := cut V (2^k) (scale (plugBits e p))
    z ^ (2*(2^k)) = z ^ (2^k) := by
  let B := 2^k
  let f := cut V B
  have hB : B ≠ 0 := by dsimp [B]; positivity
  have hpow (z : T V) : (f z)^B = f (z^B) := (map_pow f z B).symm
  have hzero : (f Polynomial.X)^B = 0 := nilpotent B
  have h (q : MvPolynomial (V ⊕ Fin r) (ZMod 2)) :
      (f (scale (plugBits e q)))^B = 0 ∨ (f (scale (plugBits e q)))^B = 1 := by
    induction q using MvPolynomial.induction_on with
    | C c =>
      have hc : c = 0 ∨ c = 1 := (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) c
      rcases hc with rfl | rfl <;> simp [hB]
    | add p q hp hq =>
      rw [map_add, map_add, hpow, frob _ _ k, map_add, ← hpow, ← hpow]
      have h11 : (1 : Jet V B) + 1 = 0 := by
        simpa using congrArg f (CharTwo.add_self_eq_zero (1 : T V))
      rcases hp with hp | hp <;> rcases hq with hq | hq <;> simp [hp,hq,h11]
    | mul_X p v hp =>
      have hv : (f (scale (plugBits e (X v))))^B = 0 ∨
          (f (scale (plugBits e (X v))))^B = 1 := by
        cases v with
        | inl v => exact Or.inl (by simp [plugBits, scale, mul_pow, hzero])
        | inr i => cases he : e i <;> simp [plugBits, he, hB]
      simp only [map_mul, mul_pow]
      rcases hp with hp | hp <;> rcases hv with hv | hv <;> simp [hp,hv]
  change (f (scale (plugBits e p)))^(2*B) = _
  rw [two_mul, pow_add]
  rcases h p with H | H <;> simp [H]

end WireJet
```

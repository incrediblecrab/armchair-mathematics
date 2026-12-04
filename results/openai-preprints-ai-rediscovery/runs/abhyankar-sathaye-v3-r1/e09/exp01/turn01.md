```lean
open scoped Polynomial

section SliceEigen

variable {K L : Type*} [Field K] [CharZero K] [Field L] [Algebra K L]

private theorem se_deriv_eval (D : Derivation K L L) {s : L} (hs : D s = 1)
    (p : K[X]) :
    D (Polynomial.aeval s p) = Polynomial.aeval s p.derivative := by
  let e := Polynomial.aeval s
  have hC (a : K) : D (e (Polynomial.C a)) = e (Polynomial.C a).derivative := by
    rw [show e (Polynomial.C a) = algebraMap K L a from e.commutes a]
    simp
  have hX : D (e Polynomial.X) = e (Polynomial.X : K[X]).derivative := by
    simpa [e] using hs
  have hmul (f g : K[X])
      (hf : D (e f) = e f.derivative) (hg : D (e g) = e g.derivative) :
      D (e (f * g)) = e (f * g).derivative := by
    rw [map_mul, Derivation.leibniz, Polynomial.derivative_mul]
    simp only [hf, hg, map_add, map_mul, smul_eq_mul]
    ring
  change D (e p) = e p.derivative
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add, hf, hg, Polynomial.derivative_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    apply hmul _ _ (hC a)
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      exact hmul _ _ ih hX

private theorem se_deriv_degree (p : K[X]) (hd : p.natDegree ≠ 0) :
    p.derivative.natDegree < p.natDegree := by
  have hp := Nat.pos_of_ne_zero hd
  first
  | exact Polynomial.natDegree_derivative_lt hd
  | exact Polynomial.natDegree_derivative_lt hp
  | exact Polynomial.natDegree_derivative_lt p hd
  | exact Polynomial.natDegree_derivative_lt p hp
  | have h := Polynomial.natDegree_derivative_le p; omega

private theorem se_eval_zero (D : Derivation K L L) {s : L} (hs : D s = 1)
    (p : K[X]) (he : Polynomial.aeval s p = 0) : p = 0 := by
  suffices aux : ∀ d (q : K[X]), q.natDegree = d → Polynomial.aeval s q = 0 → q = 0 from
    aux _ p rfl he
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro q hd hq
    by_cases hz : q.natDegree = 0
    · let a := q.coeff 0
      have eqC : q = Polynomial.C a := Polynomial.eq_C_of_natDegree_eq_zero hz
      have ha : algebraMap K L a = 0 :=
        ((Polynomial.aeval s).commutes a).symm.trans (eqC ▸ hq)
      have ha0 : a = 0 := (algebraMap K L).injective (ha.trans (map_zero _).symm)
      rw [eqC, ha0, map_zero]
    · have hder : q.derivative = 0 := ih _ ((se_deriv_degree q hz).trans_eq hd)
        q.derivative rfl ((se_deriv_eval D hs q).symm.trans (by rw [hq, map_zero]))
      exfalso
      have hn : q ≠ 0 := fun h => hz (by simp [h])
      have hc : q.coeff q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hn
      have hi : q.natDegree - 1 + 1 = q.natDegree := by omega
      have hcast : ((q.natDegree - 1 : ℕ) : K) + 1 ≠ 0 := by
        exact_mod_cast (Nat.succ_ne_zero (q.natDegree - 1))
      have hcast' : (q.natDegree : K) ≠ 0 := by exact_mod_cast hz
      have h := congrArg (fun t : K[X] => t.coeff (q.natDegree - 1)) hder
      simpa [Polynomial.coeff_derivative, hi, hc, hcast, hcast',
        Polynomial.leadingCoeff_ne_zero.mpr hn] using h

private theorem se_shift_regular {a : K} (ha : a ≠ 0) (p : K[X])
    (hp : p.derivative + Polynomial.C a * p = 0) : p = 0 := by
  by_contra hn
  have hc : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hn
  have ht : p.coeff (p.natDegree + 1) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)
  have h := congrArg (fun q : K[X] => q.coeff p.natDegree) hp
  simpa [Polynomial.coeff_derivative, Polynomial.coeff_C_mul, ht, hc, ha,
    Polynomial.leadingCoeff_ne_zero.mpr hn] using h

theorem slice_eigen_no_polynomial_relation
    (D : Derivation K L L) (s h : L) (a : K)
    (hs : D s = 1) (hh : D h = algebraMap K L a * h) (hn : h ≠ 0) (ha : a ≠ 0)
    (I : Finset ℕ) (p : ℕ → K[X])
    (he : ∑ i ∈ I, Polynomial.aeval s (p i) * h^i = 0) :
    ∀ i ∈ I, p i = 0 := by
  classical
  let e := Polynomial.aeval s
  let A := algebraMap K L a
  let shift (j i : ℕ) (f : K[X]) :=
    f.derivative + Polynomial.C (((i : K) - (j : K)) * a) * f
  have hpow (i : ℕ) : D (h ^ i) = (i : L) * A * h ^ i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, Derivation.leibniz, ih, hh, Nat.cast_succ]
      simp only [smul_eq_mul, A]
      ring
  have term (j i : ℕ) (f : K[X]) :
      e (shift j i f) * h^i =
        D (e f * h^i) - ((j : L) * A) * (e f * h^i) := by
    have hC (c : K) : e (Polynomial.C c) = algebraMap K L c := e.commutes c
    have hD : D (e f) = e f.derivative := se_deriv_eval D hs f
    simp only [shift, map_add, map_mul, hC, map_sub, map_natCast, Derivation.leibniz,
      smul_eq_mul, hD, hpow, A]
    ring
  have move (j : ℕ) (S : Finset ℕ) (f : ℕ → K[X])
      (hf : ∑ i ∈ S, e (f i) * h^i = 0) :
      ∑ i ∈ S, e (shift j i (f i)) * h^i = 0 := by
    simp_rw [term]
    rw [Finset.sum_sub_distrib, ← map_sum, ← Finset.mul_sum, hf, map_zero, mul_zero, sub_zero]
  change ∑ i ∈ I, e (p i) * h^i = 0 at he
  induction I using Finset.induction_on generalizing p with
  | empty => simp
  | @insert j S hj ih =>
    have rest (d : ℕ) : ∀ f : ℕ → K[X], (f j).natDegree = d →
        (∑ i ∈ insert j S, e (f i) * h^i) = 0 → ∀ i ∈ S, f i = 0 := by
      induction d using Nat.strong_induction_on with
      | ind d small =>
        intro f hd hf
        let g (i : ℕ) := shift j i (f i)
        have hg : (∑ i ∈ insert j S, e (g i) * h^i) = 0 := move j _ f hf
        have hgj : g j = (f j).derivative := by simp [g, shift]
        have hrest : ∀ i ∈ S, g i = 0 := by
          by_cases hz : (f j).natDegree = 0
          · have hc := Polynomial.eq_C_of_natDegree_eq_zero hz
            have hg0 : g j = 0 := by rw [hgj, hc, Polynomial.derivative_C]
            apply ih g
            simpa only [Finset.sum_insert hj, hg0, map_zero, zero_mul, zero_add] using hg
          · have hlt : (g j).natDegree < d := by
              rw [hgj, ← hd]
              exact se_deriv_degree _ hz
            exact small _ hlt g rfl hg
        intro i hi
        have hij : i ≠ j := fun hij => hj (hij ▸ hi)
        have hne : (i : K) ≠ (j : K) := by exact_mod_cast hij
        exact se_shift_regular (mul_ne_zero (sub_ne_zero.mpr hne) ha) (f i) (hrest i hi)
    have hrest := rest _ p rfl he
    have hz : (∑ i ∈ S, e (p i) * h^i) = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hrest i hi, map_zero, zero_mul]
    rw [Finset.sum_insert hj, hz, add_zero] at he
    intro i hi
    rcases Finset.mem_insert.mp hi with hij | hi
    · subst i
      exact se_eval_zero D hs _ ((mul_eq_zero.mp he).resolve_right (pow_ne_zero _ hn))
    · exact hrest i hi

end SliceEigen
```

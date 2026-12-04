```lean
open MeasureTheory Polynomial
open scoped BigOperators Polynomial

private theorem core_beta (m n : ℕ) :
    (∫ x in (0:ℝ)..1, x^m * (1-x)^n) =
      (m.factorial : ℝ) * n.factorial / (m+n+1).factorial := by
  induction n generalizing m with
  | zero =>
    simp only [pow_zero, mul_one, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _),
      sub_zero, Nat.add_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
      Nat.factorial_succ m, Nat.cast_mul, Nat.cast_succ]
    field_simp [Nat.factorial_ne_zero] <;> ring
  | succ n ih =>
    have hu (x : ℝ) (_ : x ∈ Set.uIcc (0:ℝ) 1) :
        HasDerivAt (fun t : ℝ => (1-t)^(n+1)) (-((n:ℝ)+1) * (1-x)^n) x := by
      have hbase : HasDerivAt (fun t : ℝ => 1-t) (-1) x := by
        simpa [id] using (hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)
      convert hbase.pow (n+1) using 1 <;> (try simp) <;> ring
    have hv (x : ℝ) (_ : x ∈ Set.uIcc (0:ℝ) 1) :
        HasDerivAt (fun t : ℝ => t^(m+1)) (((m:ℝ)+1) * x^m) x := by
      simpa using hasDerivAt_pow (m+1) x
    have hb := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)
    have hrec : ((m:ℝ)+1) * (∫ x in (0:ℝ)..1, x^m * (1-x)^(n+1)) =
        ((n:ℝ)+1) * (∫ x in (0:ℝ)..1, x^(m+1) * (1-x)^n) := by
      calc
        _ = ∫ x in (0:ℝ)..1, (1-x)^(n+1) * (((m:ℝ)+1) * x^m) := by
          rw [← intervalIntegral.integral_const_mul]
          apply intervalIntegral.integral_congr
          intro x hx
          ring
        _ = -(∫ x in (0:ℝ)..1, (-((n:ℝ)+1) * (1-x)^n) * x^(m+1)) := by
          simpa using hb
        _ = _ := by
          rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
          apply intervalIntegral.integral_congr
          intro x hx
          ring
    apply mul_left_cancel₀ (by positivity : (m:ℝ)+1 ≠ 0)
    rw [hrec, ih, Nat.factorial_succ m, Nat.factorial_succ n,
      show m+1+n+1 = m+(n+1)+1 by omega]
    push_cast
    ring

private theorem endpoint_at_zero (n : ℕ) :
    (2*(n:ℝ)+1) * (∫ x in (0:ℝ)..1, x^n * (1-x)^n) =
      1 / ((2*n).choose n : ℝ) := by
  have hc := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2*n by omega)
  rw [show 2*n-n = n by omega] at hc
  have hc' : (((2*n).choose n : ℝ) * (n.factorial : ℝ)) * n.factorial =
      ((2*n).factorial : ℝ) := by exact_mod_cast hc
  rw [core_beta, show n+n+1 = 2*n+1 by omega, Nat.factorial_succ]
  have hpos : 0 < (2*n).choose n := Nat.choose_pos (by omega)
  have hc0 : ((2*n).choose n : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  push_cast
  field_simp [hc0, Nat.factorial_ne_zero]
  nlinarith [congrArg (fun z : ℝ => (2*(n:ℝ)+1)*z) hc']

theorem endpoint_moment_bound (n k : ℕ) :
    |(2*(n:ℝ)+1) * (∫ x in (0:ℝ)..1, x^k * (x^n * (1-x)^n))| ≤
      1 / ((2*n).choose n : ℝ) := by
  have hnon := intervalIntegral.integral_nonneg (μ := volume) (a := (0:ℝ)) (b := 1)
    (f := fun x : ℝ => x^k * (x^n * (1-x)^n)) zero_le_one
    (fun x hx => mul_nonneg (pow_nonneg hx.1 k)
      (mul_nonneg (pow_nonneg hx.1 n) (pow_nonneg (sub_nonneg.mpr hx.2) n)))
  rw [abs_of_nonneg (mul_nonneg (by positivity) hnon), ← endpoint_at_zero n]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply intervalIntegral.integral_mono_on zero_le_one
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)
  intro x hx
  exact mul_le_of_le_one_left
    (mul_nonneg (pow_nonneg hx.1 n) (pow_nonneg (sub_nonneg.mpr hx.2) n))
    (pow_le_one₀ hx.1 hx.2)

private theorem core_orthogonal (m : ℕ) :
    ∃ r : ℂ[X], r ≠ 0 ∧ r.natDegree ≤ m ∧
      ∀ k < m, (∫ t in (0:ℝ)..1, (t:ℂ)^k * r.eval (t:ℂ)) = 0 := by
  classical
  let w (j : Fin m) (i : Fin (m+1)) : ℂ :=
    ∫ t in (0:ℝ)..1, (t:ℂ)^(j:ℕ) * (t:ℂ)^(i:ℕ)
  let F : (Fin (m+1) → ℂ) →ₗ[ℂ] (Fin m → ℂ) :=
    { toFun := fun c j => ∑ i, c i * w j i
      map_add' := by
        intro a b
        funext j
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro z a
        funext j
        simp [Finset.mul_sum, mul_assoc] }
  have hn : ¬ Function.Injective F := by
    intro hi
    have h : Module.finrank ℂ (Fin (m+1) → ℂ) ≤ Module.finrank ℂ (Fin m → ℂ) :=
      LinearMap.finrank_le_finrank_of_injective hi
    simpa using h
  unfold Function.Injective at hn
  push_neg at hn
  obtain ⟨a,b,hab,hab'⟩ := hn
  let c := a-b
  have hc : c ≠ 0 := sub_ne_zero.mpr hab'
  have hFc : F c = 0 := by simp [c, hab]
  let r : ℂ[X] := ∑ i : Fin (m+1), Polynomial.monomial (i:ℕ) (c i)
  have hcoeff (i : Fin (m+1)) : r.coeff (i:ℕ) = c i := by
    simp [r, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial]
  have hr : r ≠ 0 := by
    intro hz
    apply hc
    funext i
    simpa [hz] using (hcoeff i).symm
  have hd : r.natDegree ≤ m := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    simp only [r, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial]
    apply Finset.sum_eq_zero
    intro i hi
    exact if_neg (by have := i.isLt; omega)
  refine ⟨r, hr, hd, fun k hk => ?_⟩
  have hev (t : ℝ) : r.eval (t:ℂ) = ∑ i : Fin (m+1), c i * (t:ℂ)^(i:ℕ) := by
    simp [r, Polynomial.eval_finset_sum, Polynomial.eval_monomial]
  calc
    _ = ∫ t in (0:ℝ)..1, ∑ i : Fin (m+1), c i * ((t:ℂ)^k * (t:ℂ)^(i:ℕ)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [hev, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = ∑ i, c i * w ⟨k,hk⟩ i := by
      rw [intervalIntegral.integral_finsetSum]
      · simp only [intervalIntegral.integral_const_mul, w]
      · intro i hi
        apply Continuous.intervalIntegrable
        fun_prop
    _ = 0 := congrFun hFc ⟨k,hk⟩

private theorem core_split (a b : ℕ) {r : ℂ[X]} (hr : r ≠ 0)
    (hd : r.natDegree ≤ a+b) :
    ∃ p q : ℂ[X], p ≠ 0 ∧ q ≠ 0 ∧ p.natDegree ≤ a ∧ q.natDegree ≤ b ∧ p*q = r := by
  induction a generalizing r with
  | zero => exact ⟨1,r,one_ne_zero,hr,by simp,by simpa using hd,one_mul _⟩
  | succ a ih =>
    by_cases h : r.natDegree ≤ b
    · exact ⟨1,r,one_ne_zero,hr,by simp,h,one_mul _⟩
    have hdeg : r.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hr]
      exact_mod_cast (show r.natDegree ≠ 0 by omega)
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_root r hdeg
    obtain ⟨s,hs⟩ := Polynomial.dvd_iff_isRoot.mpr hz
    have hs0 : s ≠ 0 := by
      rintro rfl
      exact hr (by simpa using hs)
    have hds : s.natDegree ≤ a+b := by
      rw [hs, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero z) hs0,
        Polynomial.natDegree_X_sub_C] at hd
      omega
    obtain ⟨p,q,hp,hq,hpd,hqd,hpq⟩ := ih hs0 hds
    refine ⟨(X-C z)*p,q,mul_ne_zero (Polynomial.X_sub_C_ne_zero z) hp,hq,?_,hqd,?_⟩
    · rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero z) hp,
        Polynomial.natDegree_X_sub_C]
      omega
    · rw [mul_assoc, hpq, ← hs]

theorem polynomial_core_sharp (n : ℕ) :
    ∃ p q : ℂ[X], p ≠ 0 ∧ q ≠ 0 ∧ p.natDegree ≤ n ∧ q.natDegree ≤ n ∧
      ∀ k < 2*n, (∫ t in (0:ℝ)..1,
        (t:ℂ)^k * (p.eval (t:ℂ) * (starRingEnd ℂ) (q.eval (t:ℂ)))) = 0 := by
  obtain ⟨r,hr,hd,hm⟩ := core_orthogonal (2*n)
  obtain ⟨p,q,hp,hq,hpd,hqd,hpq⟩ := core_split n n hr (by omega)
  refine ⟨p,q.map (starRingEnd ℂ),hp,(Polynomial.map_ne_zero_iff
    (starRingEnd ℂ).injective).mpr hq,hpd,Polynomial.natDegree_map_le.trans hqd,?_⟩
  intro k hk
  have he (t : ℝ) : (q.map (starRingEnd ℂ)).eval (t:ℂ) =
      (starRingEnd ℂ) (q.eval (t:ℂ)) := by
    simpa using Polynomial.eval_map_apply (p := q) (starRingEnd ℂ) (t:ℂ)
  simpa [he, ← hpq] using hm k hk
```

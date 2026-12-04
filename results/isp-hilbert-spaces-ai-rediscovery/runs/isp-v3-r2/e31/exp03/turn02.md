```lean
open MeasureTheory Polynomial Filter
open scoped BigOperators Polynomial Topology

private theorem core_test {f : ℝ → ℂ} (hf : Continuous f) {m : ℕ}
    (h : ∀ k ≤ m, (∫ t in (0 : ℝ)..1, (t : ℂ)^k * f t) = 0)
    (r : ℂ[X]) (hr : r.natDegree ≤ m) :
    (∫ t in (0 : ℝ)..1, r.eval (t : ℂ) * f t) = 0 := by
  classical
  have he (t : ℝ) : r.eval (t : ℂ) * f t =
      ∑ i ∈ Finset.range (r.natDegree + 1), r.coeff i * ((t : ℂ)^i * f t) := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    simp_rw [mul_assoc]
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [intervalIntegral.integral_const_mul, h k (by omega), mul_zero]
  · intro i hi
    apply Continuous.intervalIntegrable
    fun_prop

private theorem core_nonroot (p : ℂ[X]) (hp : p ≠ 0) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, p.eval (t : ℂ) ≠ 0 := by
  by_contra! h
  have hs : Complex.ofReal '' Set.Ioo (0 : ℝ) 1 ⊆ {z : ℂ | p.IsRoot z} := by
    rintro _ ⟨t, ht, rfl⟩
    exact h t ht
  exact ((Set.Ioo_infinite (show (0 : ℝ) < 1 by norm_num)).image
    Complex.ofReal_injective.injOn) ((finite_setOfPred_isRoot hp).subset hs)

private theorem core_pos {f : ℝ → ℝ} (hc : Continuous f) (hn : ∀ x, 0 ≤ f x)
    {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) (hp : 0 < f t) :
    (∫ x in (0:ℝ)..1, f x) ≠ 0 := by
  intro hz
  rw [intervalIntegral.integral_of_le zero_le_one] at hz
  have hi := (hc.intervalIntegrable (μ := volume) 0 1).1
  have he := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hn) hi).mp hz
  have ha := (ae_restrict_iff' measurableSet_Ioc).mp he
  let U := Set.Ioo (0:ℝ) 1 ∩ {x | 0 < f x}
  have ho : IsOpen U := isOpen_Ioo.inter (isOpen_lt continuous_const hc)
  have hau : ∀ᵐ x ∂volume, x ∉ U := by
    filter_upwards [ha] with x hx hU
    have hx0 : f x = 0 := hx ⟨hU.1.1, hU.1.2.le⟩
    exact hU.2.ne' hx0
  have hzU : volume U = 0 := by simpa using ae_iff.mp hau
  exact (ho.measure_pos volume ⟨t, ht, hp⟩).ne' hzU

private theorem core_conj_eval (r : ℂ[X]) (t : ℝ) :
    (r.map (starRingEnd ℂ)).eval (t : ℂ) = (starRingEnd ℂ) (r.eval (t : ℂ)) := by
  simpa using Polynomial.eval_map_apply (p := r) (starRingEnd ℂ) (t : ℂ)

theorem polynomial_core_detection (n : ℕ) (p q : ℂ[X]) (hp : p ≠ 0) (hq : q ≠ 0)
    (hdp : p.natDegree ≤ n) (hdq : q.natDegree ≤ n) :
    ∃ k ≤ 2*n, (∫ t in (0:ℝ)..1,
      (t : ℂ)^k * (p.eval (t : ℂ) * (starRingEnd ℂ) (q.eval (t : ℂ)))) ≠ 0 := by
  classical
  by_contra! h
  let r := p * q.map (starRingEnd ℂ)
  have hq' : q.map (starRingEnd ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (starRingEnd ℂ).injective).mpr hq
  have hr : r ≠ 0 := mul_ne_zero hp hq'
  have hd : r.natDegree ≤ 2*n :=
    (Polynomial.natDegree_mul_le.trans (Nat.add_le_add hdp
      (Polynomial.natDegree_map_le.trans hdq))).trans (by omega)
  have hf : Continuous (fun t : ℝ => r.eval (t : ℂ)) := by fun_prop
  have hm (k : ℕ) (hk : k ≤ 2*n) :
      (∫ t in (0:ℝ)..1, (t : ℂ)^k * r.eval (t : ℂ)) = 0 := by
    simpa only [r, Polynomial.eval_mul, core_conj_eval] using h k hk
  have hz := core_test hf hm (r.map (starRingEnd ℂ)) (Polynomial.natDegree_map_le.trans hd)
  have he (t : ℝ) : (r.map (starRingEnd ℂ)).eval (t : ℂ) * r.eval (t : ℂ) =
      ((‖r.eval (t : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    rw [core_conj_eval, mul_comm, Complex.mul_conj, Complex.sq_norm]
  simp_rw [he] at hz
  rw [intervalIntegral.integral_ofReal] at hz
  obtain ⟨t, ht, hrt⟩ := core_nonroot r hr
  exact core_pos (hf.norm.pow 2) (fun _ => sq_nonneg _) ht
    (sq_pos_of_pos (norm_pos_iff.mpr hrt)) (Complex.ofReal_eq_zero.mp hz)

#check Polynomial.map_ne_zero_iff
#check integral_eq_zero_iff_of_nonneg_ae
#check ae_restrict_iff'
#check IsOpen.measure_pos
#check Complex.betaIntegral_eq_integral
#check Complex.betaIntegral_eval_nat_add_one_right
#check Complex.betaIntegral_recurrence_right
#check Complex.betaIntegral_ofReal
#check intervalIntegral.integral_mul_deriv_eq_deriv_mul
#check integral_pow
#check Nat.choose_mul_factorial_mul_factorial
#check Polynomial.shiftedLegendre
#find _ → _ → 0 < ∫ t in _.._, _ t
```

```lean
open scoped Polynomial

theorem pade_endpoint_divisibility {R : Type*} [CommRing R]
    (m : ℕ) (h : ℕ → R) (P Q : R) (hpq : IsCoprime P Q)
    (he : (∑ i ∈ Finset.range (m + 1), h i * P ^ i * Q ^ (m - i)) = 0) :
    P ∣ h 0 ∧ Q ∣ h m := by
  classical
  let π (d : R) := Ideal.Quotient.mk (Ideal.span {d})
  have kill (d : R) : π d d = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton d))
  have strip (d a u z : R) (hu : π d u * π d a = 1)
      (hz : π d z * π d a ^ m = 0) : d ∣ z := by
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π d z = 0
    calc
      π d z = π d z * (π d u * π d a) ^ m := by rw [hu, one_pow, mul_one]
      _ = (π d z * π d a ^ m) * π d u ^ m := by rw [mul_pow]; ring
      _ = 0 := by rw [hz, zero_mul]
  have endpoint (d : R) (i : ℕ) (hi : i ≤ m)
      (hz : ∀ j ∈ Finset.range (m + 1), j ≠ i →
        π d (h j) * π d P ^ j * π d Q ^ (m - j) = 0) :
      π d (h i) * π d P ^ i * π d Q ^ (m - i) = 0 := by
    have e := congrArg (π d) he
    simp only [map_sum, map_mul, map_pow, map_zero] at e
    have hi' : i ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single i hz (fun hn => (hn hi').elim)] at e
    exact e
  obtain ⟨u, v, huv⟩ := hpq
  constructor
  · have hu := congrArg (π P) huv
    simp only [map_add, map_mul, kill, mul_zero, zero_add, map_one] at hu
    apply strip P Q v (h 0) hu
    have hz := endpoint P 0 (Nat.zero_le m) (by
      intro j _ hj
      rw [kill, zero_pow hj, mul_zero, zero_mul])
    simpa only [pow_zero, mul_one, Nat.sub_zero] using hz
  · have hu := congrArg (π Q) huv
    simp only [map_add, map_mul, kill, mul_zero, add_zero, map_one] at hu
    apply strip Q P u (h m) hu
    have hz := endpoint Q m le_rfl (by
      intro j hj hjm
      have := Finset.mem_range.mp hj
      have hn : m - j ≠ 0 := by omega
      rw [kill, zero_pow hn, mul_zero])
    simpa only [Nat.sub_self, pow_zero, mul_one] using hz

theorem pade_rational_root_degree_budget {K : Type*} [Field K]
    (B m : ℕ) (h : ℕ → K[X]) (P Q : K[X]) (hpq : IsCoprime P Q)
    (h0 : h 0 ≠ 0) (hm : h m ≠ 0)
    (hh : ∀ i ≤ m, (h i).natDegree ≤ B)
    (he : (∑ i ∈ Finset.range (m + 1), h i * P ^ i * Q ^ (m - i)) = 0) :
    P.natDegree ≤ B ∧ Q.natDegree ≤ B := by
  obtain ⟨hp, hq⟩ := pade_endpoint_divisibility m h P Q hpq he
  exact ⟨(Polynomial.natDegree_le_of_dvd hp h0).trans (hh 0 (Nat.zero_le m)),
    (Polynomial.natDegree_le_of_dvd hq hm).trans (hh m le_rfl)⟩

theorem pade_denominator_nonzero_at_origin {K L : Type*} [Field K]
    [CommRing L] [Nontrivial L] (f : K →+* L) (P Q : K[X])
    (hpq : IsCoprime P Q) (w : L) (hres : f (P.eval 0) = w * f (Q.eval 0)) :
    Q.eval 0 ≠ 0 := by
  intro hn
  have hp : P.eval 0 = 0 := by
    apply f.injective
    simpa only [hn, map_zero, mul_zero] using hres
  obtain ⟨u, v, h⟩ := hpq
  have e := congrArg (Polynomial.eval (0 : K)) h
  exact zero_ne_one (by simpa only [Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_one, hp, hn, mul_zero, add_zero] using e)
```

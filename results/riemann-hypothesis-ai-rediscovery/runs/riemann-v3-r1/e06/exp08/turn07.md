```lean
open scoped BigOperators ComplexConjugate
open Complex

theorem cluster_three_discriminant (x y z : ℂ) (S : ℕ → ℂ)
    (hS : ∀ k, S k = x^k + y^k + z^k) :
    S 0 * (S 2 * S 4 - S 3 ^ 2) - S 1 * (S 1 * S 4 - S 2 * S 3) +
      S 2 * (S 1 * S 3 - S 2 ^ 2) = ((x-y) * (x-z) * (y-z)) ^ 2 := by
  simp only [hS]
  ring

theorem cluster_three_conjugate_discriminant (x : ℝ) (z : ℂ) :
    ((((x : ℂ)-z) * ((x : ℂ)-conj z) * (z-conj z)) ^ 2).re =
      -4 * (Complex.normSq ((x : ℂ)-z)) ^ 2 * z.im ^ 2 := by
  simp [Complex.normSq_apply, pow_two, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im] <;> ring

theorem cluster_real_interpolant (U : Finset ℂ)
    (hU : ∀ z ∈ U, conj z ∈ U) (r : ℂ → ℂ)
    (hr : ∀ z ∈ U, conj (r (conj z)) = r z) :
    ∃ v : ℕ → ℝ, ∀ z ∈ U,
      (∑ k ∈ Finset.range U.card, (v k : ℂ) * z ^ k) = r z := by
  classical
  have hi : Set.InjOn (id : ℂ → ℂ) (U : Set ℂ) := fun _ _ _ _ h => h
  let p : Polynomial ℂ := Lagrange.interpolate U (id : ℂ → ℂ) r
  have hp {z : ℂ} (hz : z ∈ U) : p.eval z = r z :=
    Lagrange.eval_interpolate_at_node r hi hz
  by_cases h0 : p = 0
  · refine ⟨fun _ => 0, fun z hz => ?_⟩
    simpa [h0] using hp hz
  have hd : p.degree < (U.card : WithBot ℕ) := Lagrange.degree_interpolate_lt r hi
  rw [Polynomial.degree_eq_natDegree h0] at hd
  have hlt : p.natDegree < U.card := by exact_mod_cast hd
  have H (z : ℂ) (hz : z ∈ U) :
      ∑ k ∈ Finset.range U.card, p.coeff k * z ^ k = r z := calc
    _ = ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * z ^ k := by
      symm
      apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hlt))
      intro k _ hk
      have hk' : ¬ k < p.natDegree + 1 := fun h => hk (Finset.mem_range.mpr h)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (show p.natDegree < k by omega), zero_mul]
    _ = r z := (Polynomial.eval_eq_sum_range (p := p) z).symm.trans (hp hz)
  have hc (b : ℂ) : (b.re : ℂ) = (b + conj b) / 2 := by
    apply (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).2
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im] <;> ring
  refine ⟨fun k => (p.coeff k).re, ?_⟩
  intro z hz
  have H₂ := congrArg (fun w : ℂ => conj w) (H (conj z) (hU z hz))
  simp only [map_sum, map_mul, map_pow, Complex.conj_conj, hr z hz] at H₂
  calc
    (∑ k ∈ Finset.range U.card, ((p.coeff k).re : ℂ) * z ^ k) =
        (∑ k ∈ Finset.range U.card,
          (p.coeff k * z ^ k + conj (p.coeff k) * z ^ k)) / 2 := by
      apply (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).2
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hc]
      ring
    _ = r z := by rw [Finset.sum_add_distrib, H z hz, H₂]; ring

theorem cluster_weighted_hankel (U : Finset ℂ) (m : ℂ → ℝ) (N : ℕ) (v : ℕ → ℝ) :
    (∑ z ∈ U, (m z : ℂ) * (∑ j ∈ Finset.range N, (v j : ℂ) * z ^ j) ^ 2) =
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        (v j : ℂ) * (v k : ℂ) * ∑ z ∈ U, (m z : ℂ) * z ^ (j+k) := by
  classical
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := U) (t := Finset.range N)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm (s := U) (t := Finset.range N)]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [pow_add]
  ring

theorem cluster_nonreal_witness (U : Finset ℂ)
    (hU : ∀ z ∈ U, conj z ∈ U) (m : ℂ → ℝ) (hm : ∀ z ∈ U, 0 < m z)
    {a : ℂ} (ha : a ∈ U) (hna : conj a ≠ a) :
    ∃ v : ℕ → ℝ,
      (∑ z ∈ U, (m z : ℂ) *
        (∑ k ∈ Finset.range U.card, (v k : ℂ) * z ^ k) ^ 2).re < 0 := by
  classical
  let r (z : ℂ) := if z = a then I else if z = conj a then -I else 0
  have hsym (z : ℂ) (_ : z ∈ U) : conj (r (conj z)) = r z := by
    by_cases h : z = a
    · subst z; simp [r, hna, hna.symm]
    by_cases h' : z = conj a
    · subst z; simp [r, hna, hna.symm]
    have h₁ : conj z ≠ a := by
      intro e
      exact h' (by simpa using congrArg (fun w : ℂ => conj w) e)
    have h₂ : conj z ≠ conj a := by
      intro e
      exact h (by simpa using congrArg (fun w : ℂ => conj w) e)
    simp [r, h, h', h₁, h₂]
  obtain ⟨v, hv⟩ := cluster_real_interpolant U hU r hsym
  refine ⟨v, ?_⟩
  have he : (∑ z ∈ U, (m z : ℂ) *
      (∑ k ∈ Finset.range U.card, (v k : ℂ) * z ^ k) ^ 2) =
      ∑ z ∈ U, ((if z = a then -(m a : ℂ) else 0) +
        (if z = conj a then -(m (conj a) : ℂ) else 0)) := by
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [hv z hz]
    by_cases h : z = a
    · subst z; simp [r, hna, hna.symm, Complex.I_sq]
    by_cases h' : z = conj a
    · subst z; simp [r, hna, hna.symm, Complex.I_sq]
    simp [r, h, h']
  rw [he, Finset.sum_add_distrib]
  simp [ha, hU a ha, Complex.add_re] <;> linarith [hm a ha, hm (conj a) (hU a ha)]

theorem cluster_hankel_psd_iff (U : Finset ℂ)
    (hU : ∀ z ∈ U, conj z ∈ U) (m : ℂ → ℝ) (hm : ∀ z ∈ U, 0 < m z) :
    (∀ v : ℕ → ℝ, 0 ≤
      (∑ j ∈ Finset.range U.card, ∑ k ∈ Finset.range U.card,
        (v j : ℂ) * (v k : ℂ) * ∑ z ∈ U, (m z : ℂ) * z ^ (j+k)).re) ↔
      ∀ z ∈ U, conj z = z := by
  classical
  constructor
  · intro h z hz
    by_contra hn
    obtain ⟨v, hv⟩ := cluster_nonreal_witness U hU m hm hz hn
    have hpos := h v
    rw [← cluster_weighted_hankel U m U.card v] at hpos
    exact (not_lt_of_ge hpos) hv
  · intro h v
    rw [← cluster_weighted_hankel U m U.card v, Complex.re_sum]
    apply Finset.sum_nonneg
    intro z hz
    have hz' : z = (z.re : ℂ) := by
      apply Complex.ext
      · rfl
      · have he := congrArg Complex.im (h z hz)
        simp only [Complex.conj_im] at he
        simp only [Complex.ofReal_im]
        linarith
    have hval : (∑ k ∈ Finset.range U.card, (v k : ℂ) * z ^ k) =
        (↑(∑ k ∈ Finset.range U.card, v k * z.re ^ k) : ℂ) := by
      push_cast <;> simp only [← hz']
    rw [hval, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg (hm z hz).le (sq_nonneg _)
```

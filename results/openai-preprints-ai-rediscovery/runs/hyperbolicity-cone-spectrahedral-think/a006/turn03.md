```lean
private theorem garding_eval_scale {ι : Type} {p : MvPolynomial ι ℝ} {d : ℕ}
    (hp : p.IsHomogeneous d) (w : ι → ℂ) (v : ℂ) :
    MvPolynomial.eval₂ (algebraMap ℝ ℂ) (fun i => v * w i) p =
      v ^ d * MvPolynomial.eval₂ (algebraMap ℝ ℂ) w p := by
  classical
  have hd (m : ι →₀ ℕ) (hm : m ∈ p.support) : (∑ i ∈ m.support, m i) = d := by
    have hm' : p.coeff m ≠ 0 := by
      first
      | exact MvPolynomial.mem_support_iff.mp hm
      | exact Finsupp.mem_support_iff.mp hm
    have he := @hp m (by first | exact hm | exact hm')
    first
    | exact he
    | simpa [Finsupp.degree_apply, Finsupp.sum] using he
    | simpa [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul] using he
    | change (∑ i ∈ m.support, m i • (1 : ℕ)) = d at he
      simpa [nsmul_eq_mul] using he
  have heval (u : ι → ℂ) :
      MvPolynomial.eval₂ (algebraMap ℝ ℂ) u p =
        ∑ m ∈ p.support, algebraMap ℝ ℂ (p.coeff m) *
          (∏ i ∈ m.support, u i ^ m i) := by
    first
    | simp only [MvPolynomial.eval₂_eq, Finsupp.sum, Finsupp.prod] <;> rfl
    | rfl
  have hpow (m : ι →₀ ℕ) (s : Finset ι) :
      (∏ i ∈ s, v ^ m i) = v ^ (∑ i ∈ s, m i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simp [hi, ih, pow_add]
  simp only [heval, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  simp only [mul_pow, Finset.prod_mul_distrib, hpow, hd m hm]
  ring

set_option maxHeartbeats 1200000 in
theorem garding_binary_factorization {ι : Type} {p : MvPolynomial ι ℝ} {d : ℕ}
    (hp : p.IsHomogeneous d) (y b : ι → ℂ)
    (hy : MvPolynomial.eval₂ (algebraMap ℝ ℂ) y p ≠ 0) :
    ∃ s : Multiset ℂ, s.card = d ∧ ∀ z v : ℂ,
      MvPolynomial.eval₂ (algebraMap ℝ ℂ) (fun i => z * y i + v * b i) p =
        MvPolynomial.eval₂ (algebraMap ℝ ℂ) y p *
          (s.map (fun a => z - v * a)).prod := by
  classical
  let F (z v : ℂ) :=
    MvPolynomial.eval₂ (algebraMap ℝ ℂ) (fun i => z * y i + v * b i) p
  let q : Polynomial ℂ :=
    MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap ℝ ℂ))
      (fun i => Polynomial.X * Polynomial.C (y i) + Polynomial.C (b i)) p
  have hslice (f : MvPolynomial ι ℝ) (t : ℂ) :
      (MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap ℝ ℂ))
        (fun i => Polynomial.X * Polynomial.C (y i) + Polynomial.C (b i)) f).eval t =
      MvPolynomial.eval₂ (algebraMap ℝ ℂ) (fun i => t * y i + b i) f := by
    induction f using MvPolynomial.induction_on
    · simp
    · rename_i f g hf hg
      simp only [MvPolynomial.eval₂_add, Polynomial.eval_add, hf, hg]
    · rename_i f i hf
      simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Polynomial.eval_mul,
        Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, hf]
  have hscale (t v : ℂ) : F (v * t) v = v ^ d * F t 1 := by
    simpa only [F, one_mul, mul_add, mul_assoc] using
      garding_eval_scale hp (fun i => t * y i + b i) v
  have hfactor : q = Polynomial.C q.leadingCoeff *
      (q.roots.map (fun a => (Polynomial.X : Polynomial ℂ) - Polynomial.C a)).prod := by
    by_cases hq : q = 0
    · simp [hq]
    · first
      | exact (IsAlgClosed.splits q).eq_prod_roots
      | exact Polynomial.eq_prod_roots_of_splits_id _ (IsAlgClosed.splits _)
      | exact (IsAlgClosed.splits q).C_leadingCoeff_mul_prod_multiset_X_sub_C.symm
      | apply Polynomial.eq_prod_roots_of_splits_id <;> apply IsAlgClosed.splits
  have hevalProd (s : Multiset ℂ) (t : ℂ) :
      ((s.map (fun a => (Polynomial.X : Polynomial ℂ) - Polynomial.C a)).prod).eval t =
        (s.map (fun a => t - a)).prod := by
    induction s using Multiset.induction_on
    · simp
    · rename_i a s ih
      simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, ih]
  have hF (t : ℂ) :
      F t 1 = q.leadingCoeff * (q.roots.map (fun a => t - a)).prod := by
    calc
      F t 1 = q.eval t := by simpa only [F, q, one_mul] using (hslice p t).symm
      _ = _ := by
        simpa only [Polynomial.eval_mul, Polynomial.eval_C, hevalProd] using
          congrArg (Polynomial.eval t) hfactor
  let R (z v : ℂ) := (q.roots.map (fun a => z - v * a)).prod
  have hprodScale (s : Multiset ℂ) (t v : ℂ) :
      (s.map (fun a => v * t - v * a)).prod =
        v ^ s.card * (s.map (fun a => t - a)).prod := by
    induction s using Multiset.induction_on
    · simp
    · rename_i a s ih
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ, ih]
      ring
  let n := q.roots.card
  have hexp : (n - d) + d = (d - n) + n := by omega
  have hraw (t v : ℂ) :
      v ^ (n - d) * F (v * t) v =
        v ^ (d - n) * (q.leadingCoeff * R (v * t) v) := by
    calc
      _ = v ^ ((n - d) + d) * (q.leadingCoeff * (q.roots.map (fun a => t - a)).prod) := by
        rw [hscale, hF, pow_add]
        ring
      _ = _ := by
        rw [hexp, pow_add, show R (v * t) v =
          v ^ n * (q.roots.map (fun a => t - a)).prod from hprodScale q.roots t v]
        ring
  have hcontF (f : MvPolynomial ι ℝ) (z : ℂ) :
      Continuous (fun v : ℂ =>
        MvPolynomial.eval₂ (algebraMap ℝ ℂ) (fun i => z * y i + v * b i) f) := by
    induction f using MvPolynomial.induction_on
    · simp only [MvPolynomial.eval₂_C]
      exact continuous_const
    · rename_i f g hf hg
      simpa only [MvPolynomial.eval₂_add] using hf.add hg
    · rename_i f i hf
      simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
      exact hf.mul (continuous_const.add (continuous_id.mul continuous_const))
  have hcontR (s : Multiset ℂ) (z : ℂ) :
      Continuous (fun v : ℂ => (s.map (fun a => z - v * a)).prod) := by
    induction s using Multiset.induction_on
    · simp only [Multiset.map_zero, Multiset.prod_zero]
      exact continuous_const
    · rename_i a s ih
      simp only [Multiset.map_cons, Multiset.prod_cons]
      exact (continuous_const.sub (continuous_id.mul continuous_const)).mul ih
  have hall (z v : ℂ) : v ^ (n - d) * F z v =
      v ^ (d - n) * (q.leadingCoeff * R z v) := by
    have hh : (fun u : ℂ => u ^ (n - d) * F z u) =
        (fun u : ℂ => u ^ (d - n) * (q.leadingCoeff * R z u)) := by
      apply (dense_compl_singleton (0 : ℂ)).equalizer
      · exact (continuous_id.pow _).mul (hcontF p z)
      · exact (continuous_id.pow _).mul (continuous_const.mul (hcontR q.roots z))
      · intro u hu
        have hu' : u ≠ 0 := hu
        have hz : u * (z / u) = z := by field_simp [hu'] <;> ring
        simpa only [hz] using hraw (z / u) u
    exact congrFun hh v
  have hzero := hall 1 0
  have hFzero : F 1 0 = MvPolynomial.eval₂ (algebraMap ℝ ℂ) y p := by simp [F]
  have hRzero : R 1 0 = 1 := by
    have aux (s : Multiset ℂ) : (s.map (fun a => (1 : ℂ) - 0 * a)).prod = 1 := by
      induction s using Multiset.induction_on
      · simp
      · rename_i a s ih
        rw [Multiset.map_cons, Multiset.prod_cons, ih]
        simp
    exact aux q.roots
  rw [hFzero, hRzero, mul_one] at hzero
  have hn : n = d := by
    rcases lt_trichotomy n d with h | h | h
    · exfalso
      apply hy
      simpa [Nat.sub_eq_zero_of_le h.le, zero_pow (Nat.sub_pos_of_lt h).ne'] using hzero
    · exact h
    · exfalso
      have hq : q ≠ 0 := by
        intro hq
        have hn0 : n = 0 := by simp [n, hq]
        omega
      apply (Polynomial.leadingCoeff_ne_zero.mpr hq)
      simpa [Nat.sub_eq_zero_of_le h.le, zero_pow (Nat.sub_pos_of_lt h).ne'] using hzero.symm
  have hl : MvPolynomial.eval₂ (algebraMap ℝ ℂ) y p = q.leadingCoeff := by
    simpa [hn] using hzero
  refine ⟨q.roots, hn, ?_⟩
  intro z v
  change F z v = MvPolynomial.eval₂ (algebraMap ℝ ℂ) y p * R z v
  rw [hl]
  simpa [hn] using hall z v
```

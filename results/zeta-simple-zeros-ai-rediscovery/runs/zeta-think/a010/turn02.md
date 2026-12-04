```lean
open scoped BigOperators

set_option maxHeartbeats 1600000 in
theorem selberg_coprime_prime_log_sum_lower (n r K : ℕ)
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hK : 1 ≤ K) :
    Real.log (n : ℝ) - 1 ≤
      (∑ p ∈ ((Finset.Icc 1 n).filter Nat.Prime).filter (fun p => ¬ p ∣ r),
        Real.log (p : ℝ) / ((p : ℝ) - 1)) +
      (K : ℝ) + Real.log (r : ℝ) / (K : ℝ) := by
  classical
  let P := (Finset.Icc 1 n).filter Nat.Prime
  let w (p : ℕ) := Real.log (p : ℝ) / ((p : ℝ) - 1)
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hKR : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have primeP (p : ℕ) (hp : p ∈ P) : p.Prime := (Finset.mem_filter.mp hp).2
  have log₀ (p : ℕ) (hp : p.Prime) : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hp.one_le)
  have expandLog (m : ℕ) (hm : m ≠ 0) :
      Real.log (m : ℝ) =
        ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
    have he : (∏ p ∈ m.primeFactors, p ^ m.factorization p) = m := by
      first
      | exact Nat.prod_factorization_pow_eq_self hm
      | simpa [Finsupp.prod] using Nat.factorization_prod_pow_eq_self hm
      | simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hm
      | exact?
    calc
      Real.log (m : ℝ) =
          Real.log (∏ p ∈ m.primeFactors, (p : ℝ) ^ m.factorization p) := by
            apply congrArg Real.log
            exact_mod_cast he.symm
      _ = ∑ p ∈ m.primeFactors, Real.log ((p : ℝ) ^ m.factorization p) := by
            apply Real.log_prod
            intro p hp
            exact pow_ne_zero _ (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero)
      _ = _ := by simp only [Real.log_pow]
  have logFacLower (j : ℕ) :
      (j : ℝ) * Real.log (j : ℝ) - j ≤ Real.log (j.factorial : ℝ) := by
    induction j with
    | zero => norm_num
    | succ j ih =>
      by_cases hz : j = 0
      · subst j
        norm_num
      · have hj : (0 : ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero hz
        have hl := Real.log_le_sub_one_of_pos
          (show 0 < ((j : ℝ) + 1) / j by positivity)
        rw [Real.log_div (by positivity) hj.ne'] at hl
        have hstep : (Real.log ((j : ℝ) + 1) - Real.log (j : ℝ) + 1) * j ≤
            (j : ℝ) + 1 := (le_div_iff₀ hj).mp (by linarith only [hl])
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
          Real.log_mul (by positivity) (by exact_mod_cast Nat.factorial_ne_zero j)]
        nlinarith only [ih, hstep]
  have facBound (p : ℕ) (hp : p.Prime) :
      (p - 1) * n.factorial.factorization p ≤ n := by
    letI : Fact p.Prime := ⟨hp⟩
    have hp₁ := hp.one_lt
    have hne := Nat.factorial_ne_zero n
    have hleg : (p - 1) * n.factorial.factorization p = n - (p.digits n).sum := by
      first
      | apply Nat.sub_one_mul_factorization_factorial <;> first | assumption | omega
      | have he : n.factorial.factorization p = padicValNat p n.factorial := by
          first
          | exact Nat.factorization_def _ hp
          | exact (padicValNat_def' hp).symm
          | exact?
          | symm; exact?
        rw [he]
        first
        | apply sub_one_mul_padicValNat_factorial <;> first | assumption | omega
        | exact?
      | exact?
    rw [hleg]
    exact Nat.sub_le _ _
  have subP : n.factorial.primeFactors ⊆ P := by
    intro p hp
    obtain ⟨hpp, hd, _⟩ := Nat.mem_primeFactors.mp hp
    have bound (j : ℕ) (hj : p ∣ j.factorial) : p ≤ j := by
      induction j with
      | zero =>
        have h := Nat.le_of_dvd (by decide : 0 < 1) (show p ∣ 1 from hj)
        have := hpp.one_lt
        omega
      | succ j ih =>
        rw [Nat.factorial_succ] at hj
        rcases hpp.dvd_mul.mp hj with hd' | hd'
        · exact Nat.le_of_dvd (Nat.succ_pos _) hd'
        · exact (ih hd').trans (Nat.le_succ _)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.one_le, bound n hd⟩, hpp⟩
  have hall : Real.log (n : ℝ) - 1 ≤ ∑ p ∈ P, w p := by
    have hu : Real.log (n.factorial : ℝ) ≤ (n : ℝ) * ∑ p ∈ P, w p := by
      rw [expandLog _ (Nat.factorial_ne_zero _), Finset.mul_sum]
      calc
        _ ≤ ∑ p ∈ n.factorial.primeFactors, (n : ℝ) * w p := by
          apply Finset.sum_le_sum
          intro p hp
          have hpp := (Nat.mem_primeFactors.mp hp).1
          have hpr : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
          have hb : ((p - 1 : ℕ) : ℝ) * (n.factorial.factorization p : ℝ) ≤ n := by
            exact_mod_cast facBound p hpp
          rw [Nat.cast_sub hpp.one_le, Nat.cast_one] at hb
          have hq : (n.factorial.factorization p : ℝ) ≤ (n : ℝ) / ((p : ℝ) - 1) :=
            (le_div_iff₀ (by linarith : 0 < (p : ℝ) - 1)).mpr (by simpa [mul_comm] using hb)
          calc
            _ ≤ ((n : ℝ) / ((p : ℝ) - 1)) * Real.log (p : ℝ) :=
              mul_le_mul_of_nonneg_right hq (log₀ p hpp)
            _ = _ := by simp only [w, div_eq_mul_inv]; ring
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg subP (by
          intro p hp _
          have hpp := primeP p hp
          have hpr : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_le
          exact mul_nonneg hnR.le (div_nonneg (log₀ p hpp) (sub_nonneg.mpr hpr)))
    by_contra! hbad
    have hh := mul_lt_mul_of_pos_left hbad hnR
    nlinarith only [logFacLower n, hu, hh]
  have hsplit (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
      (∑ p ∈ S, w p) ≤
        (∑ p ∈ S.filter (fun p => ¬ p ∣ r), w p) +
        (∑ _p ∈ S.filter (fun p => p ≤ K), (1 : ℝ)) +
        ∑ p ∈ S.filter (fun p => p ∣ r), Real.log (p : ℝ) / (K : ℝ) := by
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := hS p hp
    have hpr : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
    by_cases hd : p ∣ r
    · by_cases hc : p ≤ K
      · have hw : w p ≤ 1 := (div_le_one (by linarith : 0 < (p : ℝ) - 1)).mpr
          (Real.log_le_sub_one_of_pos (by linarith))
        have hq := div_nonneg (log₀ p hpp) hKR.le
        simpa [hd, hc] using
          (show w p ≤ 1 + Real.log (p : ℝ) / (K : ℝ) by linarith only [hw, hq])
      · have hkp : (K : ℝ) + 1 ≤ p := by exact_mod_cast (show K + 1 ≤ p by omega)
        have hq := div_le_div_of_nonneg_left (log₀ p hpp) hKR
          (show (K : ℝ) ≤ (p : ℝ) - 1 by linarith)
        simpa [w, hd, hc] using hq
    · by_cases hc : p ≤ K <;> simp [hd, hc]
  have hsmall : (∑ _p ∈ P.filter (fun p => p ≤ K), (1 : ℝ)) ≤ K := by
    have hs : P.filter (fun p => p ≤ K) ⊆ Finset.Icc 1 K := by
      intro p hp
      obtain ⟨hm, hk⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨(primeP p hm).one_le, hk⟩
    have hc : (P.filter (fun p => p ≤ K)).card ≤ K := by
      simpa [Nat.card_Icc] using Finset.card_le_card hs
    simpa using (show ((P.filter (fun p => p ≤ K)).card : ℝ) ≤ K by exact_mod_cast hc)
  have hlarge : (∑ p ∈ P.filter (fun p => p ∣ r), Real.log (p : ℝ) / (K : ℝ)) ≤
      Real.log (r : ℝ) / (K : ℝ) := by
    rw [← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ hKR.le
    have hs : P.filter (fun p => p ∣ r) ⊆ r.primeFactors := by
      intro p hp
      obtain ⟨hm, hd⟩ := Finset.mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨primeP p hm, hd, by omega⟩
    calc
      _ ≤ ∑ p ∈ r.primeFactors, Real.log (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hs (fun p hp _ =>
          log₀ p (Nat.mem_primeFactors.mp hp).1)
      _ ≤ ∑ p ∈ r.primeFactors, (r.factorization p : ℝ) * Real.log (p : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        have hne : r.factorization p ≠ 0 := by
          apply Finsupp.mem_support_iff.mp
          simpa using hp
        have hone : (1 : ℝ) ≤ r.factorization p := by
          exact_mod_cast (show 1 ≤ r.factorization p by omega)
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hone (log₀ p (Nat.mem_primeFactors.mp hp).1)
      _ = _ := (expandLog r (by omega)).symm
  exact hall.trans ((hsplit P primeP).trans
    (add_le_add (add_le_add (le_refl _) hsmall) hlarge))
```

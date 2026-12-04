```lean
namespace MollifierDiagonal

noncomputable section

def indices (H : ℕ) := Finset.Icc 1 H
def mu (d : ℕ) : ℝ := (ArithmeticFunction.moebius d : ℤ)
def mass (H : ℕ) : ℝ := ∑ d ∈ indices H, mu d ^ 2 / (d.totient : ℝ)
def kernel (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

theorem kernel_dvd (n : ℕ) : kernel n ∣ n :=
  Nat.prod_primeFactors_dvd n

theorem kernel_squarefree (n : ℕ) : Squarefree (kernel n) :=
  Nat.squarefree_prod_primeFactors n

theorem mu_sq_of_squarefree {d : ℕ} (hd : Squarefree d) : mu d ^ 2 = 1 := by
  unfold mu
  rw [ArithmeticFunction.moebius_apply_of_squarefree hd]
  push_cast
  rw [← pow_mul, Nat.mul_comm _ 2, pow_mul]
  norm_num

private theorem prime_times_totient {p a : ℕ} (hp : p.Prime) (ha : p ∣ a) :
    (p*a).totient = p*a.totient := by
  first
  | exact Nat.totient_mul_of_prime_of_dvd hp ha
  | simpa only [mul_comm] using Nat.totient_mul_of_prime_of_dvd hp ha
  | exact Nat.totient_mul_of_prime_of_dvd ha hp
  | exact?
  | have extract (n : ℕ) (hn : n ≠ 0) :
        ∃ e r : ℕ, n = p^e * r ∧ ¬ p ∣ r := by
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        by_cases h : p ∣ n
        · obtain ⟨b, rfl⟩ := h
          have hb : b ≠ 0 := by rintro rfl; simp at hn
          have hlt : b < p*b := by
            simpa only [one_mul] using
              (mul_lt_mul_of_pos_right hp.one_lt (Nat.pos_of_ne_zero hb))
          obtain ⟨e, r, he, hr⟩ := ih b hlt hb
          exact ⟨e+1, r, by rw [he, pow_succ]; ring, hr⟩
        · exact ⟨0, n, by simp, h⟩
    obtain ⟨b, rfl⟩ := ha
    by_cases hb : b = 0
    · simp [hb]
    obtain ⟨e, r, he, hr⟩ := extract b hb
    have hc : p.Coprime r := hp.coprime_iff_not_dvd.mpr hr
    have hmul (j : ℕ) : (p^j*r).totient = (p^j).totient*r.totient := by
      apply Nat.totient_mul
      first | exact hc.pow_left j | exact?
    have hpow (j : ℕ) : (p^(j+1)).totient = p^j*(p-1) := by
      first
      | exact Nat.totient_prime_pow_succ hp j
      | simpa only [mul_comm] using Nat.totient_prime_pow_succ hp j
      | exact?
    have he' : p*b = p^(e+1)*r := by rw [he, pow_succ]; ring
    rw [he', show p*(p^(e+1)*r) = p^(e+1+1)*r by rw [pow_succ p (e+1)]; ring,
      hmul (e+1+1), hmul (e+1), hpow (e+1), hpow e, pow_succ p e]
    ring

theorem totient_absorb (d m : ℕ) (hm : m ≠ 0)
    (hall : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ d) :
    (d*m).totient = d.totient*m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h1 : m = 1
    · simp [h1]
    obtain ⟨p, hp, k, rfl⟩ := Nat.exists_prime_and_dvd h1
    have hk0 : k ≠ 0 := by rintro rfl; simp at hm
    have hklt : k < p*k := by
      simpa only [one_mul] using
        (mul_lt_mul_of_pos_right hp.one_lt (Nat.pos_of_ne_zero hk0))
    have hdk := ih k hklt hk0 (fun q hq hqk => hall q hq (dvd_mul_of_dvd_right hqk p))
    have hpd : p ∣ d := hall p hp ⟨k, rfl⟩
    have hpt : p ∣ d*k := hpd.trans ⟨k, rfl⟩
    rw [show d*(p*k) = p*(d*k) by ring, prime_times_totient hp hpt, hdk]
    ring

theorem prime_support_prod {p d : ℕ} (hp : p.Prime) (s : Finset ℕ)
    (hs : ∀ n ∈ s, p ∣ n → p ∣ d) (h : p ∣ ∏ n ∈ s, n) : p ∣ d := by
  induction s using Finset.induction_on with
  | empty => simp [hp.not_dvd_one] at h
  | @insert n s hn ih =>
    rw [Finset.prod_insert hn] at h
    rcases hp.dvd_mul.mp h with h | h
    · exact hs n (Finset.mem_insert_self ..) h
    · exact ih (fun a ha => hs a (Finset.mem_insert_of_mem ha)) h

theorem fiber_bound (d : ℕ) (hd : 0 < d) (s : Finset ℕ)
    (hpos : ∀ n ∈ s, 0 < n) (hdvd : ∀ n ∈ s, d ∣ n)
    (hsupp : ∀ n ∈ s, ∀ p : ℕ, p.Prime → p ∣ n → p ∣ d) :
    ∑ n ∈ s, 1 / (n : ℝ) ≤ 1 / (d.totient : ℝ) := by
  let M := ∏ n ∈ s, n
  let t := fun n => d*(M/n)
  have hM : 0 < M := Finset.prod_pos hpos
  have hdiv (n : ℕ) (hn : n ∈ s) : n ∣ M := Finset.dvd_prod_of_mem id hn
  have hcan (n : ℕ) (hn : n ∈ s) : M/n*n = M := Nat.div_mul_cancel (hdiv n hn)
  have htmem (n : ℕ) (hn : n ∈ s) : t n ∈ M.divisors := by
    apply Nat.mem_divisors.mpr
    refine ⟨?_, hM.ne'⟩
    obtain ⟨a, ha⟩ := hdvd n hn
    refine ⟨a, ?_⟩
    calc
      M = M/n*n := (hcan n hn).symm
      _ = d*(M/n)*a := by rw [ha]; ring
  have hq (n : ℕ) (hn : n ∈ s) : 0 < M/n :=
    Nat.div_pos (Nat.le_of_dvd hM (hdiv n hn)) (hpos n hn)
  have hinj : Set.InjOn t (↑s : Set ℕ) := by
    intro a ha b hb hab
    have he : M/a = M/b := Nat.eq_of_mul_eq_mul_left hd hab
    have hb' := hcan b hb
    rw [← he] at hb'
    exact Nat.eq_of_mul_eq_mul_left (hq a ha) ((hcan a ha).trans hb'.symm)
  have ht (n : ℕ) (hn : n ∈ s) : (t n).totient = d.totient*(M/n) := by
    apply totient_absorb d (M/n) (hq n hn).ne'
    intro p hp hpn
    apply prime_support_prod hp s (fun a ha => hsupp a ha p hp)
    exact hpn.trans (by
      show M/n ∣ M
      exact ⟨n, (hcan n hn).symm⟩)
  have hsum : ∑ n ∈ s, (t n).totient ≤ M := calc
    _ = ∑ j ∈ s.image t, j.totient := (Finset.sum_image hinj).symm
    _ ≤ ∑ j ∈ M.divisors, j.totient := Finset.sum_le_sum_of_subset_of_nonneg
      (by intro j hj; obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hj; exact htmem n hn)
      (by intros; omega)
    _ = _ := Nat.sum_totient M
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hφ : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  calc
    _ = (∑ n ∈ s, ((t n).totient : ℝ)) / ((M : ℝ)*d.totient) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn' : (0 : ℝ) < n := by exact_mod_cast hpos n hn
      have hf : ((M/n : ℕ) : ℝ)*n = M := by exact_mod_cast hcan n hn
      apply (div_eq_div_iff hn'.ne' (mul_pos hMr hφ).ne').mpr
      rw [ht n hn, Nat.cast_mul, ← hf]
      ring
    _ ≤ (M : ℝ) / ((M : ℝ)*d.totient) := by
      apply div_le_div_of_nonneg_right _ (mul_pos hMr hφ).le
      exact_mod_cast hsum
    _ = _ := by field_simp [hMr.ne', hφ.ne']

theorem harmonic_le_mass (H : ℕ) :
    ∑ n ∈ indices H, 1 / (n : ℝ) ≤ mass H := by
  have hki (n : ℕ) (hn : n ∈ indices H) : kernel n ∈ indices H := by
    have hb := Finset.mem_Icc.mp hn
    exact Finset.mem_Icc.mpr
      ⟨Nat.pos_of_dvd_of_pos (kernel_dvd n) hb.1, (Nat.le_of_dvd hb.1 (kernel_dvd n)).trans hb.2⟩
  calc
    _ = ∑ n ∈ indices H, ∑ d ∈ indices H,
        (if kernel n = d then 1 / (n : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      simp [hki n hn]
    _ = ∑ d ∈ indices H, ∑ n ∈ indices H,
        (if kernel n = d then 1 / (n : ℝ) else 0) := Finset.sum_comm
    _ ≤ _ := by
      refine Finset.sum_le_sum fun d hd => ?_
      rw [← Finset.sum_filter]
      let s := (indices H).filter (fun n => kernel n = d)
      change ∑ n ∈ s, 1 / (n : ℝ) ≤ mu d ^ 2 / (d.totient : ℝ)
      have hs (n : ℕ) (hn : n ∈ s) := Finset.mem_filter.mp hn
      have hnpos (n : ℕ) (hn : n ∈ s) : 0 < n := (Finset.mem_Icc.mp (hs n hn).1).1
      by_cases he : s.Nonempty
      · obtain ⟨a, ha⟩ := he
        have hsq := kernel_squarefree a
        rw [(hs a ha).2] at hsq
        rw [mu_sq_of_squarefree hsq]
        apply fiber_bound d (Finset.mem_Icc.mp hd).1 s hnpos
        · intro n hn
          rw [← (hs n hn).2]
          exact kernel_dvd n
        · intro n hn p hp hpn
          rw [← (hs n hn).2]
          apply Finset.dvd_prod_of_mem id
          exact Nat.mem_primeFactors.mpr ⟨hp, hpn, (hnpos n hn).ne'⟩
      · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty]
        positivity

theorem log_le_harmonic (H : ℕ) :
    Real.log ((H : ℝ) + 1) ≤ ∑ n ∈ indices H, 1 / (n : ℝ) := by
  induction H with
  | zero =>
    have he : indices 0 = ∅ := by
      ext n
      simp [indices]
    simp [he]
  | succ H ih =>
    have hi : indices (H+1) = insert (H+1) (indices H) := by
      ext n
      simp only [indices, Finset.mem_Icc, Finset.mem_insert]
      omega
    have hn : H+1 ∉ indices H := by simp [indices]
    rw [hi, Finset.sum_insert hn]
    simp only [Nat.cast_succ, Nat.cast_add, Nat.cast_one]
    let x := (H : ℝ) + 1
    have hx : 0 < x := by dsimp [x]; positivity
    have hx' : 0 < x+1 := by linarith
    have hstep : Real.log (x+1) - Real.log x ≤ 1/x := calc
      _ = Real.log ((x+1)/x) := (Real.log_div hx'.ne' hx.ne').symm
      _ ≤ (x+1)/x - 1 := Real.log_le_sub_one_of_pos (div_pos hx' hx)
      _ = _ := by field_simp [hx.ne'] <;> ring
    change Real.log x ≤ _ at ih
    change Real.log (x+1) ≤ 1/x + _
    linarith

theorem inverse_mass_le_inverse_log {H : ℕ} (hH : 1 ≤ H) :
    1 / mass H ≤ 1 / Real.log ((H : ℝ) + 1) := by
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  exact one_div_le_one_div_of_le (Real.log_pos (by linarith))
    ((log_le_harmonic H).trans (harmonic_le_mass H))

end
end MollifierDiagonal
```

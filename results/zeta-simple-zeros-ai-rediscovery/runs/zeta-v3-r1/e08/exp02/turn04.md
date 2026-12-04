```lean
namespace MollifierDiagonal

noncomputable section

def indices (H : ℕ) := Finset.Icc 1 H
def mu (d : ℕ) : ℝ := (ArithmeticFunction.moebius d : ℤ)
def mass (H : ℕ) : ℝ := ∑ d ∈ indices H, mu d ^ 2 / (d.totient : ℝ)
def kernel (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

theorem kernel_dvd (n : ℕ) : kernel n ∣ n := by
  unfold kernel
  first | exact Nat.prod_primeFactors_dvd n | exact?

theorem kernel_squarefree (n : ℕ) : Squarefree (kernel n) := by
  unfold kernel
  first
  | exact Nat.squarefree_prod_primeFactors n
  | apply Nat.squarefree_prod_of_prime
    exact fun p hp => Nat.prime_of_mem_primeFactors hp
  | exact?

theorem mu_sq_of_squarefree {d : ℕ} (hd : Squarefree d) : mu d ^ 2 = 1 := by
  unfold mu
  rw [ArithmeticFunction.moebius_apply_of_squarefree hd]
  push_cast
  rw [← pow_mul, Nat.mul_comm _ 2, pow_mul]
  norm_num

theorem totient_absorb (d m : ℕ) (hm : m ≠ 0)
    (hall : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ d) :
    (d*m).totient = d.totient*m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h1 : m = 1
    · simp [h1]
    obtain ⟨p, hp, k, rfl⟩ := Nat.exists_prime_and_dvd h1
    have hk0 : k ≠ 0 := by intro hk; simp [hk] at hm
    have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
    have hklt : k < p*k := by nlinarith only [hp.two_le, hkpos]
    have hdk := ih k hklt hk0 (fun q hq hqk => hall q hq (dvd_mul_of_dvd_right hqk p))
    have hpd := hall p hp (dvd_mul_right p k)
    have hpt : p ∣ d*k := dvd_mul_of_dvd_left hpd _
    have ht : (p*(d*k)).totient = p*(d*k).totient := by
      first
      | exact Nat.totient_mul_of_prime_of_dvd hp hpt
      | simpa [mul_comm] using Nat.totient_mul_of_prime_of_dvd hp hpt
      | exact?
    rw [show d*(p*k) = p*(d*k) by ring, ht, hdk]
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
    change d*(M/n) ∣ M
    simpa only [mul_comm n (M/n), hcan n hn] using Nat.mul_dvd_mul_right (M/n) (hdvd n hn)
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

end
end MollifierDiagonal
```

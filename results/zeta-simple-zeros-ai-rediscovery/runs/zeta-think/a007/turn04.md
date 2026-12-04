```lean
set_option maxHeartbeats 1200000 in
theorem truncated_divisor_square_interval_error (M A H : ℕ) (u : ℕ → ℕ) (w : ℕ → ℝ)
    (hu : ∀ d ∈ Finset.Icc 1 M, u d ≤ H) :
    |(∑ n ∈ Finset.Ioc A (A + H),
        (∑ d ∈ Finset.Icc 1 M, if d ∣ n ∧ n ≤ A + u d then w d else 0) ^ 2) -
      (∑ d ∈ Finset.Icc 1 M, ∑ e ∈ Finset.Icc 1 M,
        w d * w e * ((min (u d) (u e) : ℝ) / (Nat.lcm d e : ℝ)))| ≤
      (∑ d ∈ Finset.Icc 1 M, |w d|) ^ 2 := by
  classical
  let I := Finset.Icc 1 M
  let J := Finset.Ioc A (A + H)
  let P (n d : ℕ) := d ∣ n ∧ n ≤ A + u d
  let b (n d : ℕ) : ℝ := if P n d then w d else 0
  let K (d e : ℕ) := min (u d) (u e)
  let L (d e : ℕ) := Nat.lcm d e
  let c (l k : ℕ) : ℝ := ((Finset.Ioc A (A + k)).filter (fun n => l ∣ n)).card
  have discrepancy (l k : ℕ) (hl : 0 < l) : |c l k - (k : ℝ) / l| ≤ 1 := by
    have leq (j n : ℕ) : j ≤ n / l ↔ j * l ≤ n := Nat.le_div_iff_mul_le hl
    have ltq (n j : ℕ) : n / l < j ↔ n < j * l := by
      simpa only [not_le] using not_congr (leq j n)
    have himage : (Finset.Ioc A (A + k)).filter (fun n => l ∣ n) =
        (Finset.Ioc (A / l) ((A + k) / l)).image (fun j => j * l) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
      constructor
      · rintro ⟨⟨han, hnb⟩, hd⟩
        have he := Nat.div_mul_cancel hd
        refine ⟨n / l, ⟨(ltq A _).2 ?_, (leq _ _).2 ?_⟩, he⟩
        · simpa only [he] using han
        · simpa only [he] using hnb
      · rintro ⟨j, ⟨haj, hjb⟩, rfl⟩
        exact ⟨⟨(ltq _ _).1 haj, (leq _ _).1 hjb⟩, dvd_mul_left _ _⟩
    have hinj : Function.Injective (fun j : ℕ => j * l) := by
      intro a b hab
      change a * l = b * l at hab
      apply Nat.eq_of_mul_eq_mul_left hl
      simpa only [Nat.mul_comm l a, Nat.mul_comm l b] using hab
    have hcard : ((Finset.Ioc A (A + k)).filter (fun n => l ∣ n)).card =
        (A + k) / l - A / l := by
      rw [himage, Finset.card_image_of_injective _ hinj] <;>
        first | exact Nat.card_Ioc .. | simp
    have hq : A / l ≤ (A + k) / l := by
      have ha : A / l * l ≤ A := (leq _ _).1 le_rfl
      exact (leq _ _).2 (by omega)
    have hr : (0 : ℝ) < l := by exact_mod_cast hl
    have hfloor (n : ℕ) :
        ((n / l : ℕ) : ℝ) ≤ (n : ℝ) / l ∧
          (n : ℝ) / l < ((n / l : ℕ) : ℝ) + 1 := by
      constructor
      · apply (le_div_iff₀ hr).2
        exact_mod_cast (leq (n / l) n).1 le_rfl
      · apply (div_lt_iff₀ hr).2
        exact_mod_cast (ltq n (n / l + 1)).1 (Nat.lt_succ_self _)
    have hlen : (k : ℝ) / l = ((A + k : ℕ) : ℝ) / l - (A : ℝ) / l := by
      rw [Nat.cast_add, add_div]
      ring
    dsimp only [c]
    rw [hcard, Nat.cast_sub hq, hlen, abs_le]
    obtain ⟨ha₁, ha₂⟩ := hfloor A
    obtain ⟨hb₁, hb₂⟩ := hfloor (A + k)
    constructor <;> linarith
  have pairSum (d e : ℕ) (hd : d ∈ I) (he : e ∈ I) :
      (∑ n ∈ J, b n d * b n e) = w d * w e * c (L d e) (K d e) := by
    let S := (Finset.Ioc A (A + K d e)).filter (fun n => L d e ∣ n)
    have hcut (n : ℕ) : n ≤ A + K d e ↔ n ≤ A + u d ∧ n ≤ A + u e := by
      dsimp only [K]
      rcases le_total (u d) (u e) with h | h
      · rw [min_eq_left h]; omega
      · rw [min_eq_right h]; omega
    have hs : J.filter (fun n => P n d ∧ P n e) = S := by
      ext n
      simp only [J, S, P, L, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨han, _⟩, ⟨hdn, hnd⟩, hen, hne⟩
        exact ⟨⟨han, (hcut n).2 ⟨hnd, hne⟩⟩, Nat.lcm_dvd hdn hen⟩
      · rintro ⟨⟨han, hnk⟩, hl⟩
        obtain ⟨hnd, hne⟩ := (hcut n).1 hnk
        exact ⟨⟨han, hnd.trans (Nat.add_le_add_left (hu d hd) A)⟩,
          ⟨(Nat.dvd_lcm_left d e).trans hl, hnd⟩,
          (Nat.dvd_lcm_right d e).trans hl, hne⟩
    calc
      _ = ∑ n ∈ J, if P n d ∧ P n e then w d * w e else 0 := by
        apply Finset.sum_congr rfl
        intro n _
        by_cases h₁ : P n d <;> by_cases h₂ : P n e <;> simp [b, h₁, h₂]
      _ = _ := by
        rw [← Finset.sum_filter, hs]
        simp [S, c, nsmul_eq_mul, mul_comm]
  have expand : (∑ n ∈ J, (∑ d ∈ I, b n d) ^ 2) =
      ∑ d ∈ I, ∑ e ∈ I, w d * w e * c (L d e) (K d e) := by
    calc
      _ = ∑ n ∈ J, ∑ d ∈ I, ∑ e ∈ I, b n d * b n e := by
        apply Finset.sum_congr rfl
        intro n _
        rw [pow_two, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro d _
        rw [Finset.mul_sum]
      _ = ∑ d ∈ I, ∑ n ∈ J, ∑ e ∈ I, b n d * b n e := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro d hd
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun e he => pairSum d e hd he
  let E (d e : ℕ) := c (L d e) (K d e) - (K d e : ℝ) / (L d e : ℝ)
  have hdiff : (∑ n ∈ J, (∑ d ∈ I, b n d) ^ 2) -
      (∑ d ∈ I, ∑ e ∈ I, w d * w e * ((K d e : ℝ) / (L d e : ℝ))) =
      ∑ d ∈ I, ∑ e ∈ I, w d * w e * E d e := by
    rw [expand]
    simp only [E, mul_sub, Finset.sum_sub_distrib]
  change |(∑ n ∈ J, (∑ d ∈ I, b n d) ^ 2) -
    (∑ d ∈ I, ∑ e ∈ I, w d * w e * ((K d e : ℝ) / (L d e : ℝ)))| ≤
    (∑ d ∈ I, |w d|) ^ 2
  rw [hdiff]
  calc
    _ ≤ ∑ d ∈ I, |∑ e ∈ I, w d * w e * E d e| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ I, ∑ e ∈ I, |w d| * |w e| := by
      apply Finset.sum_le_sum
      intro d hd
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro e he
      have hd' : 0 < d := (Finset.mem_Icc.mp hd).1
      have he' : 0 < e := (Finset.mem_Icc.mp he).1
      have hl : 0 < L d e := by
        first
        | exact Nat.lcm_pos hd' he'
        | change 0 < Nat.lcm d e
          by_contra! hz
          have hh := Nat.gcd_mul_lcm d e
          rw [show Nat.lcm d e = 0 by omega, Nat.mul_zero] at hh
          have := Nat.mul_pos hd' he'
          omega
      rw [abs_mul, abs_mul]
      simpa only [E, mul_one] using
        mul_le_mul_of_nonneg_left (discrepancy (L d e) (K d e) hl)
          (mul_nonneg (abs_nonneg (w d)) (abs_nonneg (w e)))
    _ = _ := by
      rw [pow_two, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.mul_sum]
```

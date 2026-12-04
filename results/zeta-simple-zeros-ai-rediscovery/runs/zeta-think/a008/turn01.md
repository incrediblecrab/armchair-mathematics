```lean
set_option maxHeartbeats 800000 in
theorem interval_divisor_square_error
    (A B : ℕ) (hAB : A ≤ B) (D : Finset ℕ)
    (hD : ∀ d ∈ D, 0 < d) (w : ℕ → ℝ) :
    |(∑ n ∈ Finset.Ioc A B, (∑ d ∈ D, if d ∣ n then w d else 0) ^ 2) -
      ((B : ℝ) - A) * (∑ d ∈ D, ∑ e ∈ D, w d * w e / (Nat.lcm d e : ℝ))| ≤
      (∑ d ∈ D, |w d|) ^ 2 := by
  classical
  let I := Finset.Ioc A B
  let C (q : ℕ) : ℝ := ((I.filter (fun n => q ∣ n)).card : ℝ)
  let H : ℝ := (B : ℝ) - A
  have hcard (q : ℕ) (hq : 0 < q) :
      (I.filter (fun n => q ∣ n)).card = B / q - A / q := by
    have himage :
        (Finset.Ioc (A / q) (B / q)).image (fun k => k * q) =
          I.filter (fun n => q ∣ n) := by
      ext n
      simp only [I, Finset.mem_image, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨k, ⟨ha, hb⟩, rfl⟩
        refine ⟨⟨?_, (Nat.le_div_iff_mul_le hq).mp hb⟩, ⟨k, Nat.mul_comm k q⟩⟩
        exact lt_of_not_ge (fun h => ha.not_ge ((Nat.le_div_iff_mul_le hq).mpr h))
      · rintro ⟨⟨ha, hb⟩, hdvd⟩
        refine ⟨n / q, ⟨?_, Nat.div_le_div_right hb⟩, Nat.div_mul_cancel hdvd⟩
        apply lt_of_not_ge
        intro h
        have hle := (Nat.le_div_iff_mul_le hq).mp h
        rw [Nat.div_mul_cancel hdvd] at hle
        exact ha.not_ge hle
    have hi : Function.Injective (fun k : ℕ => k * q) := by
      intro i j hij
      exact Nat.eq_of_mul_eq_mul_right hq hij
    rw [← himage, Finset.card_image_of_injective _ hi] <;> simp
  have hdisc (q : ℕ) (hq : 0 < q) : |C q - H / (q : ℝ)| ≤ 1 := by
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq
    have hrem (n : ℕ) :
        ((n % q : ℕ) : ℝ) + (q : ℝ) * ((n / q : ℕ) : ℝ) = n := by
      exact_mod_cast Nat.mod_add_div n q
    have heq : C q - H / (q : ℝ) =
        (((A % q : ℕ) : ℝ) - ((B % q : ℕ) : ℝ)) / (q : ℝ) := by
      dsimp only [C, H]
      rw [hcard q hq, Nat.cast_sub (Nat.div_le_div_right hAB)]
      field_simp [ne_of_gt hqr] <;> nlinarith only [hrem A, hrem B]
    have ha : ((A % q : ℕ) : ℝ) < q := by exact_mod_cast Nat.mod_lt A hq
    have hb : ((B % q : ℕ) : ℝ) < q := by exact_mod_cast Nat.mod_lt B hq
    have ha₀ : (0 : ℝ) ≤ (A % q : ℕ) := Nat.cast_nonneg _
    have hb₀ : (0 : ℝ) ≤ (B % q : ℕ) := Nat.cast_nonneg _
    rw [heq, abs_div, abs_of_pos hqr]
    apply (div_le_iff₀ hqr).2
    rw [one_mul, abs_le]
    constructor <;> linarith only [ha, hb, ha₀, hb₀]
  have hlcm (d e n : ℕ) : Nat.lcm d e ∣ n ↔ d ∣ n ∧ e ∣ n :=
    ⟨fun h => ⟨dvd_trans (Nat.dvd_lcm_left d e) h, dvd_trans (Nat.dvd_lcm_right d e) h⟩,
      fun h => Nat.lcm_dvd h.1 h.2⟩
  have hexpand :
      (∑ n ∈ I, (∑ d ∈ D, if d ∣ n then w d else 0) ^ 2) =
        ∑ d ∈ D, ∑ e ∈ D, w d * w e * C (Nat.lcm d e) := by
    calc
      _ = ∑ n ∈ I, ∑ d ∈ D, ∑ e ∈ D,
            if Nat.lcm d e ∣ n then w d * w e else 0 := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [pow_two, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro d hd
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e he
        by_cases hd' : d ∣ n <;> by_cases he' : e ∣ n <;> simp [hlcm, hd', he']
      _ = ∑ d ∈ D, ∑ n ∈ I, ∑ e ∈ D,
            if Nat.lcm d e ∣ n then w d * w e else 0 := Finset.sum_comm
      _ = ∑ d ∈ D, ∑ e ∈ D, ∑ n ∈ I,
            if Nat.lcm d e ∣ n then w d * w e else 0 := by
        apply Finset.sum_congr rfl
        intro d hd
        exact Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro d hd
        apply Finset.sum_congr rfl
        intro e he
        rw [← Finset.sum_filter]
        simp [C, nsmul_eq_mul, mul_comm]
  let err (d e : ℕ) : ℝ := w d * w e * (C (Nat.lcm d e) - H / (Nat.lcm d e : ℝ))
  have hid :
      (∑ d ∈ D, ∑ e ∈ D, w d * w e * C (Nat.lcm d e)) -
        H * (∑ d ∈ D, ∑ e ∈ D, w d * w e / (Nat.lcm d e : ℝ)) =
        ∑ d ∈ D, ∑ e ∈ D, err d e := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    apply Finset.sum_congr rfl
    intro e he
    dsimp only [err]
    ring
  change |(∑ n ∈ I, (∑ d ∈ D, if d ∣ n then w d else 0) ^ 2) -
    H * (∑ d ∈ D, ∑ e ∈ D, w d * w e / (Nat.lcm d e : ℝ))| ≤ _
  rw [hexpand, hid]
  calc
    |∑ d ∈ D, ∑ e ∈ D, err d e| ≤ ∑ d ∈ D, |∑ e ∈ D, err d e| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ D, ∑ e ∈ D, |w d| * |w e| := by
      apply Finset.sum_le_sum
      intro d hd
      calc
        _ ≤ ∑ e ∈ D, |err d e| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro e he
          have hp := hdisc (Nat.lcm d e) (Nat.lcm_pos (hD d hd) (hD e he))
          dsimp only [err]
          rw [abs_mul, abs_mul]
          simpa only [mul_one] using
            (mul_le_mul_of_nonneg_left hp (mul_nonneg (abs_nonneg (w d)) (abs_nonneg (w e))))
    _ = _ := by
      rw [pow_two, Finset.sum_mul]
      simp only [Finset.mul_sum]
```

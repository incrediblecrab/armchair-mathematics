```lean
theorem selberg_inversion_on_truncated_multiples
    (M : ℕ) (m v : ℕ → ℝ)
    (hm : ∀ q : ℕ, 0 < q →
      (∑ a ∈ q.divisors, m a) = if q = 1 then 1 else 0)
    {r : ℕ} (hr : r ∈ Finset.Icc 1 M) :
    (∑ d ∈ (Finset.Icc 1 M).filter (fun d => r ∣ d),
      ∑ n ∈ (Finset.Icc 1 M).filter (fun n => d ∣ n), m (n / d) * v n) = v r := by
  classical
  let I := Finset.Icc 1 M
  have hrI : r ∈ I := hr
  have hrpos : 0 < r := (Finset.mem_Icc.mp hr).1
  have kernel (n : ℕ) (hn : n ∈ I) :
      (∑ d ∈ I.filter (fun d => r ∣ d ∧ d ∣ n), m (n / d)) =
        if n = r then 1 else 0 := by
    have hnpos : 0 < n := (Finset.mem_Icc.mp hn).1
    let D := I.filter (fun d => r ∣ d ∧ d ∣ n)
    let f : ℕ → ℕ := fun d => n / d
    have hfact {d : ℕ} (hd : d ∣ n) : d * f d = n := Nat.mul_div_cancel' hd
    have hfpos {d : ℕ} (hd : d ∣ n) : 0 < f d :=
      Nat.div_pos (Nat.le_of_dvd hnpos hd) (Nat.pos_of_dvd_of_pos hd hnpos)
    by_cases hrn : r ∣ n
    · obtain ⟨q, hnq⟩ := hrn
      have hqpos : 0 < q := by
        by_contra h
        have hz : q = 0 := by omega
        simp [hz] at hnq
        omega
      have hinj : Set.InjOn f (D : Set ℕ) := by
        intro a ha b hb he
        have ha' : a ∣ n := (Finset.mem_filter.mp ha).2.2
        have hb' : b ∣ n := (Finset.mem_filter.mp hb).2.2
        apply Nat.eq_of_mul_eq_mul_right (hfpos ha')
        calc
          a * f a = n := hfact ha'
          _ = b * f a := by rw [he]; exact (hfact hb').symm
      have himage : D.image f = q.divisors := by
        ext k
        constructor
        · intro hk
          obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hk
          obtain ⟨hrd, hdn⟩ := (Finset.mem_filter.mp hd).2
          obtain ⟨a, ha⟩ := hrd
          refine Nat.mem_divisors.mpr ⟨⟨a, ?_⟩, hqpos.ne'⟩
          apply Nat.eq_of_mul_eq_mul_left hrpos
          calc
            r * q = d * f d := hnq.symm.trans (hfact hdn).symm
            _ = r * (f d * a) := by rw [ha]; ring
        · intro hk
          obtain ⟨a, ha⟩ := (Nat.mem_divisors.mp hk).1
          have hN : n = (r * a) * k := by rw [hnq, ha]; ring
          have hd : r * a ∣ n := ⟨k, hN⟩
          have hp : 0 < r * a := Nat.pos_of_dvd_of_pos hd hnpos
          refine Finset.mem_image.mpr ⟨r * a, Finset.mem_filter.mpr ⟨?_, ⟨⟨a, rfl⟩, hd⟩⟩, ?_⟩
          · exact Finset.mem_Icc.mpr
              ⟨hp, (Nat.le_of_dvd hnpos hd).trans (Finset.mem_Icc.mp hn).2⟩
          · apply Nat.eq_of_mul_eq_mul_left hp
            exact (hfact hd).trans hN
      have hq1 : q = 1 ↔ n = r := by
        constructor
        · intro h
          simpa [h] using hnq
        · intro h
          apply Nat.eq_of_mul_eq_mul_left hrpos
          simpa only [mul_one] using hnq.symm.trans h
      calc
        (∑ d ∈ D, m (n / d)) = ∑ k ∈ D.image f, m k := by
          rw [Finset.sum_image (fun x hx y hy he => hinj hx hy he)]
        _ = ∑ k ∈ q.divisors, m k := by rw [himage]
        _ = _ := by simpa only [hq1] using hm q hqpos
    · have hne : n ≠ r := by rintro rfl; exact hrn dvd_rfl
      rw [if_neg hne]
      apply Finset.sum_eq_zero
      intro d hd
      obtain ⟨hrd, hdn⟩ := (Finset.mem_filter.mp hd).2
      exact (hrn (dvd_trans hrd hdn)).elim
  change (∑ d ∈ I.filter (fun d => r ∣ d),
    ∑ n ∈ I.filter (fun n => d ∣ n), m (n / d) * v n) = v r
  calc
    _ = ∑ d ∈ I, ∑ n ∈ I, if r ∣ d ∧ d ∣ n then m (n / d) * v n else 0 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d _
      by_cases h : r ∣ d <;> simp [h, Finset.sum_filter]
    _ = ∑ n ∈ I, ∑ d ∈ I, if r ∣ d ∧ d ∣ n then m (n / d) * v n else 0 :=
      Finset.sum_comm
    _ = ∑ n ∈ I, (if n = r then (1 : ℝ) else 0) * v n := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [← kernel n hn, Finset.sum_mul, Finset.sum_filter]
    _ = (if r = r then (1 : ℝ) else 0) * v r := by
      apply Finset.sum_eq_single r
      · intro b _ hbr
        simp [hbr]
      · intro h
        exact (h hrI).elim
    _ = v r := by simp
```

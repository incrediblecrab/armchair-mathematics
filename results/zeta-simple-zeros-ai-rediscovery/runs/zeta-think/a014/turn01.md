```lean
open scoped Classical in
theorem selberg_signed_multiple_coefficient_le_one (M d : ℕ) (hd : 0 < d)
    (u : ℕ → ℝ) (hu : ∀ n, |u n| ≤ 1) :
    let S := (Finset.Icc 1 M).filter (fun n : ℕ => Squarefree n)
    let w : ℕ → ℝ := fun n => 1 / (n.totient : ℝ)
    |(d : ℝ) * (∑ n ∈ S.filter (fun n => d ∣ n), u n * w n) /
        (∑ n ∈ S, w n)| ≤ 1 := by
  classical
  let S := (Finset.Icc 1 M).filter (fun n : ℕ => Squarefree n)
  let w : ℕ → ℝ := fun n => 1 / (n.totient : ℝ)
  let B := S.filter (fun n => d ∣ n)
  change |(d : ℝ) * (∑ n ∈ B, u n * w n) / (∑ n ∈ S, w n)| ≤ 1
  let P := B ×ˢ d.divisors
  let f : ℕ × ℕ → ℕ := fun x => x.1 / x.2
  have hdata (x : ℕ × ℕ) (hx : x ∈ P) :
      f x ∈ S ∧ x.2 ∣ d ∧ d ∣ x.1 ∧ x.2 * f x = x.1 ∧ Nat.Coprime x.2 (f x) := by
    have hx' : x.1 ∈ B ∧ x.2 ∈ d.divisors := Finset.mem_product.mp hx
    have hn : x.1 ∈ S ∧ d ∣ x.1 := Finset.mem_filter.mp hx'.1
    have hs : x.1 ∈ Finset.Icc 1 M ∧ Squarefree x.1 := Finset.mem_filter.mp hn.1
    have hpos : 0 < x.1 := (Finset.mem_Icc.mp hs.1).1
    have had : x.2 ∣ d := (Nat.mem_divisors.mp hx'.2).1
    have hm : x.2 * f x = x.1 := Nat.mul_div_cancel' (dvd_trans had hn.2)
    have hf : f x ∣ x.1 := ⟨x.2, hm.symm.trans (Nat.mul_comm _ _)⟩
    have hfp : 0 < f x := by
      by_contra h
      have hz : f x = 0 := by omega
      rw [hz, Nat.mul_zero] at hm
      omega
    have hcop : Nat.Coprime x.2 (f x) := by
      let g := Nat.gcd x.2 (f x)
      have hg : g * g ∣ x.1 := by
        calc
          g * g ∣ x.2 * f x := Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
          _ = x.1 := hm
      have hg' : IsUnit g := hs.2 g (by simpa only [pow_two] using hg)
      change g = 1
      simpa using hg'
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hfp, ?_⟩, ?_⟩, had, hn.2, hm, hcop⟩
    · exact (Nat.le_of_dvd hpos hf).trans (Finset.mem_Icc.mp hs.1).2
    · intro k hk
      exact hs.2 k (dvd_trans hk hf)

  -- From the quotient and d one recovers the removed divisor: it divides d
  -- and is coprime to the quotient, while their product is a multiple of d.
  have hinj : Set.InjOn f (P : Set (ℕ × ℕ)) := by
    intro x hx y hy he
    obtain ⟨_, hxd, hdx, hmx, hcx⟩ := hdata x hx
    obtain ⟨_, hyd, hdy, hmy, hcy⟩ := hdata y hy
    have cancel {a b k : ℕ} (hc : Nat.Coprime a k) (h : a ∣ b * k) : a ∣ b := by
      have h' : a ∣ k * b := by simpa only [Nat.mul_comm k b] using h
      first
      | exact hc.dvd_of_dvd_mul_right h
      | exact hc.dvd_of_dvd_mul_left h'
      | exact hc.dvd_of_dvd_mul_left h
      | exact hc.dvd_of_dvd_mul_right h'
      | exact?
    have hab : x.2 ∣ y.2 := cancel hcx (by
      rw [he, hmy]
      exact dvd_trans hxd hdy)
    have hba : y.2 ∣ x.2 := cancel hcy (by
      rw [← he, hmx]
      exact dvd_trans hyd hdx)
    have h₂ := Nat.dvd_antisymm hab hba
    exact Prod.ext (by rw [← hmx, ← hmy, h₂, he]) h₂

  have hφpos {k : ℕ} (hk : 0 < k) : 0 < k.totient := by
    first | exact Nat.totient_pos.mpr hk | exact Nat.totient_pos hk | exact?
  have hweight (x : ℕ × ℕ) (hx : x ∈ P) :
      (x.2.totient : ℝ) * w x.1 = w (f x) := by
    obtain ⟨hf, had, _, hm, hc⟩ := hdata x hx
    have hap : 0 < x.2 := Nat.pos_of_dvd_of_pos had hd
    have hfp : 0 < f x := (Finset.mem_Icc.mp (Finset.mem_filter.mp hf).1).1
    have haφ : (0 : ℝ) < (x.2.totient : ℝ) := by exact_mod_cast (hφpos hap)
    have hfφ : (0 : ℝ) < ((f x).totient : ℝ) := by exact_mod_cast (hφpos hfp)
    have hmφ : x.1.totient = x.2.totient * (f x).totient := by
      calc
        x.1.totient = (x.2 * f x).totient := congrArg Nat.totient hm.symm
        _ = _ := by first | exact Nat.totient_mul hc | exact Nat.totient_mul _ _ hc | exact?
    simp only [w, hmφ, Nat.cast_mul]
    field_simp [haφ.ne', hfφ.ne'] <;> ring
  have hsum : (∑ a ∈ d.divisors, (a.totient : ℝ)) = (d : ℝ) := by
    have hn : ∑ a ∈ d.divisors, a.totient = d := by
      first | exact Nat.sum_totient d | exact Nat.sum_totient | exact?
    exact_mod_cast hn
  have hw (n : ℕ) : 0 ≤ w n := by dsimp [w]; positivity
  have hW : 0 ≤ ∑ n ∈ S, w n := Finset.sum_nonneg fun n _ => hw n
  rw [abs_div, abs_of_nonneg hW]
  by_cases hz : (∑ n ∈ S, w n) = 0
  · simp [hz]
  apply (div_le_iff₀ (lt_of_le_of_ne hW (Ne.symm hz))).mpr
  rw [one_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  calc
    (d : ℝ) * |∑ n ∈ B, u n * w n| ≤ (d : ℝ) * ∑ n ∈ B, w n := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      calc
        |∑ n ∈ B, u n * w n| ≤ ∑ n ∈ B, |u n * w n| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ B, w n := by
          apply Finset.sum_le_sum
          intro n _
          rw [abs_mul, abs_of_nonneg (hw n)]
          simpa using mul_le_mul_of_nonneg_right (hu n) (hw n)
    _ = ∑ n ∈ B, ∑ a ∈ d.divisors, (a.totient : ℝ) * w n := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      rw [← Finset.sum_mul, hsum]
    _ = ∑ x ∈ P, (x.2.totient : ℝ) * w x.1 := by
      dsimp only [P]
      first | rw [Finset.sum_product] | rw [Finset.sum_product']
    _ = ∑ x ∈ P, w (f x) := Finset.sum_congr rfl hweight
    _ = ∑ n ∈ P.image f, w n := by
      rw [Finset.sum_image (fun x hx y hy he => hinj hx hy he)]
    _ ≤ ∑ n ∈ S, w n := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro n hn
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
        exact (hdata x hx).1
      · exact fun n _ _ => hw n
```

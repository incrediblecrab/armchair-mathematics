```lean
theorem quintic_fold_obstruction
    (n : ℕ) (hn : 14 ≤ n) (A : ℤ) (hlarge : 34 < A) (heven : 2 ∣ A)
    (a b : Fin n → ℤ) (c : Fin n → Fin n → ℤ)
    (hsum : ∑ i, a i = A)
    (hsym : ∀ i j, c i j = c j i)
    (hfold : ∀ i j, i ≠ j →
      A + c i j ≤ 34 ∧ A - 2 * a i - c i j ≤ 34)
    (hrow : ∀ i, ∑ j ∈ Finset.univ.erase i, c i j = 2 * b i)
    (hmod : ∀ i, 4 ∣ 2 * a i + b i)
    (htriple : 3 ∣ ∑ i, b i) : False := by
  classical
  have hsz (i : Fin n) : (Finset.univ.erase i).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp
  have hlow (i : Fin n) : A - 34 ≤ a i := by
    have hp : 0 < (Finset.univ.erase i).card := by rw [hsz]; omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hp
    obtain ⟨h₁, h₂⟩ := hfold i j (Finset.ne_of_mem_erase hj).symm
    omega
  have hmass : (n : ℤ) * (A - 34) ≤ A := calc
    _ = ∑ _i : Fin n, (A - 34) := by rw [Finset.sum_const]; simp [nsmul_eq_mul]
    _ ≤ ∑ i, a i := Finset.sum_le_sum fun i _ => hlow i
    _ = A := hsum
  have hn' : (14 : ℤ) ≤ n := by exact_mod_cast hn
  have h14 := mul_le_mul_of_nonneg_right hn' (show 0 ≤ A - 34 by omega)
  have hA : A = 36 := by omega
  rw [hA] at hsum hfold hlow hmass
  have hn18 : (n : ℤ) ≤ 18 := by linarith only [hmass]
  have low_exists : ∃ i, a i = 2 := by
    by_contra! h
    have h3 (i : Fin n) : 3 ≤ a i := by
      have := hlow i
      have := h i
      omega
    have hmass3 : (n : ℤ) * 3 ≤ 36 := by
      simpa [nsmul_eq_mul, hsum] using
        (Finset.sum_le_sum (s := Finset.univ) fun i _ => h3 i)
    omega
  have low_row (i : Fin n) (hi : a i = 2) : b i = 1 - (n : ℤ) := by
    have hr : 2 * b i = ((n : ℤ) - 1) * (-2) := calc
      _ = ∑ j ∈ Finset.univ.erase i, c i j := (hrow i).symm
      _ = ∑ _j ∈ Finset.univ.erase i, (-2 : ℤ) := by
        apply Finset.sum_congr rfl
        intro j hj
        obtain ⟨h₁, h₂⟩ := hfold i j (Finset.ne_of_mem_erase hj).symm
        omega
      _ = _ := by
        simp [nsmul_eq_mul, hsz, Nat.cast_sub (show 1 ≤ n by omega)]
    omega
  obtain ⟨i₀, hi₀⟩ := low_exists
  have hn17 : n = 17 := by
    have := low_row i₀ hi₀
    have := hmod i₀
    omega
  subst n
  have hb (i : Fin 17) : b i = -16 := by
    by_cases hi : a i = 2
    · simpa using low_row i hi
    have hup (j : Fin 17) (hj : j ∈ Finset.univ.erase i) : c i j ≤ -2 := by
      have := (hfold i j (Finset.ne_of_mem_erase hj).symm).1
      omega
    have hdn (j : Fin 17) (hj : j ∈ Finset.univ.erase i) : 2 - 2 * a j ≤ c i j := by
      rw [hsym i j]
      have := (hfold j i (Finset.ne_of_mem_erase hj)).2
      omega
    have hu := Finset.sum_le_sum hup
    have hl := Finset.sum_le_sum hdn
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hl
    rw [hrow] at hu hl
    norm_num [hsz, nsmul_eq_mul] at hu hl
    have ha := Finset.sum_erase_add Finset.univ a (Finset.mem_univ i)
    rw [hsum] at ha
    have := hlow i
    have := hmod i
    omega
  have hv : (∑ i, b i) = -272 := by norm_num [hb, nsmul_eq_mul]
  rw [hv] at htriple
  omega

theorem qf_inversion {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (x : Cube ι) :
    f x = ∑ s : Finset ι, fourierCoeff f s * character s x := by
  classical
  have hp : (Finset.univ : Finset ι).powerset = Finset.univ := by ext; simp
  have expand (y : Cube ι) :
      ∏ i, (sign (y i) * sign (x i) + 1) =
        ∑ s : Finset ι, character s y * character s x := by
    simp [Finset.prod_add, Finset.prod_mul_distrib, character, hp]
  have delta (y : Cube ι) :
      ∏ i, (sign (y i) * sign (x i) + 1) =
        if y = x then (Fintype.card (Cube ι) : ℝ) else 0 := by
    split_ifs with h
    · subst y
      have he (i : ι) : sign (x i) * sign (x i) + 1 = 2 := by
        cases hh : x i <;> norm_num [sign, hh]
      simp [he, Cube]
    · obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := Function.ne_iff.mp h
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      cases hy : y i <;> cases hx : x i <;> simp_all [sign]
  calc
    f x = average (fun y => f y * ∏ i, (sign (y i) * sign (x i) + 1)) := by
      simp [average, delta, Finset.mul_ite, mul_comm, Fintype.card_ne_zero]
    _ = _ := by
      simp only [expand, fourierCoeff, average, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
```

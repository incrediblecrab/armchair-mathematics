```lean
section
variable {X Y : Type*}

noncomputable def exchangeFlag (R : X → Y → Prop) (x : X) (y : Y) : ℝ := by
  classical
  exact if R x y then 1 else 0

theorem exchangeFlag_diag (R : X → Y → Prop) (x : X) (y : Y) :
    exchangeFlag R x y * exchangeFlag R x y = exchangeFlag R x y := by
  classical
  by_cases h : R x y <;> simp [exchangeFlag, h]

theorem exchange_column_moment (R : X → Y → Prop) (T : Finset X) (L : Finset Y)
    (hpair : ∀ x ∈ T, ∀ z ∈ T, z ≠ x →
      ∑ y ∈ L, exchangeFlag R x y * exchangeFlag R z y ≤ 1) :
    ∑ y ∈ L, (∑ x ∈ T, exchangeFlag R x y)^2 ≤
      (T.card : ℝ) * (T.card - 1 : ℝ) + ∑ y ∈ L, ∑ x ∈ T, exchangeFlag R x y := by
  classical
  calc
    _ = ∑ x ∈ T, ∑ z ∈ T, ∑ y ∈ L, exchangeFlag R x y * exchangeFlag R z y := by
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm (s := L) (t := T)]
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.sum_comm]
    _ ≤ ∑ x ∈ T, ((T.card - 1 : ℝ) + ∑ y ∈ L, exchangeFlag R x y) := by
      apply Finset.sum_le_sum
      intro x hx
      rw [← Finset.sum_erase_add T _ hx]
      simp only [exchangeFlag_diag]
      apply add_le_add_right
      calc
        _ ≤ ∑ _z ∈ T.erase x, (1 : ℝ) := Finset.sum_le_sum (fun z hz =>
          hpair x hx z (Finset.mem_erase.mp hz).2 (Finset.mem_erase.mp hz).1)
        _ = _ := by
          have ht : 1 ≤ T.card := Finset.card_pos.mpr ⟨x, hx⟩
          simp [Finset.card_erase_of_mem hx, Nat.cast_sub ht]
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_comm (s := T) (t := L)]
      simp [nsmul_eq_mul]

theorem exchange_small_set_expands (R : X → Y → Prop) (T : Finset X) (L : Finset Y)
    (d : ℝ) (hd : 1 ≤ d) (ht : T.Nonempty)
    (hdegree : ∀ x ∈ T, d ≤ ∑ y ∈ L, exchangeFlag R x y)
    (hpair : ∀ x ∈ T, ∀ z ∈ T, z ≠ x →
      ∑ y ∈ L, exchangeFlag R x y * exchangeFlag R z y ≤ 1)
    (hsmall : (T.card - 1 : ℝ) < d^2 - d) :
    T.card < L.card := by
  classical
  let c : Y → ℝ := fun y => ∑ x ∈ T, exchangeFlag R x y
  have hm : (T.card : ℝ) * d ≤ ∑ y ∈ L, c y := by
    calc
      _ = ∑ _x ∈ T, d := by simp [nsmul_eq_mul]
      _ ≤ ∑ x ∈ T, ∑ y ∈ L, exchangeFlag R x y := Finset.sum_le_sum hdegree
      _ = _ := Finset.sum_comm
  have hu : ∑ y ∈ L, (c y)^2 ≤
      (T.card : ℝ) * (T.card - 1 : ℝ) + ∑ y ∈ L, c y :=
    exchange_column_moment R T L hpair
  have hv : 0 ≤ ∑ y ∈ L, (c y - d)^2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have he : ∑ y ∈ L, (c y - d)^2 =
      (∑ y ∈ L, (c y)^2) - 2*d*(∑ y ∈ L, c y) + (L.card : ℝ)*d^2 := by
    simp only [← Finset.mul_sum, sub_sq]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  rw [he] at hv
  by_contra! hbad
  have hcard : (L.card : ℝ) ≤ T.card := by exact_mod_cast hbad
  have htpos : (0 : ℝ) < T.card := by exact_mod_cast Finset.card_pos.mpr ht
  have h₁ := mul_le_mul_of_nonneg_left hm (show 0 ≤ 2*d-1 by linarith)
  have h₂ := mul_le_mul_of_nonneg_right hcard (sq_nonneg d)
  have h₃ := mul_lt_mul_of_pos_left hsmall htpos
  nlinarith

end
```

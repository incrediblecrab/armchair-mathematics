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
      simp only [mul_comm]
    _ ≤ ∑ x ∈ T, ((T.card - 1 : ℝ) + ∑ y ∈ L, exchangeFlag R x y) := by
      apply Finset.sum_le_sum
      intro x hx
      rw [← Finset.sum_erase_add T _ hx]
      simp only [exchangeFlag_diag]
      apply add_le_add ?_ le_rfl
      calc
        _ ≤ ∑ _z ∈ T.erase x, (1 : ℝ) := Finset.sum_le_sum (fun z hz =>
          hpair x hx z (Finset.mem_erase.mp hz).2 (Finset.mem_erase.mp hz).1)
        _ = _ := by
          have ht : 1 ≤ T.card := Finset.card_pos.mpr ⟨x, hx⟩
          simp [Finset.card_erase_of_mem hx, Nat.cast_sub ht]
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_comm (s := T) (t := L)]
      simp [nsmul_eq_mul]; ring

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
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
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

theorem exchange_missed_columns (R : X → Y → Prop) (T : Finset X) (L Z : Finset Y)
    (b : ℝ) (ht : T.Nonempty) (hsize : (L.card : ℝ) = b^2)
    (hdegree : ∀ x ∈ T, ∑ y ∈ L, exchangeFlag R x y = b)
    (hpair : ∀ x ∈ T, ∀ z ∈ T, z ≠ x →
      ∑ y ∈ L, exchangeFlag R x y * exchangeFlag R z y ≤ 1)
    (hZ : Z ⊆ L) (hzero : ∀ y ∈ Z, ∑ x ∈ T, exchangeFlag R x y = 0) :
    (Z.card : ℝ) * T.card ≤ b^2*(b-1) := by
  classical
  let c : Y → ℝ := fun y => ∑ x ∈ T, exchangeFlag R x y
  let t : ℝ := T.card
  have htpos : 0 < t := by
    change 0 < (T.card : ℝ)
    exact_mod_cast Finset.card_pos.mpr ht
  have hm : ∑ y ∈ L, c y = t*b := by
    dsimp [c,t]
    rw [Finset.sum_comm, Finset.sum_congr rfl hdegree]
    simp [nsmul_eq_mul]
  have hu : ∑ y ∈ L, (c y)^2 ≤ t*(t-1)+t*b := by
    rw [← hm]
    exact exchange_column_moment R T L hpair
  have he : ∑ y ∈ L, (b*c y-t)^2 =
      b^2*(∑ y ∈ L, (c y)^2) - 2*b*t*(∑ y ∈ L, c y) + (L.card : ℝ)*t^2 := by
    simp only [sub_sq, mul_pow, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum, ← mul_assoc]
    ring
  have hlow : (Z.card : ℝ)*t^2 ≤ ∑ y ∈ L, (b*c y-t)^2 := by
    calc
      _ = ∑ _y ∈ Z, t^2 := by simp [nsmul_eq_mul]
      _ = ∑ y ∈ Z, (b*c y-t)^2 := by
        apply Finset.sum_congr rfl
        intro y hy
        change t^2 = (b*(∑ x ∈ T, exchangeFlag R x y)-t)^2
        rw [hzero y hy]
        ring
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hZ (fun _ _ _ => sq_nonneg _)
  rw [he, hm, hsize] at hlow
  change (Z.card : ℝ)*t ≤ b^2*(b-1)
  by_contra! hbad
  have h₁ := mul_lt_mul_of_pos_right hbad htpos
  have h₂ := mul_le_mul_of_nonneg_left hu (sq_nonneg b)
  nlinarith

theorem exchange_pure_phase_gap {b t z m a : ℝ} (hb : 0 < b) (hz : 0 ≤ z)
    (ht : 4*b ≤ t) (hmiss : z*t ≤ b^2*(b-1)) (hpoints : t ≤ a)
    (hgap : a + 4*b < m) (hm : b^2/2 ≤ m) : t + z < m := by
  by_cases h : t ≤ b^2/4
  · have hlt : z < b^2/4 := by
      by_contra! hbad
      have hh := mul_le_mul hbad ht (by linarith : 0 ≤ 4*b) hz
      nlinarith [sq_pos_of_pos hb]
    linarith
  · have hlt : z < 4*b := by
      by_contra! hbad
      have hh := mul_le_mul hbad (le_of_not_ge h) (by positivity : 0 ≤ b^2/4) hz
      nlinarith [sq_pos_of_pos hb]
    linarith

end
```

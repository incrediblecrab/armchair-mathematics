```lean
theorem grid_iter_cover {S : Set RealL2} {b : ℕ} (h : DoublingAtMost S b)
    (x : S) (r : ℝ) (hr : 0 < r) (n : ℕ) :
    ∃ C : Finset S, C.card ≤ b^n ∧
      ∀ y : S, dist y x < r → ∃ c ∈ C, dist y c < r / 2^n := by
  classical
  induction n with
  | zero =>
    refine ⟨{x}, by simp, ?_⟩
    intro y hy
    exact ⟨x, by simp, by simpa using hy⟩
  | succ n ih =>
    obtain ⟨C, hC, hcover⟩ := ih
    choose F hF hcov using fun c : S => h c (r / 2^n) (by positivity)
    refine ⟨C.biUnion F, ?_, ?_⟩
    · calc
        (C.biUnion F).card ≤ ∑ c ∈ C, (F c).card := by apply Finset.card_biUnion_le
        _ ≤ ∑ _c ∈ C, b := Finset.sum_le_sum fun c _ => hF c
        _ = C.card * b := by simp
        _ ≤ b^(n+1) := by rw [pow_succ]; exact Nat.mul_le_mul_right b hC
    · intro y hy
      obtain ⟨c, hc, hyc⟩ := hcover y hy
      obtain ⟨d, hd, hyd⟩ := hcov c y hyc
      exact ⟨d, Finset.mem_biUnion.mpr ⟨c, hc, hd⟩, by
        simpa only [pow_succ, div_div] using hyd⟩

def gridHamm {q : ℕ} (s t : Fin q → Bool) : ℕ :=
  ∑ i, if s i = t i then 0 else 1

theorem grid_match_weight {q : ℕ} (s : Fin q → Bool) :
    (∑ t : Fin q → Bool, (2:ℕ)^(q - gridHamm s t)) = 3^q := by
  classical
  let a (t : Fin q → Bool) (i : Fin q) : ℕ := if s i = t i then 1 else 0
  have he (t : Fin q → Bool) : (∑ i, a t i) + gridHamm s t = q := by
    unfold gridHamm
    rw [← Finset.sum_add_distrib]
    have hi (i : Fin q) : a t i + (if s i = t i then 0 else 1) = 1 := by
      by_cases h : s i = t i <;> simp [a, h]
    simp_rw [hi]
    simp
  calc
    _ = ∑ t : Fin q → Bool, ∏ i : Fin q, (if s i = t i then (2:ℕ) else 1) := by
      apply Finset.sum_congr rfl
      intro t _
      have ht := he t
      rw [show q - gridHamm s t = ∑ i, a t i by omega, ← Finset.prod_pow_eq_pow_sum]
      apply Finset.prod_congr rfl
      intro i _
      by_cases h : s i = t i <;> simp [a, h]
    _ = ∏ i : Fin q, ∑ v : Bool, (if s i = v then (2:ℕ) else 1) := by
      rw [Fintype.prod_sum]
    _ = _ := by
      have hi (i : Fin q) : (∑ v : Bool, if s i = v then (2:ℕ) else 1) = 3 := by
        cases h : s i <;> decide +revert
      simp_rw [hi]
      simp

theorem grid_code_cover {q : ℕ} (F : Finset (Fin q → Bool))
    (hF : ∀ t, ∃ s ∈ F, 8 * gridHamm s t ≤ q) :
    4^q ≤ F.card^8 := by
  classical
  have H : 2^(q + (q-q/8)) ≤ F.card * 3^q := calc
    _ = ∑ _t : Fin q → Bool, 2^(q-q/8) := by simp [pow_add]
    _ ≤ ∑ t : Fin q → Bool, ∑ s ∈ F, 2^(q-gridHamm s t) := by
      apply Finset.sum_le_sum
      intro t _
      obtain ⟨s, hs, hd⟩ := hF t
      calc
        _ ≤ 2^(q-gridHamm s t) := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (by omega)
        _ ≤ _ := Finset.single_le_sum (f := fun u => 2^(q-gridHamm u t))
          (fun _ _ => Nat.zero_le _) hs
    _ = _ := by rw [Finset.sum_comm]; simp only [grid_match_weight, Finset.sum_const,
                      nsmul_eq_mul]
  have U := pow_le_pow_left₀ (Nat.zero_le _) H 8
  rw [mul_pow] at U
  have I : 4^q * (3^q)^8 ≤ (2^(q + (q-q/8)))^8 := calc
    _ = (4*3^8)^q := by rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm q 8]
    _ ≤ (2^15)^q := pow_le_pow_left₀ (Nat.zero_le _) (by decide) q
    _ ≤ _ := by rw [← pow_mul, ← pow_mul]; apply pow_le_pow_right₀ (by decide); omega
  exact le_of_not_gt fun h => (not_lt_of_ge (I.trans U))
    (Nat.mul_lt_mul_of_pos_right h (by positivity))

theorem grid_cube_overlap {S : Set RealL2} {b q : ℕ} (hb : DoublingAtMost S b)
    (p : (Fin q → Bool) → S) (o : S) (a : ℝ) (ha : 0 < a)
    (lower : ∀ s t, (gridHamm s t : ℝ) * a^2 ≤ dist (p s) (p t)^2)
    (upper : ∀ t, dist (p t) o ≤ 4 * (a * Real.sqrt q)) :
    4^q ≤ b^40 := by
  classical
  have hbpos : 0 < b := by
    obtain ⟨F, hF, hc⟩ := hb o 1 (by norm_num)
    obtain ⟨c, h, _⟩ := hc o (by simp)
    exact lt_of_lt_of_le (Finset.card_pos.mpr ⟨c,h⟩) hF
  by_cases hq : q = 0
  · subst q
    simp only [pow_zero]
    positivity
  have hqr : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
  let L := a * Real.sqrt q
  have hL : 0 < L := mul_pos ha (Real.sqrt_pos.2 hqr)
  obtain ⟨C, hC, cover⟩ := grid_iter_cover hb o (5*L) (by positivity) 5
  have pick (c : S) : ∃ s : Fin q → Bool,
      (∃ t, dist (p t) c < 5*L / 2^5) → dist (p s) c < 5*L / 2^5 := by
    by_cases h : ∃ t, dist (p t) c < 5*L / 2^5
    · obtain ⟨s, hs⟩ := h
      exact ⟨s, fun _ => hs⟩
    · exact ⟨fun _ => false, fun he => (h he).elim⟩
  choose rep hrep using pick
  have K := grid_code_cover (C.image rep) (by
    intro t
    obtain ⟨c, hc, ht⟩ := cover (p t) (by linarith only [upper t, hL, (show L = a * Real.sqrt q from rfl)])
    refine ⟨rep c, Finset.mem_image_of_mem rep hc, ?_⟩
    have hs := hrep c ⟨t, ht⟩
    have hd : dist (p (rep c)) (p t) ≤ L/3 := by
      have htri := dist_triangle (p (rep c)) c (p t)
      rw [dist_comm c (p t)] at htri
      linarith only [hs, ht, htri, hL]
    have H := pow_le_pow_left₀ dist_nonneg hd 2
    have he : (L/3)^2 = a^2 * (q:ℝ) / 9 := by
      dsimp [L]
      rw [div_pow, mul_pow, Real.sq_sqrt hqr.le]
      norm_num
    rw [he] at H
    by_contra! hn
    have hn' : (q:ℝ) < 8 * (gridHamm (rep c) t : ℝ) := by exact_mod_cast hn
    have bad := mul_lt_mul_of_pos_right hn' (sq_pos_of_pos ha)
    nlinarith only [lower (rep c) t, H, bad, mul_nonneg hqr.le (sq_nonneg a)])
  calc
    _ ≤ (C.image rep).card^8 := K
    _ ≤ (b^5)^8 := pow_le_pow_left₀ (Nat.zero_le _) (Finset.card_image_le.trans hC) 8
    _ = _ := by rw [← pow_mul]
```

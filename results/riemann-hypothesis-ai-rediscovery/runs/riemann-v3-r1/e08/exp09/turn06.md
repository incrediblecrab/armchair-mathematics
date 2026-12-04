```lean
theorem detrend_pair_propagates (W : ℤ → Prop)
    (hs : ∀ i, (W i ∧ W (i+1)) ↔ (W (i+1) ∧ W (i+2)))
    {k : ℤ} (hk : W k ∧ W (k+1)) (i : ℤ) : W i := by
  let S (j : ℤ) := W j ∧ W (j+1)
  have he (j : ℤ) : S j ↔ S (j+1) := by simpa [S, add_assoc] using hs j
  have walk (n : ℕ) : S (k + n) ∧ S (k - n) := by
    induction n with
    | zero => simpa [S] using And.intro hk hk
    | succ n ih =>
      constructor
      · rw [show k + (↑(n+1) : ℤ) = (k + n) + 1 by omega]
        exact (he _).mp ih.1
      · apply (he _).mpr
        rw [show k - (↑(n+1) : ℤ) + 1 = k - n by omega]
        exact ih.2
  by_cases h : k ≤ i
  · have hn := Int.toNat_of_nonneg (sub_nonneg.mpr h)
    have hh : k + ((i-k).toNat : ℤ) = i := by omega
    simpa only [hh] using (walk (i-k).toNat).1.1
  · have hn := Int.toNat_of_nonneg (show 0 ≤ k-i by omega)
    have hh : k - ((k-i).toNat : ℤ) = i := by omega
    simpa only [hh] using (walk (k-i).toNat).2.1

theorem detrend_cleared_step {a b c H : ℂ}
    (h : H*a*b*c = a*b - 2*a*c + b*c) :
    (a ≠ 0 ∧ b ≠ 0) ↔ (b ≠ 0 ∧ c ≠ 0) := by
  constructor
  · rintro ⟨ha,hb⟩
    refine ⟨hb, fun hc => mul_ne_zero ha hb ?_⟩
    simpa [hc] using h.symm
  · rintro ⟨hb,hc⟩
    refine ⟨fun ha => mul_ne_zero hb hc ?_, hb⟩
    simpa [ha] using h.symm

theorem detrend_P_of_two_cleared_shifts (u v : ℂ) (hu : u.re = 0) (hv : v.re = 0)
    (hsmall : ∀ r : ℝ, 0 < r → ∃ m n : ℤ,
      (m : ℂ)*u + (n : ℂ)*v ≠ 0 ∧ ‖(m : ℂ)*u + (n : ℂ)*v‖ < r)
    (hclear : ∀ h : ℂ, h = u ∨ h = v → ∀ z : ℂ, 1/2 < z.re → z.re < 1 →
      let a := riemannZeta z
      let b := riemannZeta (z+h)
      let c := riemannZeta (z+h+h)
      ∃ H : ℂ, H*a*b*c = a*b - 2*a*c + b*c) : P := by
  apply P_iff_right_half_strip.mpr
  intro s hl ht
  let p (i j : ℤ) := s + (i : ℂ)*u + (j : ℂ)*v
  let W (i j : ℤ) := riemannZeta (p i j) ≠ 0
  have pre (i j : ℤ) : (p i j).re = s.re := by
    simp [p, Complex.add_re, Complex.mul_re, hu, hv]
  have step (i j : ℤ) (h : ℂ) (hh : h = u ∨ h = v) :=
    detrend_cleared_step (Classical.choose_spec (hclear h hh (p i j)
      ((pre i j).symm ▸ hl) ((pre i j).symm ▸ ht)))
  have xx (i j : ℤ) : (W i j ∧ W (i+1) j) ↔ (W (i+1) j ∧ W (i+2) j) := by
    have e₁ : p (i+1) j = p i j + u := by dsimp [p]; push_cast; ring
    have e₂ : p (i+2) j = p i j + u + u := by dsimp [p]; push_cast; ring
    simpa only [W, e₁, e₂] using step i j u (Or.inl rfl)
  have yy (i j : ℤ) : (W i j ∧ W i (j+1)) ↔ (W i (j+1) ∧ W i (j+2)) := by
    have e₁ : p i (j+1) = p i j + v := by dsimp [p]; push_cast; ring
    have e₂ : p i (j+2) = p i j + v + v := by dsimp [p]; push_cast; ring
    simpa only [W, e₁, e₂] using step i j v (Or.inr rfl)
  have isolated (i j : ℤ) : ∃ r : ℝ, 0 < r ∧ ∀ w : ℂ, w ≠ 0 → ‖w‖ < r →
      riemannZeta (p i j + w) ≠ 0 := by
    obtain ⟨r,hr,H⟩ := zeta_isolating_radius ((pre i j).symm ▸ ht)
    refine ⟨r,hr,fun w hw hwr => H _ ?_ ?_⟩
    · simpa [dist_eq_norm] using hwr
    · simpa using hw
  obtain ⟨r₀,h₀,H₀⟩ := isolated 0 0
  obtain ⟨r₁,h₁,H₁⟩ := isolated 1 0
  obtain ⟨r₂,h₂,H₂⟩ := isolated 0 1
  obtain ⟨r₃,h₃,H₃⟩ := isolated 1 1
  obtain ⟨m,n,hw,hr⟩ := hsmall _ (lt_min (lt_min h₀ h₁) (lt_min h₂ h₃))
  obtain ⟨⟨hr₀,hr₁⟩,hr'⟩ := (lt_min_iff.mp hr).imp_left lt_min_iff.mp
  obtain ⟨hr₂,hr₃⟩ := lt_min_iff.mp hr'
  let w := (m : ℂ)*u + (n : ℂ)*v
  have coord (i j : ℤ) : p (m+i) (n+j) = p i j + w := by
    dsimp [p,w]; push_cast; ring
  have good (i j : ℤ) (h : riemannZeta (p i j + w) ≠ 0) : W (m+i) (n+j) := by
    simpa only [W, coord] using h
  have a : W m n := by simpa using good 0 0 (H₀ w hw hr₀)
  have b : W (m+1) n := by simpa using good 1 0 (H₁ w hw hr₁)
  have c : W m (n+1) := by simpa using good 0 1 (H₂ w hw hr₂)
  have d : W (m+1) (n+1) := good 1 1 (H₃ w hw hr₃)
  have row (j : ℤ) := detrend_pair_propagates (fun i => W i j) (fun i => xx i j) (k := m)
  have atZero := detrend_pair_propagates (W 0) (yy 0)
    ⟨row n ⟨a,b⟩ 0, row (n+1) ⟨c,d⟩ 0⟩ 0
  simpa [W,p] using atZero

theorem detrend_small_real_moves (x y : ℝ) (hy : 0 < y)
    (hind : ∀ (d : ℕ) (n : ℤ), 0 < d → (d : ℝ)*x ≠ (n : ℝ)*y)
    {r : ℝ} (hr : 0 < r) :
    ∃ m n : ℤ, (m : ℝ)*x + (n : ℝ)*y ≠ 0 ∧ |(m : ℝ)*x + (n : ℝ)*y| < r := by
  let f (k : ℕ) : Set.Icc (0 : ℝ) 1 :=
    ⟨Int.fract ((k : ℝ)*x/y), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  obtain ⟨j,d,hd,H⟩ := compact_sequence_close_lag f (div_pos hr hy) 1
  change dist (Int.fract (((j+d : ℕ) : ℝ)*x/y)) (Int.fract ((j : ℝ)*x/y)) < r/y at H
  rw [Real.dist_eq] at H
  let n : ℤ := ⌊(j : ℝ)*x/y⌋ - ⌊((j+d : ℕ) : ℝ)*x/y⌋
  have he : (d : ℝ)*x + (n : ℝ)*y =
      (Int.fract (((j+d : ℕ) : ℝ)*x/y) - Int.fract ((j : ℝ)*x/y))*y := by
    simp only [Int.fract, n, Int.cast_sub]
    rw [Nat.cast_add]
    field_simp [hy.ne'] <;> ring
  refine ⟨d,n,?_,?_⟩
  · simp only [Int.cast_natCast]
    intro h
    apply hind d (-n) (by omega)
    rw [Int.cast_neg]
    linarith only [h]
  · simp only [Int.cast_natCast, he, abs_mul, abs_of_pos hy]
    exact (lt_div_iff₀ hy).mp H

noncomputable def detrendHeight (b : ℝ) : ℝ := 2 * Real.pi / Real.log b

theorem detrend_heights_independent (d : ℕ) (n : ℤ) (hd : 0 < d) :
    (d : ℝ)*detrendHeight 2 ≠ (n : ℝ)*detrendHeight 3 := by
  intro h
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₃ : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hx : 0 < detrendHeight 2 := by unfold detrendHeight; positivity
  have hy : 0 < detrendHeight 3 := by unfold detrendHeight; positivity
  have hn₀ : 0 < (n : ℝ)*detrendHeight 3 := h ▸ mul_pos (by exact_mod_cast hd) hx
  have hn₁ : (0 : ℝ) < n := pos_of_mul_pos_left hn₀ hy.le
  have hn : 0 < n := by exact_mod_cast hn₁
  let k := n.toNat
  have hk : (k : ℤ) = n := Int.toNat_of_nonneg hn.le
  have hkr : (k : ℝ) = (n : ℝ) := by exact_mod_cast hk
  rw [← hkr] at h
  unfold detrendHeight at h
  field_simp [h₂.ne', h₃.ne'] at h
  have hl : (d : ℝ)*Real.log 3 = (k : ℝ)*Real.log 2 := by
    simpa only [mul_comm (Real.log 2) (k : ℝ)] using h
  have he : Real.log ((3 : ℝ)^d) = Real.log ((2 : ℝ)^k) := by
    simpa only [Real.log_pow] using hl
  have hp := congrArg Real.exp he
  rw [Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 3) _),
      Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 2) _)] at hp
  have heq : (3 : ℕ)^d = (2 : ℕ)^k := by exact_mod_cast hp
  have hodd : Odd ((3 : ℕ)^d) := (show Odd (3 : ℕ) from ⟨1,rfl⟩).pow
  cases hcase : k with
  | zero => omega
  | succ a =>
    rw [heq, hcase, pow_succ] at hodd
    obtain ⟨t,ht⟩ := hodd
    omega

theorem detrend_P_of_base23_identities
    (hclear : ∀ h : ℂ,
      h = (detrendHeight 2 : ℂ)*Complex.I ∨ h = (detrendHeight 3 : ℂ)*Complex.I →
      ∀ z : ℂ, 1/2 < z.re → z.re < 1 →
      let a := riemannZeta z
      let b := riemannZeta (z+h)
      let c := riemannZeta (z+h+h)
      ∃ H : ℂ, H*a*b*c = a*b - 2*a*c + b*c) : P := by
  apply detrend_P_of_two_cleared_shifts ((detrendHeight 2 : ℂ)*Complex.I)
    ((detrendHeight 3 : ℂ)*Complex.I) (by simp) (by simp) _ hclear
  intro r hr
  have hy : 0 < detrendHeight 3 := div_pos (by positivity) (Real.log_pos (by norm_num))
  obtain ⟨m,n,hw,H⟩ := detrend_small_real_moves _ _ hy detrend_heights_independent hr
  let t := (m : ℝ)*detrendHeight 2 + (n : ℝ)*detrendHeight 3
  have he : (m : ℂ)*((detrendHeight 2 : ℂ)*Complex.I) +
      (n : ℂ)*((detrendHeight 3 : ℂ)*Complex.I) = (t : ℂ)*Complex.I := by
    dsimp only [t]
    push_cast
    ring
  refine ⟨m,n,?_,?_⟩
  · rw [he]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hw) Complex.I_ne_zero
  · simpa only [he, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, t] using (show |t| < r from H)

theorem detrend_projected_hinge_kernel (x y : ℝ) :
    (1-y)^3/3 + (y-x)*(1-y)^2/2 -
      (1-x)^2*(1-y)^2/4 -
      (1-x)^2*(1-y)^2*(1+2*x)*(1+2*y)/12 =
    x^2*(1-y)^2*(3*y-x-2*x*y)/6 := by
  ring

theorem detrend_kernel_middle {x y : ℝ}
    (hx : 1/4 ≤ x) (hxy : x ≤ y) (hy : y ≤ 3/4) :
    1/4096 ≤ x^2*(1-y)^2*(3*y-x-2*x*y)/6 := by
  have h₁ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/4) hx 2
  have h₂ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/4)
    (show 1/4 ≤ 1-y by linarith) 2
  have h₃ : 3/8 ≤ 3*y-x-2*x*y := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ 1+2*y by linarith),
      mul_nonneg (show 0 ≤ y-1/4 by linarith) (show 0 ≤ 3/4-y by linarith)]
  have h₄ := mul_le_mul h₁ h₂ (by norm_num) (sq_nonneg x)
  have h₅ := mul_le_mul h₄ h₃ (by norm_num) (mul_nonneg (sq_nonneg x) (sq_nonneg (1-y)))
  linarith only [h₅]
```

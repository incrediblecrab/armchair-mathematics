```lean
namespace FixedFourMasks

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def hit (s : Finset ι) (i : ι) : ℕ := if i ∈ s then 1 else 0

theorem sum_hit (s : Finset ι) : ∑ i, hit s i = s.card := by
  classical
  simp [hit]

theorem hit_le_one (s : Finset ι) (i : ι) : hit s i ≤ 1 := by
  unfold hit
  split <;> decide

theorem missing_saves_two (A B C D : Finset ι)
    (par : ∀ i, hit D i = (hit A i + hit B i + hit C i) % 2)
    (i : ι) (hd : hit D i = 0) (hr : 0 < hit A i + hit B i + hit C i) :
    D.card + 2 ≤ A.card + B.card + C.card := by
  classical
  have point (j : ι) : hit D j + (if j = i then 2 else 0) ≤
      hit A j + hit B j + hit C j := by
    by_cases h : j = i
    · subst j
      have hpar := par i
      rw [hd] at hpar
      simp [hd]
      omega
    · simp only [if_neg h, add_zero, par j]
      exact Nat.mod_le _ _
  have total := Finset.sum_le_sum (s := Finset.univ) (fun j _ => point j)
  simpa [Finset.sum_add_distrib, sum_hit] using total

end

theorem exponent_rigidity (a b c d : ℕ) (m : ℝ) (hm : 0 < m) (hm1 : m < 1)
    (hd : d ≤ a+b+c)
    (hfix : 2*m = m^(a+1) + m^(b+1) + m^(c+1) - m^(d+1)) :
    (a = 0 ∧ b = 0) ∨ (b = 0 ∧ c = 0) ∨ (a = 0 ∧ c = 0) := by
  have hnorm : 2 = m^a + m^b + m^c - m^d := by
    simp only [pow_succ m] at hfix
    apply mul_right_cancel₀ hm.ne'
    calc
      2*m = _ := hfix
      _ = (m^a + m^b + m^c - m^d)*m := by ring
  have hprod := pow_le_pow_of_le_one hm.le hm1.le hd
  rw [pow_add, pow_add] at hprod
  have cap (n : ℕ) : m^n ≤ 1 := pow_le_one₀ hm.le hm1.le
  have strict (n : ℕ) (hn : n ≠ 0) : m^n < 1 := by
    cases n with
    | zero => contradiction
    | succ k =>
      rw [pow_succ]
      exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_right (cap k) hm.le) hm1
  have pair (x y z : ℝ) (hx : x < 1) (hy : y < 1) (hz : z ≤ 1)
      (hxy : x*y ≤ 1) : x+y+z-2 < x*y*z := by
    nlinarith only [mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy),
      mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hz)]
  have joint (i j : ℕ) : m^i*m^j ≤ 1 := by rw [← pow_add]; exact cap _
  have ab : a = 0 ∨ b = 0 := by
    by_contra! h
    linarith only [hnorm,hprod,pair _ _ _ (strict a h.1) (strict b h.2) (cap c) (joint a b)]
  have bc : b = 0 ∨ c = 0 := by
    by_contra! h
    nlinarith only [hnorm,hprod,pair _ _ _ (strict b h.1) (strict c h.2) (cap a) (joint b c)]
  have ac : a = 0 ∨ c = 0 := by
    by_contra! h
    nlinarith only [hnorm,hprod,pair _ _ _ (strict a h.1) (strict c h.2) (cap b) (joint a c)]
  tauto

theorem two_singletons {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B C D : Finset ι) (a b c d : ℕ)
    (hA : A.card = a+1) (hB : B.card = b+1) (hC : C.card = c+1) (hD : D.card = d+1)
    (par : ∀ i, hit D i = (hit A i + hit B i + hit C i) % 2)
    (i : ι) (hd : hit D i = 0) (hr : 0 < hit A i + hit B i + hit C i)
    (m : ℝ) (hm : 0 < m) (hm1 : m < 1)
    (hfix : 2*m = m^A.card + m^B.card + m^C.card - m^D.card) :
    (A.card = 1 ∧ B.card = 1) ∨ (B.card = 1 ∧ C.card = 1) ∨
      (A.card = 1 ∧ C.card = 1) := by
  have save := missing_saves_two A B C D par i hd hr
  rw [hA,hB,hC,hD] at hfix
  have h := exponent_rigidity a b c d m hm hm1 (by omega) hfix
  omega

theorem singleton_charge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B C D : Finset ι) (hA : A.card = 1) (hB : B.card = 1)
    (par : ∀ i, hit D i = (hit A i + hit B i + hit C i) % 2)
    (m : ℝ) (hm : 0 < m) (hm1 : m < 1)
    (hfix : 2*m = m^A.card + m^B.card + m^C.card - m^D.card)
    (r : ι → ℝ) (R : ℝ) (hr : ∀ i, i ∈ A ∨ i ∈ B → r i ≤ R) :
    (∑ i, |((hit A i : ℝ) + hit B i +
      (hit C i : ℝ) * m^(C.card-1) - (hit D i : ℝ) * m^(D.card-1))/2| * r i) ≤ R := by
  classical
  rw [hA,hB,pow_one] at hfix
  have he : m^C.card = m^D.card := by linarith only [hfix]
  have hl := congrArg Real.log he
  rw [Real.log_pow, Real.log_pow] at hl
  have hcd : C.card = D.card := by
    exact_mod_cast (mul_right_cancel₀ (Real.log_neg hm hm1).ne hl)
  let t := m^(D.card-1)
  have ht : 0 ≤ t := pow_nonneg hm.le _
  have ht1 : t ≤ 1 := pow_le_one₀ hm.le hm1.le
  let g (i : ι) := ((hit A i : ℝ) + hit B i + (hit C i : ℝ)*t - (hit D i : ℝ)*t)/2
  have off (i : ι) (ha : i ∉ A) (hb : i ∉ B) : g i = 0 := by
    have za : hit A i = 0 := by simp [hit, ha]
    have zb : hit B i = 0 := by simp [hit, hb]
    have hc : hit C i < 2 := Nat.lt_succ_of_le (hit_le_one C i)
    have hh := par i
    simp only [za, zb, zero_add, Nat.mod_eq_of_lt hc] at hh
    simp [g, za, zb, hh]
  have pos (i : ι) : 0 ≤ g i := by
    by_cases h : i ∈ A ∨ i ∈ B
    · have hsum : 1 ≤ hit A i + hit B i := by
        rcases h with ha | hb
        · have e : hit A i = 1 := by simp [hit, ha]
          omega
        · have e : hit B i = 1 := by simp [hit, hb]
          omega
      have low : (1:ℝ) ≤ (hit A i : ℝ) + hit B i := by exact_mod_cast hsum
      have d1 : (hit D i : ℝ) ≤ 1 := by exact_mod_cast hit_le_one D i
      have up : (hit D i : ℝ)*t ≤ 1 := calc
        _ ≤ 1*t := mul_le_mul_of_nonneg_right d1 ht
        _ ≤ 1 := by simpa using ht1
      dsimp only [g]
      linarith only [low, up, mul_nonneg (Nat.cast_nonneg (hit C i) : (0:ℝ) ≤ _) ht]
    · rw [off i (fun ha => h (Or.inl ha)) (fun hb => h (Or.inr hb))]
  have mass (s : Finset ι) : (∑ i, (hit s i : ℝ)) = s.card := by
    exact_mod_cast sum_hit s
  have unit : ∑ i, g i = 1 := by
    simp only [g, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, mass, hA, hB, hcd]
    ring_nf
  rw [hcd]
  change ∑ i, |g i| * r i ≤ R
  calc
    _ ≤ ∑ i, g i * R := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_of_nonneg (pos i)]
      by_cases hh : i ∈ A ∨ i ∈ B
      · exact mul_le_mul_of_nonneg_left (hr i hh) (pos i)
      · simp [off i (fun ha => hh (Or.inl ha)) (fun hb => hh (Or.inr hb))]
    _ = R := by rw [← Finset.sum_mul, unit, one_mul]

end FixedFourMasks
```

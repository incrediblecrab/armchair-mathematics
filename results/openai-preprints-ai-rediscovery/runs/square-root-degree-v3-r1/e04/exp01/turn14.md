```lean
namespace FixedFourMasks

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def hit (s : Finset ι) (i : ι) : ℕ := if i ∈ s then 1 else 0

theorem sum_hit (s : Finset ι) : ∑ i, hit s i = s.card := by
  classical
  simp [hit]

-- For four affinely dependent Walsh masks, D is the odd-incidence mask
-- of A,B,C. If D misses even one relevant variable it saves two incidences.
theorem missing_saves_two (A B C D : Finset ι)
    (par : ∀ i, hit D i = (hit A i + hit B i + hit C i) % 2)
    (i : ι) (hd : hit D i = 0) (hr : 0 < hit A i + hit B i + hit C i) :
    D.card + 2 ≤ A.card + B.card + C.card := by
  classical
  have point (j : ι) : hit D j + (if j = i then 2 else 0) ≤
      hit A j + hit B j + hit C j := by
    by_cases h : j = i
    · subst j
      simp only [if_pos rfl, hd, zero_add]
      have hpar := par i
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

end FixedFourMasks
```

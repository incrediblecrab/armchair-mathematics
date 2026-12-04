```lean
theorem nmShell_ratio_bound {N t n : ℕ} (hN : 1 ≤ N)
    (ht : t ∈ Finset.Ico N (2*N)) (hn : n ∈ Finset.Ico N (2*N)) :
    |((n : ℝ)^2 - (t : ℝ)^2) / ((t : ℝ)^2 + (n : ℝ)^2 - 1)| ≤ 3/5 := by
  obtain ⟨htl, htu⟩ := Finset.mem_Ico.mp ht
  obtain ⟨hnl, hnu⟩ := Finset.mem_Ico.mp hn
  have side (a b : ℕ) (hb : 1 ≤ b) (hab : a < 2*b) :
      2*(a : ℝ)^2 + 3 ≤ 8*(b : ℝ)^2 := by
    have h : (a : ℝ) + 1 ≤ 2*(b : ℝ) := by
      exact_mod_cast (show a + 1 ≤ 2*b by omega)
    have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have hs := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) a)
      (show (a : ℝ) ≤ 2*(b : ℝ)-1 by linarith) 2
    nlinarith only [hs, hb']
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast hN.trans htl
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hN.trans hnl
  have hd : 0 < (t : ℝ)^2 + (n : ℝ)^2 - 1 := by
    linarith only [show (1 : ℝ) ≤ (t : ℝ)^2 from one_le_pow₀ ht',
      show (1 : ℝ) ≤ (n : ℝ)^2 from one_le_pow₀ hn']
  rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, abs_le]
  constructor <;> linarith only [side n t (hN.trans htl) (by omega),
    side t n (hN.trans hnl) (by omega)]

noncomputable def nmShellTaper (N j n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range j,
    ((n : ℝ)^2 - ((N+k : ℕ) : ℝ)^2) / (((N+k : ℕ) : ℝ)^2 + (n : ℝ)^2 - 1)

theorem nmShellTaper_bound {N n : ℕ} (hN : 1 ≤ N)
    (hn : n ∈ Finset.Ico N (2*N)) (j : ℕ) (hj : j ≤ N) :
    |nmShellTaper N j n| ≤ (3/5 : ℝ)^j := by
  induction j with
  | zero => simp [nmShellTaper]
  | succ j ih =>
    have ht : N+j ∈ Finset.Ico N (2*N) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    rw [nmShellTaper, Finset.prod_range_succ, abs_mul, pow_succ]
    exact mul_le_mul (ih (by omega)) (nmShell_ratio_bound hN ht hn)
      (abs_nonneg _) (by positivity)

theorem nmShell_energy_cap {N : ℕ} (hN : 1 ≤ N) (u : ℕ → ℝ)
    {a : ℝ} (ha : 0 ≤ a) (hu : ∀ n ∈ Finset.Ico N (2*N), |u n| ≤ a) :
    (∑ m ∈ Finset.Ico N (2*N), ∑ n ∈ Finset.Ico N (2*N),
      u m * u n / ((m : ℝ)^2 + (n : ℝ)^2 - 1)) ≤ a^2 := by
  let I := Finset.Ico N (2*N)
  have hc : I.card = N := by dsimp [I]; rw [Nat.card_Ico]; omega
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : 0 < (N : ℝ) := by linarith
  have lower (n : ℕ) (hn : n ∈ I) : (N : ℝ) ≤ n := by
    exact_mod_cast (Finset.mem_Ico.mp hn).1
  have term (m : ℕ) (hm : m ∈ I) (n : ℕ) (hn : n ∈ I) :
      u m * u n / ((m : ℝ)^2 + (n : ℝ)^2 - 1) ≤ a^2 / (N : ℝ)^2 := by
    have hd : (N : ℝ)^2 ≤ (m : ℝ)^2 + (n : ℝ)^2 - 1 := by
      linarith only [pow_le_pow_left₀ hpos.le (lower m hm) 2,
        show (1 : ℝ) ≤ (n : ℝ)^2 from one_le_pow₀ (hN'.trans (lower n hn))]
    have hp : u m * u n ≤ a^2 := calc
      _ ≤ |u m * u n| := le_abs_self _
      _ = |u m| * |u n| := abs_mul _ _
      _ ≤ a*a := mul_le_mul (hu m hm) (hu n hn) (abs_nonneg _) ha
      _ = _ := (pow_two _).symm
    exact (div_le_div_of_nonneg_right hp ((sq_nonneg _).trans hd)).trans
      (div_le_div_of_nonneg_left (sq_nonneg a) (pow_pos hpos 2) hd)
  change (∑ m ∈ I, ∑ n ∈ I, _) ≤ a^2
  calc
    _ ≤ ∑ m ∈ I, ∑ n ∈ I, a^2 / (N : ℝ)^2 :=
      Finset.sum_le_sum (fun m hm => Finset.sum_le_sum (fun n hn => term m hm n hn))
    _ = _ := by
      simp only [Finset.sum_const, hc, nsmul_eq_mul]
      field_simp [hpos.ne'] <;> ring

theorem nmShell_tapered_energy_upper {N h : ℕ} (hN : 1 ≤ N) (hh : h ≤ N)
    (v : ℕ → ℝ) (hv : ∀ n ∈ Finset.Ico N (2*N), |v n| ≤ 1) :
    (∑ m ∈ Finset.Ico N (2*N), ∑ n ∈ Finset.Ico N (2*N),
      (v m * nmShellTaper N h m) * (v n * nmShellTaper N h n) /
        ((m : ℝ)^2 + (n : ℝ)^2 - 1)) ≤ (3/5 : ℝ)^(2*h) := by
  calc
    _ ≤ ((3/5 : ℝ)^h)^2 := by
      apply nmShell_energy_cap hN _ (by positivity)
      intro n hn
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul (hv n hn) (nmShellTaper_bound hN hn h hh)
        (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    _ = _ := by rw [← pow_mul, Nat.mul_comm h 2]

theorem nmShell_dyadic_decay (h : ℕ) : (3/5 : ℝ)^(2*h) ≤ 1 / ((2^h : ℕ) : ℝ) := by
  simpa only [pow_mul, div_pow, one_pow, Nat.cast_pow, Nat.cast_ofNat] using
    pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ (3/5)^2)
      (by norm_num : (3/5 : ℝ)^2 ≤ 1/2) h
```

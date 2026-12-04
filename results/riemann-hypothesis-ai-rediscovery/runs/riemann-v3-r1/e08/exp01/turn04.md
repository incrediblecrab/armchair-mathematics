```lean
noncomputable def nmShellKernel (m n : ℕ) : ℝ :=
  ((m : ℝ)^2 + (n : ℝ)^2 - 1)⁻¹

noncomputable def nmShellRatio (t n : ℕ) : ℝ :=
  ((n : ℝ)^2 - (t : ℝ)^2) * nmShellKernel t n

noncomputable def nmShellEnergy (I : Finset ℕ) (v : ℕ → ℝ) : ℝ :=
  ∑ m ∈ I, ∑ n ∈ I, v m * v n * nmShellKernel m n

noncomputable def nmShellRow (I : Finset ℕ) (t : ℕ) (v : ℕ → ℝ) : ℝ :=
  ∑ n ∈ I, v n * nmShellKernel t n

noncomputable def nmShellTaper (N j n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range j, nmShellRatio (N+k) n

noncomputable def nmShellCompressed (I : Finset ℕ) (N h : ℕ) (v : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range h, (2*((N+j : ℕ) : ℝ)^2 - 1) *
    (nmShellRow I (N+j) (fun n => v n * nmShellTaper N j n))^2

theorem nmShellDen_pos {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    0 < (m : ℝ)^2 + (n : ℝ)^2 - 1 := by
  have a : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have b : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith only [show (1 : ℝ) ≤ (m : ℝ)^2 from one_le_pow₀ a,
    show (1 : ℝ) ≤ (n : ℝ)^2 from one_le_pow₀ b]

theorem nmShellKernel_pivot {t m n : ℕ} (ht : 1 ≤ t) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    nmShellKernel m n =
      (2*(t : ℝ)^2 - 1) * nmShellKernel t m * nmShellKernel t n +
      nmShellRatio t m * nmShellRatio t n * nmShellKernel m n := by
  unfold nmShellRatio nmShellKernel
  field_simp [(nmShellDen_pos hm hn).ne', (nmShellDen_pos ht hm).ne',
    (nmShellDen_pos ht hn).ne'] <;> ring

theorem nmShellEnergy_pivot (I : Finset ℕ) (v : ℕ → ℝ) (t : ℕ)
    (hI : ∀ i ∈ I, 1 ≤ i) (ht : 1 ≤ t) :
    nmShellEnergy I v =
      (2*(t : ℝ)^2 - 1) * (nmShellRow I t v)^2 +
      nmShellEnergy I (fun n => v n * nmShellRatio t n) := by
  let c := 2*(t : ℝ)^2 - 1
  let a (n : ℕ) := v n * nmShellKernel t n
  let w (n : ℕ) := v n * nmShellRatio t n
  have hterm (m : ℕ) (hm : m ∈ I) (n : ℕ) (hn : n ∈ I) :
      v m * v n * nmShellKernel m n =
      (c * a m) * a n + w m * w n * nmShellKernel m n := by
    dsimp only [c, a, w]
    linear_combination (v m * v n) * nmShellKernel_pivot ht (hI m hm) (hI n hn)
  calc
    nmShellEnergy I v = ∑ m ∈ I, ∑ n ∈ I,
        ((c * a m) * a n + w m * w n * nmShellKernel m n) :=
      Finset.sum_congr rfl (fun m hm => Finset.sum_congr rfl (hterm m hm))
    _ = (∑ m ∈ I, (c * a m) * (∑ n ∈ I, a n)) + nmShellEnergy I w := by
      simp only [nmShellEnergy, Finset.mul_sum, Finset.sum_add_distrib]
    _ = c * (∑ n ∈ I, a n)^2 + nmShellEnergy I w := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      ring

theorem nmShellEnergy_nonneg (I : Finset ℕ) (v : ℕ → ℝ)
    (hI : ∀ i ∈ I, 1 ≤ i) : 0 ≤ nmShellEnergy I v := by
  classical
  induction I using Finset.induction_on generalizing v with
  | empty => simp [nmShellEnergy]
  | @insert t I ht ih =>
    have htp := hI t (Finset.mem_insert_self _ _)
    let w (n : ℕ) := v n * nmShellRatio t n
    have hw : w t = 0 := by simp [w, nmShellRatio]
    have hrem : nmShellEnergy (insert t I) w = nmShellEnergy I w := by
      simp [nmShellEnergy, Finset.sum_insert ht, hw]
    rw [nmShellEnergy_pivot (insert t I) v t hI htp]
    change 0 ≤ _ + nmShellEnergy (insert t I) w
    rw [hrem]
    exact add_nonneg
      (mul_nonneg (by linarith only [nmShellDen_pos htp htp]) (sq_nonneg _))
      (ih w (fun i hi => hI i (Finset.mem_insert_of_mem hi)))

theorem nmShell_split (I : Finset ℕ) (N h : ℕ) (v : ℕ → ℝ)
    (hI : ∀ i ∈ I, 1 ≤ i) (hN : 1 ≤ N) :
    nmShellEnergy I v = nmShellCompressed I N h v +
      nmShellEnergy I (fun n => v n * nmShellTaper N h n) := by
  induction h with
  | zero => simp [nmShellCompressed, nmShellTaper]
  | succ j ih =>
    let w (n : ℕ) := v n * nmShellTaper N j n
    have hs := nmShellEnergy_pivot I w (N+j) hI (by omega)
    have hw : (fun n => w n * nmShellRatio (N+j) n) =
        (fun n => v n * nmShellTaper N (j+1) n) := by
      funext n
      simp only [w, nmShellTaper, Finset.prod_range_succ, mul_assoc]
    rw [hw] at hs
    have hc : nmShellCompressed I N (j+1) v = nmShellCompressed I N j v +
        (2*((N+j : ℕ) : ℝ)^2 - 1) * (nmShellRow I (N+j) w)^2 :=
      Finset.sum_range_succ _ _
    rw [hc, add_assoc, ← hs]
    exact ih

theorem nmShell_ratio_bound {N t n : ℕ} (hN : 1 ≤ N)
    (ht : t ∈ Finset.Ico N (2*N)) (hn : n ∈ Finset.Ico N (2*N)) :
    |nmShellRatio t n| ≤ 3/5 := by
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
  have hd := nmShellDen_pos (hN.trans htl) (hN.trans hnl)
  rw [nmShellRatio, nmShellKernel, ← div_eq_mul_inv, abs_div, abs_of_pos hd,
    div_le_iff₀ hd, abs_le]
  constructor <;> linarith only [side n t (hN.trans htl) (by omega),
    side t n (hN.trans hnl) (by omega)]

theorem nmShellTaper_bound {N n : ℕ} (hN : 1 ≤ N)
    (hn : n ∈ Finset.Ico N (2*N)) (j : ℕ) (hj : j ≤ N) :
    |nmShellTaper N j n| ≤ (3/5 : ℝ)^j := by
  induction j with
  | zero => simp [nmShellTaper]
  | succ j ih =>
    have ht : N+j ∈ Finset.Ico N (2*N) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    rw [nmShellTaper, Finset.prod_range_succ, abs_mul, pow_succ]
    exact mul_le_mul (ih (by omega)) (nmShell_ratio_bound hN ht hn)
      (abs_nonneg _) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3/5) j)

theorem nmShell_energy_cap {N : ℕ} (hN : 1 ≤ N) (u : ℕ → ℝ)
    {a : ℝ} (ha : 0 ≤ a) (hu : ∀ n ∈ Finset.Ico N (2*N), |u n| ≤ a) :
    nmShellEnergy (Finset.Ico N (2*N)) u ≤ a^2 := by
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
  calc
    _ ≤ ∑ m ∈ I, ∑ n ∈ I, a^2 / (N : ℝ)^2 :=
      Finset.sum_le_sum (fun m hm => Finset.sum_le_sum (fun n hn => term m hm n hn))
    _ = _ := by
      simp only [Finset.sum_const, hc, nsmul_eq_mul]
      field_simp [hpos.ne'] <;> ring

theorem nmShell_compression_error {N h : ℕ} (hN : 1 ≤ N) (hh : h ≤ N)
    (v : ℕ → ℝ) (hv : ∀ n ∈ Finset.Ico N (2*N), |v n| ≤ 1) :
    let I := Finset.Ico N (2*N)
    0 ≤ nmShellEnergy I v - nmShellCompressed I N h v ∧
      nmShellEnergy I v - nmShellCompressed I N h v ≤ (3/5 : ℝ)^(2*h) := by
  let I := Finset.Ico N (2*N)
  let w (n : ℕ) := v n * nmShellTaper N h n
  have hI (n : ℕ) (hn : n ∈ I) : 1 ≤ n := hN.trans (Finset.mem_Ico.mp hn).1
  have he : nmShellEnergy I v - nmShellCompressed I N h v = nmShellEnergy I w := by
    linarith only [nmShell_split I N h v hI hN]
  change 0 ≤ nmShellEnergy I v - nmShellCompressed I N h v ∧ _
  rw [he]
  refine ⟨nmShellEnergy_nonneg I w hI, ?_⟩
  calc
    _ ≤ ((3/5 : ℝ)^h)^2 := by
      apply nmShell_energy_cap hN w (pow_nonneg (by norm_num) h)
      intro n hn
      dsimp only [w]
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul (hv n hn) (nmShellTaper_bound hN hn h hh)
        (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    _ = _ := by rw [← pow_mul, Nat.mul_comm h 2]

theorem nmShell_dyadic_decay (h : ℕ) : (3/5 : ℝ)^(2*h) ≤ 1 / ((2^h : ℕ) : ℝ) := by
  simpa only [pow_mul, div_pow, one_pow, Nat.cast_pow, Nat.cast_ofNat] using
    pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ (3/5)^2)
      (by norm_num : (3/5 : ℝ)^2 ≤ 1/2) h
```

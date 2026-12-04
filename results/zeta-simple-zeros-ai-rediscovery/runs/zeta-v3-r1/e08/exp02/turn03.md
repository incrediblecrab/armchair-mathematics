```lean
namespace MollifierDiagonal

noncomputable section

def indices (H : ℕ) := Finset.Icc 1 H

def multipleSum (H : ℕ) (x : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ h ∈ indices H, if d ∣ h then x h else 0

def mu (d : ℕ) : ℝ := (ArithmeticFunction.moebius d : ℤ)

def mass (H : ℕ) : ℝ := ∑ d ∈ indices H, mu d ^ 2 / (d.totient : ℝ)

def opt (H d : ℕ) : ℝ := mu d / (d.totient : ℝ) / mass H

theorem filter_divisors {H n : ℕ} (hn : n ∈ indices H) :
    (indices H).filter (fun d => d ∣ n) = n.divisors := by
  obtain ⟨hn1, hnH⟩ := Finset.mem_Icc.mp hn
  ext d
  simp only [Finset.mem_filter, indices, Finset.mem_Icc, Nat.mem_divisors]
  constructor
  · exact fun h => ⟨h.2, by omega⟩
  · rintro ⟨hd, _⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn1, (Nat.le_of_dvd hn1 hd).trans hnH⟩, hd⟩

theorem transpose_sum (H : ℕ) (w x : ℕ → ℝ) :
    ∑ d ∈ indices H, w d * multipleSum H x d =
      ∑ h ∈ indices H, x h * ∑ d ∈ h.divisors, w d := by
  simp only [multipleSum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [← filter_divisors hh, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hd : d ∣ h <;> simp [hd, mul_comm]

theorem gcd_kernel {H h k : ℕ} (hh : h ∈ indices H) :
    ∑ d ∈ indices H, (if d ∣ h ∧ d ∣ k then (d.totient : ℝ) else 0) =
      (h.gcd k : ℝ) := by
  have hh1 := (Finset.mem_Icc.mp hh).1
  have hg : h.gcd k ∈ indices H := Finset.mem_Icc.mpr
    ⟨Nat.gcd_pos_of_pos_left _ hh1, (Nat.gcd_le_left _ hh1).trans (Finset.mem_Icc.mp hh).2⟩
  simp_rw [← Nat.dvd_gcd_iff]
  rw [← Finset.sum_filter, filter_divisors hg]
  exact_mod_cast Nat.sum_totient (h.gcd k)

theorem diagonal_factorization (H : ℕ) (x : ℕ → ℝ) :
    ∑ d ∈ indices H, (d.totient : ℝ) * (multipleSum H x d)^2 =
      ∑ h ∈ indices H, ∑ k ∈ indices H, (h.gcd k : ℝ) * x h * x k := by
  calc
    _ = ∑ d ∈ indices H, ∑ h ∈ indices H, ∑ k ∈ indices H,
          (if d ∣ h ∧ d ∣ k then (d.totient : ℝ) else 0) * x h * x k := by
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [pow_two, multipleSum, Finset.sum_mul_sum]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun k _ => ?_
      by_cases hh : d ∣ h <;> by_cases hk : d ∣ k <;> simp [hh, hk, mul_assoc]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h hh => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul, gcd_kernel hh]

theorem mu_divisors (n : ℕ) :
    ∑ d ∈ n.divisors, mu d = if n = 1 then 1 else 0 := by
  have hs (f : ArithmeticFunction ℤ) :
      (f * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n =
        ∑ d ∈ n.divisors, f d := ArithmeticFunction.coe_mul_zeta_apply
  have hm : ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) = 1 :=
    ArithmeticFunction.moebius_mul_coe_zeta
  have hc : ∑ d ∈ n.divisors, mu d =
      ((∑ d ∈ n.divisors, ArithmeticFunction.moebius d : ℤ) : ℝ) := by simp [mu]
  rw [hc, ← hs, hm]
  by_cases hn : n = 1 <;> simp [hn]

theorem constraint {H : ℕ} (hH : 1 ≤ H) (x : ℕ → ℝ) :
    ∑ d ∈ indices H, mu d * multipleSum H x d = x 1 := by
  rw [transpose_sum]
  simp [mu_divisors, mul_ite, indices, hH]

theorem indices_succ (H : ℕ) : indices (H+1) = insert (H+1) (indices H) := by
  ext i
  simp only [indices, Finset.mem_Icc, Finset.mem_insert]
  omega

theorem multipleSum_succ (H : ℕ) (x : ℕ → ℝ) (d : ℕ) :
    multipleSum (H+1) x d =
      (if d ∣ H+1 then x (H+1) else 0) + multipleSum H x d := by
  have hn : H+1 ∉ indices H := by simp [indices]
  simp [multipleSum, indices_succ, hn]

theorem multipleSum_onto (H : ℕ) (y : ℕ → ℝ) :
    ∃ x : ℕ → ℝ, ∀ d ∈ indices H, multipleSum H x d = y d := by
  induction H generalizing y with
  | zero =>
    refine ⟨fun _ => 0, fun d hd => ?_⟩
    have := Finset.mem_Icc.mp hd
    omega
  | succ H ih =>
    let z := fun d : ℕ => y d - if d ∣ H+1 then y (H+1) else 0
    obtain ⟨x, hx⟩ := ih z
    let x' := fun h : ℕ => if h = H+1 then y (H+1) else x h
    have hsame (d : ℕ) : multipleSum H x' d = multipleSum H x d := by
      refine Finset.sum_congr rfl fun h hh => ?_
      have hle := (Finset.mem_Icc.mp hh).2
      have hne : h ≠ H+1 := by omega
      simp [x', hne]
    refine ⟨x', fun d hd => ?_⟩
    rw [multipleSum_succ, hsame, show x' (H+1) = y (H+1) from if_pos rfl]
    rw [indices_succ, Finset.mem_insert] at hd
    rcases hd with rfl | hd
    · have hz : multipleSum H x (H+1) = 0 := by
        apply Finset.sum_eq_zero
        intro h hh
        have hb := Finset.mem_Icc.mp hh
        exact if_neg (by intro hdiv; have := Nat.le_of_dvd hb.1 hdiv; omega)
      simp [hz]
    · rw [hx d hd]
      dsimp only [z]
      ring

theorem mass_pos {H : ℕ} (hH : 1 ≤ H) : 0 < mass H := by
  have h1 : 1 ∈ indices H := Finset.mem_Icc.mpr ⟨le_rfl, hH⟩
  have hp : (0 : ℝ) < mu 1 ^ 2 / (Nat.totient 1 : ℝ) := by norm_num [mu]
  exact hp.trans_le (Finset.single_le_sum (f := fun d : ℕ => mu d ^ 2 / (d.totient : ℝ))
    (fun d _ => by positivity) h1)

theorem opt_normalized {H : ℕ} (hH : 1 ≤ H) :
    ∑ d ∈ indices H, mu d * opt H d = 1 := by
  calc
    _ = (∑ d ∈ indices H, mu d ^ 2 / (d.totient : ℝ)) / mass H := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [opt, div_eq_mul_inv]
      ring
    _ = 1 := div_self (mass_pos hH).ne'

theorem opt_pair {H : ℕ} (hH : 1 ≤ H) (y : ℕ → ℝ) :
    ∑ d ∈ indices H, (d.totient : ℝ) * y d * opt H d =
      (∑ d ∈ indices H, mu d * y d) / mass H := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hφ := Nat.totient_pos.mpr (Finset.mem_Icc.mp hd).1
  have hφ' : (d.totient : ℝ) ≠ 0 := by exact_mod_cast hφ.ne'
  unfold opt
  field_simp [hφ', (mass_pos hH).ne']

def quadratic (H : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ h ∈ indices H, ∑ k ∈ indices H, (h.gcd k : ℝ) * x h * x k

theorem exact_gap {H : ℕ} (hH : 1 ≤ H) (x : ℕ → ℝ) (hx : x 1 = 1) :
    quadratic H x - 1 / mass H =
      ∑ d ∈ indices H, (d.totient : ℝ) * (multipleSum H x d - opt H d)^2 := by
  let y := multipleSum H x
  have hxy := opt_pair hH y
  have hoo := opt_pair hH (opt H)
  rw [opt_normalized hH] at hoo
  have hy : ∑ d ∈ indices H, mu d * y d = 1 := (constraint hH x).trans hx
  rw [hy] at hxy
  unfold quadratic
  rw [← diagonal_factorization]
  change (∑ d ∈ indices H, (d.totient : ℝ) * (y d)^2) - 1 / mass H = _
  calc
    _ = (∑ d ∈ indices H, (d.totient : ℝ) * (y d)^2) -
          2 * (∑ d ∈ indices H, (d.totient : ℝ) * y d * opt H d) +
          ∑ d ∈ indices H, (d.totient : ℝ) * opt H d * opt H d := by rw [hxy, hoo]; ring
    _ = _ := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      dsimp only [y]
      ring

theorem minimum {H : ℕ} (hH : 1 ≤ H) :
    (∀ x : ℕ → ℝ, x 1 = 1 → 1 / mass H ≤ quadratic H x) ∧
    (∃ x : ℕ → ℝ, x 1 = 1 ∧ quadratic H x = 1 / mass H) := by
  constructor
  · intro x hx
    apply sub_nonneg.mp
    rw [exact_gap hH x hx]
    exact Finset.sum_nonneg fun d _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  · obtain ⟨x, hx⟩ := multipleSum_onto H (opt H)
    have h1 : x 1 = 1 := by
      rw [← constraint hH x, ← opt_normalized hH]
      exact Finset.sum_congr rfl fun d hd => by rw [hx d hd]
    refine ⟨x, h1, sub_eq_zero.mp ?_⟩
    rw [exact_gap hH x h1]
    exact Finset.sum_eq_zero fun d hd => by simp [hx d hd]

def diagonal (H : ℕ) (b : ℕ → ℝ) : ℝ := quadratic H (fun h => b h / h)

theorem diagonal_minimum {H : ℕ} (hH : 1 ≤ H) :
    (∀ b : ℕ → ℝ, b 1 = 1 → 1 / mass H ≤ diagonal H b) ∧
    (∃ b : ℕ → ℝ, b 1 = 1 ∧ diagonal H b = 1 / mass H) := by
  obtain ⟨lower, attain⟩ := minimum hH
  constructor
  · intro b hb
    exact lower (fun h => b h / h) (by simp [hb])
  · obtain ⟨x, hx, hQ⟩ := attain
    refine ⟨fun h => (h : ℝ) * x h, by simp [hx], ?_⟩
    calc
      _ = quadratic H x := by
        unfold diagonal quadratic
        refine Finset.sum_congr rfl fun h hh => Finset.sum_congr rfl fun k hk => ?_
        have hhp : (0 : ℝ) < h := by exact_mod_cast (Finset.mem_Icc.mp hh).1
        have hkp : (0 : ℝ) < k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
        field_simp [hhp.ne', hkp.ne']
      _ = _ := hQ

end
end MollifierDiagonal
```

```lean
namespace MollifierIncidence

def box (H : ℕ) := Finset.Icc 1 H

theorem interval_sum {R : Type*} [AddCommMonoid R] {H d n : ℕ}
    (hd : 0 < d) (hn : 0 < n) (hnH : n ≤ H) (f : ℕ → ℕ → R) :
    (∑ k ∈ box H, if d ∣ k ∧ k ∣ n then f (k/d) (n/k) else 0) =
      if d ∣ n then ∑ j ∈ (n/d).divisors, f j ((n/d)/j) else 0 := by
  classical
  by_cases hdn : d ∣ n
  · rw [if_pos hdn]
    obtain ⟨q, rfl⟩ := hdn
    have hq : q ≠ 0 := by
      intro h
      simp [h] at hn
    have he : (box H).filter (fun k => d ∣ k ∧ k ∣ d*q) =
        q.divisors.image (fun j => d*j) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_image, Nat.mem_divisors]
      constructor
      · rintro ⟨_, ⟨j, rfl⟩, ⟨l, hl⟩⟩
        refine ⟨j, ⟨⟨l, ?_⟩, hq⟩, rfl⟩
        exact mul_left_cancel₀ hd.ne' (by simpa only [Nat.mul_assoc] using hl)
      · rintro ⟨j, ⟨hj, _⟩, rfl⟩
        have hjp : 0 < j := by
          by_contra! h
          have he : j = 0 := by omega
          simp [he, hq] at hj
        have hk : d*j ∣ d*q := mul_dvd_mul_left d hj
        exact ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd hjp, (Nat.le_of_dvd hn hk).trans hnH⟩,
          ⟨j, rfl⟩, hk⟩
    rw [← Finset.sum_filter, he, Finset.sum_image]
    · simp only [Nat.mul_div_cancel_left _ hd, Nat.mul_div_mul_left _ _ hd]
    · intro a _ b _ hab
      exact mul_left_cancel₀ hd.ne' hab
  · rw [if_neg hdn]
    apply Finset.sum_eq_zero
    intro k _
    exact if_neg (fun h => hdn (dvd_trans h.1 h.2))

theorem mu_sum (n : ℕ) :
    (∑ j ∈ n.divisors, ArithmeticFunction.moebius j) =
      if n = 1 then (1 : ℤ) else 0 := by
  let Z : ArithmeticFunction ℤ := ArithmeticFunction.zeta
  have hz : ArithmeticFunction.moebius * Z = 1 := by
    dsimp only [Z]
    first
    | exact ArithmeticFunction.moebius_mul_coe_zeta
    | exact ArithmeticFunction.moebius_mul_natCast_zeta
    | solve | simp
    | exact?
  have h := congrArg (fun a : ArithmeticFunction ℤ => a n) hz
  change (ArithmeticFunction.moebius * Z) n = (1 : ArithmeticFunction ℤ) n at h
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal] at h
  calc
    _ = ∑ j ∈ n.divisors, ArithmeticFunction.moebius j * Z (n/j) := by
      apply Finset.sum_congr rfl
      intro j hj
      obtain ⟨hjn, hn⟩ := Nat.mem_divisors.mp hj
      have hq : n/j ≠ 0 := by
        intro he
        have hm := Nat.div_mul_cancel hjn
        rw [he, zero_mul] at hm
        exact hn hm.symm
      change _ = _ * ((ArithmeticFunction.zeta (n/j) : ℕ) : ℤ)
      simp [ArithmeticFunction.zeta, hq]
    _ = (1 : ArithmeticFunction ℤ) n := h
    _ = _ := by simp [ArithmeticFunction.one_apply]

theorem mu_sum_complement (n : ℕ) :
    (∑ j ∈ n.divisors, ArithmeticFunction.moebius (n/j)) =
      if n = 1 then (1 : ℤ) else 0 := by
  calc
    _ = ∑ p ∈ n.divisorsAntidiagonal, ArithmeticFunction.moebius p.2 :=
      (Nat.sum_divisorsAntidiagonal (fun _ j => ArithmeticFunction.moebius j)).symm
    _ = _ := (Nat.sum_divisorsAntidiagonal'
      (fun _ j => ArithmeticFunction.moebius j)).trans (mu_sum n)

noncomputable section

def mu (j : ℕ) : ℝ := ArithmeticFunction.moebius j

def entry (b : ℕ → ℝ) (d n : ℕ) : ℝ := if d ∣ n then b (n/d) else 0

def act (H : ℕ) (b x : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ n ∈ box H, entry b d n * x n

theorem inverse_act {H d : ℕ} (hd : d ∈ box H) (b c x : ℕ → ℝ)
    (hbc : ∀ q : ℕ, (∑ j ∈ q.divisors, b j * c (q/j)) =
      if q = 1 then 1 else 0) :
    act H b (act H c x) d = x d := by
  classical
  have hdp : 0 < d := (Finset.mem_Icc.mp hd).1
  have hrow (n : ℕ) (hn : n ∈ box H) :
      (∑ k ∈ box H, entry b d k * entry c k n) = if n = d then 1 else 0 := by
    obtain ⟨hnp, hnH⟩ := Finset.mem_Icc.mp hn
    calc
      _ = ∑ k ∈ box H, if d ∣ k ∧ k ∣ n then b (k/d) * c (n/k) else 0 := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases h₁ : d ∣ k <;> by_cases h₂ : k ∣ n <;> simp [entry, h₁, h₂]
      _ = _ := by
        rw [interval_sum hdp hnp hnH (fun i j => b i * c j), hbc]
        by_cases he : n = d
        · subst n
          simp [Nat.div_self hdp]
        · by_cases hv : d ∣ n
          · have hq : n/d ≠ 1 := by
              intro h
              have hm := Nat.div_mul_cancel hv
              rw [h, one_mul] at hm
              exact he hm.symm
            simp [he, hv, hq]
          · simp [he, hv]
  unfold act
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ n ∈ box H, (if n = d then (1 : ℝ) else 0) * x n := by
      apply Finset.sum_congr rfl
      intro n hn
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul, hrow n hn]
    _ = _ := by simp [ite_mul, hd]

theorem mobius_after_upper {H d : ℕ} (hd : d ∈ box H) (x : ℕ → ℝ) :
    act H mu (act H (fun _ => 1) x) d = x d := by
  apply inverse_act hd
  intro q
  simp only [mul_one, mu]
  split_ifs with h
  · exact_mod_cast (show (∑ j ∈ q.divisors, ArithmeticFunction.moebius j) = 1 by
      simpa [h] using mu_sum q)
  · exact_mod_cast (show (∑ j ∈ q.divisors, ArithmeticFunction.moebius j) = 0 by
      simpa [h] using mu_sum q)

theorem upper_after_mobius {H d : ℕ} (hd : d ∈ box H) (x : ℕ → ℝ) :
    act H (fun _ => 1) (act H mu x) d = x d := by
  apply inverse_act hd
  intro q
  simp only [one_mul, mu]
  split_ifs with h
  · exact_mod_cast (show (∑ j ∈ q.divisors, ArithmeticFunction.moebius (q/j)) = 1 by
      simpa [h] using mu_sum_complement q)
  · exact_mod_cast (show (∑ j ∈ q.divisors, ArithmeticFunction.moebius (q/j)) = 0 by
      simpa [h] using mu_sum_complement q)

end
end MollifierIncidence
```

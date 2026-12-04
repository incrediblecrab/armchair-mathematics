```lean
namespace MollifierIncidence

noncomputable section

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
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun i j => ArithmeticFunction.moebius i * Z j)] at h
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

def phi (n : ℕ) : ℝ := n.totient

def G (H : ℕ) : ℝ := ∑ d ∈ box H, (mu d)^2 / phi d

def optY (H d : ℕ) : ℝ := mu d / phi d / G H

def witness (H n : ℕ) : ℝ := (n : ℝ) * act H mu (optY H) n

def coord (H : ℕ) (x : ℕ → ℝ) := act H (fun _ => 1) (fun n => x n / (n : ℝ))

def objective (H : ℕ) (y : ℕ → ℝ) : ℝ := ∑ d ∈ box H, phi d * (y d)^2

theorem phi_pos {H d : ℕ} (hd : d ∈ box H) : 0 < phi d := by
  have hp : 0 < d := (Finset.mem_Icc.mp hd).1
  have ht : 0 < d.totient := by
    first | exact Nat.totient_pos.mpr hp | exact Nat.totient_pos.2 hp | exact Nat.totient_pos hp
  exact_mod_cast ht

theorem G_pos {H : ℕ} (hH : 1 ≤ H) : 0 < G H := by
  have h1 : 1 ∈ box H := Finset.mem_Icc.mpr ⟨le_rfl, hH⟩
  apply Finset.sum_pos' (fun d hd => div_nonneg (sq_nonneg _) (phi_pos hd).le)
  exact ⟨1, h1, by norm_num [mu, phi]⟩

theorem act_one (H : ℕ) (b y : ℕ → ℝ) :
    act H b y 1 = ∑ d ∈ box H, b d * y d := by simp [act, entry]

theorem normal_coord {H : ℕ} (hH : 1 ≤ H) (x : ℕ → ℝ) :
    (∑ d ∈ box H, mu d * coord H x d) = x 1 := by
  have h1 : 1 ∈ box H := Finset.mem_Icc.mpr ⟨le_rfl, hH⟩
  have h := mobius_after_upper h1 (fun n => x n / (n : ℝ))
  rw [act_one] at h
  simpa only [coord, Nat.cast_one, div_one] using h

theorem normal_optY {H : ℕ} (hH : 1 ≤ H) :
    (∑ d ∈ box H, mu d * optY H d) = 1 := by
  calc
    _ = (∑ d ∈ box H, (mu d)^2 / phi d) / G H := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro d _
      unfold optY
      ring
    _ = 1 := div_self (G_pos hH).ne'

theorem completion {H : ℕ} (hH : 1 ≤ H) (y : ℕ → ℝ)
    (hy : (∑ d ∈ box H, mu d * y d) = 1) :
    objective H y - 1/G H = ∑ d ∈ box H, phi d * (y d - optY H d)^2 := by
  have hg := (G_pos hH).ne'
  symm
  calc
    _ = ∑ d ∈ box H, (phi d*(y d)^2 - 2*(mu d*y d)/G H +
          ((mu d)^2 / phi d)/(G H)^2) := by
      apply Finset.sum_congr rfl
      intro d hd
      unfold optY
      field_simp [(phi_pos hd).ne', hg] <;> ring
    _ = objective H y - 2*1/G H + G H/(G H)^2 := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_div, ← Finset.mul_sum, hy] <;> rfl
    _ = _ := by field_simp [hg] <;> ring

theorem witness_coord {H d : ℕ} (hd : d ∈ box H) : coord H (witness H) d = optY H d := by
  calc
    _ = act H (fun _ => 1) (act H mu (optY H)) d := by
      apply Finset.sum_congr rfl
      intro n hn
      have hn' : 0 < n := (Finset.mem_Icc.mp hn).1
      have hne : (n : ℝ) ≠ 0 := by exact_mod_cast hn'.ne'
      simp [witness, hne]
    _ = _ := upper_after_mobius hd _

theorem exact_minimum {H : ℕ} (hH : 1 ≤ H) :
    witness H 1 = 1 ∧ objective H (coord H (witness H)) = 1/G H ∧
      ∀ x : ℕ → ℝ, x 1 = 1 → 1/G H ≤ objective H (coord H x) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [witness, Nat.cast_one, one_mul, act_one, normal_optY hH]
  · calc
      _ = objective H (optY H) :=
        Finset.sum_congr rfl (fun d hd => by rw [witness_coord hd])
      _ = _ := sub_eq_zero.mp (by simpa using completion hH (optY H) (normal_optY hH))
  · intro x hx
    apply sub_nonneg.mp
    rw [completion hH _ ((normal_coord hH x).trans hx)]
    exact Finset.sum_nonneg (fun d hd => mul_nonneg (phi_pos hd).le (sq_nonneg _))

end
end MollifierIncidence
```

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

theorem divisor_delta {R : Type*} [Zero R] [One R] {d n : ℕ} (hd : 0 < d) :
    (if d ∣ n then (if n/d = 1 then (1 : R) else 0) else 0) =
      if n = d then 1 else 0 := by
  by_cases he : n = d
  · subst n
    simp [Nat.div_self hd]
  · rw [if_neg he]
    by_cases hv : d ∣ n
    · have hquot : n/d ≠ 1 := by
        intro h
        apply he
        calc
          n = n/d*d := (Nat.div_mul_cancel hv).symm
          _ = d := by rw [h, one_mul]
      rw [if_pos hv, if_neg hquot]
    · rw [if_neg hv]

theorem mu_sum (n : ℕ) :
    (∑ j ∈ n.divisors, ArithmeticFunction.moebius j) =
      if n = 1 then (1 : ℤ) else 0 := by
  let Z : ArithmeticFunction ℤ := ArithmeticFunction.zeta
  have hz : ArithmeticFunction.moebius * Z = 1 := ArithmeticFunction.moebius_mul_coe_zeta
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
        exact divisor_delta hdp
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
  have ht : 0 < d.totient := Nat.totient_pos.mpr hp
  unfold phi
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
      change (∑ n ∈ box H, entry (fun _ => 1) d n * (witness H n / (n : ℝ))) =
        ∑ n ∈ box H, entry (fun _ => 1) d n * act H mu (optY H) n
      apply Finset.sum_congr rfl
      intro n hn
      have hn' : 0 < n := (Finset.mem_Icc.mp hn).1
      have hne : (n : ℝ) ≠ 0 := by exact_mod_cast hn'.ne'
      exact congrArg (entry (fun _ => 1) d n * ·)
        ((div_eq_iff hne).mpr (mul_comm (n : ℝ) (act H mu (optY H) n)))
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

def upper {R : Type*} [AddCommMonoid R] (H : ℕ) (a : ℕ → R) (d : ℕ) : R :=
  ∑ h ∈ box H, if d ∣ h then a h else 0

theorem divisor_row {R : Type*} [AddCommMonoid R] {n H : ℕ}
    (hn : 0 < n) (hnH : n ≤ H) (f : ℕ → R) :
    (∑ d ∈ box H, if d ∣ n then f d else 0) = ∑ d ∈ n.divisors, f d := by
  have he : (box H).filter (fun d => d ∣ n) = n.divisors := by
    ext d
    simp only [Finset.mem_filter, box, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · exact fun h => ⟨h.2, hn.ne'⟩
    · rintro ⟨hd, _⟩
      have hp : 0 < d := by
        by_contra! hh
        obtain rfl : d = 0 := by omega
        simpa [hn.ne'] using hd
      exact ⟨⟨hp, (Nat.le_of_dvd hn hd).trans hnH⟩, hd⟩
  rw [← Finset.sum_filter, he]

theorem diagonalize {R : Type*} [CommRing R] (H : ℕ) (J a b : ℕ → R) :
    (∑ h ∈ box H, ∑ k ∈ box H,
      (∑ d ∈ (Nat.gcd h k).divisors, J d) * a h * b k) =
    ∑ d ∈ box H, J d * upper H a d * upper H b d := by
  classical
  symm
  calc
    _ = ∑ d ∈ box H, ∑ h ∈ box H, ∑ k ∈ box H,
        if d ∣ Nat.gcd h k then J d * a h * b k else 0 := by
      apply Finset.sum_congr rfl
      intro d _
      calc
        _ = upper H a d * (J d * upper H b d) := by ring
        _ = _ := by
          unfold upper
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro h _
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          by_cases h₁ : d ∣ h <;> by_cases h₂ : d ∣ k <;>
            simp [Nat.dvd_gcd_iff, h₁, h₂, mul_left_comm, mul_assoc]
    _ = ∑ h ∈ box H, ∑ k ∈ box H, ∑ d ∈ box H,
        if d ∣ Nat.gcd h k then J d * a h * b k else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro h _
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro h hh
      apply Finset.sum_congr rfl
      intro k _
      have hh' : 1 ≤ h ∧ h ≤ H := Finset.mem_Icc.mp hh
      have hd := Nat.gcd_dvd_left h k
      have hp : 0 < Nat.gcd h k := by
        by_contra! hle
        have he : Nat.gcd h k = 0 := by omega
        rw [he, zero_dvd_iff] at hd
        omega
      rw [divisor_row hp ((Nat.le_of_dvd hh'.1 hd).trans hh'.2)]
      simp only [Finset.sum_mul]

def gcdForm (H : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ h ∈ box H, ∑ k ∈ box H, (Nat.gcd h k : ℝ) * (x h / h) * (x k / k)

theorem gcdForm_eq (H : ℕ) (x : ℕ → ℝ) :
    gcdForm H x = objective H (coord H x) := by
  have ht (n : ℕ) : (∑ d ∈ n.divisors, phi d) = (n : ℝ) := by
    unfold phi
    exact_mod_cast Nat.sum_totient n
  have hu (d : ℕ) : upper H (fun n => x n / (n : ℝ)) d = coord H x d := by
    unfold upper coord act
    apply Finset.sum_congr rfl
    intro n _
    by_cases hd : d ∣ n <;> simp [entry, hd]
  simpa only [ht, hu, gcdForm, objective, pow_two, mul_assoc] using
    diagonalize H phi (fun n => x n / (n : ℝ)) (fun n => x n / (n : ℝ))

theorem gcdForm_minimum {H : ℕ} (hH : 1 ≤ H) :
    witness H 1 = 1 ∧ gcdForm H (witness H) = 1/G H ∧
      ∀ x : ℕ → ℝ, x 1 = 1 → 1/G H ≤ gcdForm H x := by
  simpa only [gcdForm_eq] using exact_minimum hH

theorem witness_pairing {H : ℕ} (hH : 1 ≤ H) (z : ℕ → ℝ) :
    (∑ d ∈ box H, phi d * coord H (witness H) d * coord H z d) = z 1 / G H := by
  rw [← normal_coord hH z, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d hd
  rw [witness_coord hd]
  unfold optY
  field_simp [(phi_pos hd).ne', (G_pos hH).ne'] <;> ring

theorem log_leg_vanishes {H : ℕ} (hH : 1 ≤ H) :
    (∑ d ∈ box H, phi d * coord H (witness H) d *
      coord H (fun k => witness H k * Real.log (k : ℝ)) d) = 0 := by
  rw [witness_pairing hH]
  simp

def muC (n : ℕ) : ℂ := ArithmeticFunction.moebius n

theorem muC_sum (q : ℕ) :
    (∑ j ∈ q.divisors, muC j) = if q = 1 then (1 : ℂ) else 0 := by
  unfold muC
  split_ifs with h
  · exact_mod_cast (show (∑ j ∈ q.divisors, ArithmeticFunction.moebius j) = 1 by
      simpa [h] using mu_sum q)
  · exact_mod_cast (show (∑ j ∈ q.divisors, ArithmeticFunction.moebius j) = 0 by
      simpa [h] using mu_sum q)

def jordan (W : ℕ → ℂ) (d : ℕ) : ℂ := ∑ e ∈ d.divisors, W e * muC (d/e)

theorem jordan_sum {n : ℕ} (hn : 0 < n) (W : ℕ → ℂ) :
    (∑ d ∈ n.divisors, jordan W d) = W n := by
  classical
  calc
    _ = ∑ d ∈ box n, if d ∣ n then jordan W d else 0 :=
      (divisor_row hn (le_refl n) (jordan W)).symm
    _ = ∑ d ∈ box n, ∑ e ∈ box n,
        if e ∣ d ∧ d ∣ n then W e * muC (d/e) else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      by_cases h : d ∣ n
      · simp only [h, if_true, and_true]
        exact (divisor_row (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hd).2
          (fun e => W e * muC (d/e))).symm
      · simp [h]
    _ = ∑ e ∈ box n, W e * (if n = e then (1 : ℂ) else 0) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e he
      have hp : 0 < e := (Finset.mem_Icc.mp he).1
      calc
        _ = W e * ∑ d ∈ box n, if e ∣ d ∧ d ∣ n then muC (d/e) else 0 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro d _
          by_cases h : e ∣ d ∧ d ∣ n <;> simp [h]
        _ = _ := by
          rw [interval_sum hp hn (le_refl n) (fun i _ => muC i), muC_sum, divisor_delta hp]
    _ = _ := by
      have hh : n ∈ box n := Finset.mem_Icc.mpr ⟨hn, le_rfl⟩
      simp [mul_ite, hh]

def shiftedLeg (x : ℕ → ℝ) (u : ℂ) (n : ℕ) : ℂ := (x n : ℂ) / (n : ℂ) ^ (1 + u)

theorem shifted_diagonal (H : ℕ) (x : ℕ → ℝ) (α β : ℂ) :
    (∑ h ∈ box H, ∑ k ∈ box H,
      (Nat.gcd h k : ℂ) ^ (1 + α + β) * shiftedLeg x β h * shiftedLeg x α k) =
    ∑ d ∈ box H, jordan (fun e => (e : ℂ) ^ (1 + α + β)) d *
      upper H (shiftedLeg x β) d * upper H (shiftedLeg x α) d := by
  let W := fun n : ℕ => (n : ℂ) ^ (1 + α + β)
  calc
    _ = ∑ h ∈ box H, ∑ k ∈ box H, (∑ d ∈ (Nat.gcd h k).divisors, jordan W d) *
          shiftedLeg x β h * shiftedLeg x α k := by
      apply Finset.sum_congr rfl
      intro h hh
      apply Finset.sum_congr rfl
      intro k _
      have hp : 0 < h := (Finset.mem_Icc.mp hh).1
      have hg : 0 < Nat.gcd h k := by
        by_contra! hle
        have he : Nat.gcd h k = 0 := by omega
        have hd := Nat.gcd_dvd_left h k
        rw [he, zero_dvd_iff] at hd
        omega
      rw [jordan_sum hg]
    _ = _ := diagonalize H (jordan W) (shiftedLeg x β) (shiftedLeg x α)

end
end MollifierIncidence
```

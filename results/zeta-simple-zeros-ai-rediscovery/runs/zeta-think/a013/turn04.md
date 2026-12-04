```lean
open ArithmeticFunction in
set_option maxHeartbeats 3000000 in
theorem selberg_bounded_mollifier_coordinates (M : ℕ) (hM : 1 ≤ M) :
    let D := Finset.Icc 1 M
    let S := D.filter Squarefree
    let W := ∑ n ∈ S, (1 : ℝ) / n.totient
    let v := fun d : ℕ => ((moebius d : ℤ) : ℝ) *
      (∑ n ∈ S.filter (fun n => d ∣ n), (1 : ℝ) / n.totient) / W
    v 1 = 1 ∧ (∀ d ∉ S, v d = 0) ∧ (∀ d, |(d : ℝ) * v d| ≤ 1) ∧
      ∀ r ∈ D, (∑ d ∈ D, if r ∣ d then v d else 0) =
        ((moebius r : ℤ) : ℝ) / r.totient / W := by
  classical
  let D := Finset.Icc 1 M
  let S := D.filter Squarefree
  let w (n : ℕ) : ℝ := 1 / n.totient
  let W := ∑ n ∈ S, w n
  let u (d : ℕ) : ℝ := (moebius d : ℤ)
  let R (d : ℕ) := S.filter (fun n => d ∣ n)
  let A (d : ℕ) := ∑ n ∈ R d, w n
  let v (d : ℕ) := u d * A d / W
  change v 1 = 1 ∧ (∀ d ∉ S, v d = 0) ∧ (∀ d, |(d : ℝ) * v d| ≤ 1) ∧
    ∀ r ∈ D, (∑ d ∈ D, if r ∣ d then v d else 0) = u r / r.totient / W
  have hw (n : ℕ) : 0 ≤ w n := by dsimp [w]; positivity
  have hW : 0 < W := by
    apply Finset.sum_pos' (fun n _ => hw n)
    exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hM⟩, by simp⟩,
      by norm_num [w]⟩
  have down {n a : ℕ} (hn : n ∈ S) (ha : a ∣ n) : a ∈ S := by
    obtain ⟨hnD, hsf⟩ := Finset.mem_filter.mp hn
    obtain ⟨hl, hh⟩ := Finset.mem_Icc.mp hnD
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.pos_of_dvd_of_pos ha hl, (Nat.le_of_dvd hl ha).trans hh⟩, ?_⟩
    exact fun x hx => hsf x (hx.trans ha)
  have hA1 : A 1 = W := by simp [A, R, W]
  have outside (d : ℕ) (hd : d ∉ S) : v d = 0 := by
    have hz : A d = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      obtain ⟨hs, hdn⟩ := Finset.mem_filter.mp hn
      exact (hd (down hs hdn)).elim
    simp [v, hz]
  -- Pair each multiple of p*d with the squarefree integer obtained by removing p.
  have thin (p d : ℕ) (hp : p.Prime) : (p : ℝ) * A (p*d) ≤ A d := by
    let B := (R d).filter (fun k => p*k ∈ S)
    have free {k : ℕ} (hk : k ∈ B) : ¬ p ∣ k := by
      obtain ⟨_, hs⟩ := Finset.mem_filter.mp hk
      have hsf := (Finset.mem_filter.mp hs).2
      intro hd
      have hunit : IsUnit p := hsf p (mul_dvd_mul (dvd_refl p) hd)
      exact hp.ne_one (by simpa using hunit)
    have image_eq : R (p*d) = B.image (fun k => p*k) := by
      ext n
      constructor
      · intro hn
        obtain ⟨hs, j, hj⟩ := Finset.mem_filter.mp hn
        have he : n = p*(d*j) := hj.trans (Nat.mul_assoc p d j)
        rw [he] at hs
        refine Finset.mem_image.mpr ⟨d*j, Finset.mem_filter.mpr ⟨?_, hs⟩, he.symm⟩
        exact Finset.mem_filter.mpr
          ⟨down hs (dvd_mul_of_dvd_right (dvd_refl _) _), ⟨j, rfl⟩⟩
      · intro hn
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
        obtain ⟨hr, hs⟩ := Finset.mem_filter.mp hk
        exact Finset.mem_filter.mpr
          ⟨hs, mul_dvd_mul (dvd_refl p) (Finset.mem_filter.mp hr).2⟩
    have hdj : Disjoint B (R (p*d)) := by
      apply Finset.disjoint_left.mpr
      intro k hk hn
      exact free hk ((dvd_mul_of_dvd_left (dvd_refl p) d).trans (Finset.mem_filter.mp hn).2)
    have weight (k : ℕ) (hk : k ∈ B) : w k = ((p : ℝ) - 1) * w (p*k) := by
      have hc := hp.coprime_iff_not_dvd.mpr (free hk)
      have ht : ((p*k).totient : ℝ) = ((p : ℝ) - 1) * (k.totient : ℝ) := by
        rw [Nat.totient_mul hc, Nat.totient_prime hp, Nat.cast_mul, Nat.cast_sub hp.pos,
          Nat.cast_one]
      have hp1 : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
      have hkS : k ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1
      have hkpos := (Finset.mem_Icc.mp (Finset.mem_filter.mp hkS).1).1
      have hkt : (k.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hkpos).ne'
      dsimp only [w]
      rw [ht]
      field_simp [hp1, hkt] <;> ring
    have strip : (∑ k ∈ B, w k) = ((p : ℝ) - 1) * A (p*d) := by
      change _ = ((p : ℝ) - 1) * ∑ n ∈ R (p*d), w n
      rw [image_eq, Finset.sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hp.pos e),
        Finset.mul_sum]
      exact Finset.sum_congr rfl weight
    calc
      (p : ℝ) * A (p*d) = (∑ k ∈ B, w k) + A (p*d) := by rw [strip]; ring
      _ = ∑ k ∈ B ∪ R (p*d), w k := (Finset.sum_union hdj).symm
      _ ≤ A d := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro k hk
          rcases Finset.mem_union.mp hk with h | h
          · exact (Finset.mem_filter.mp h).1
          · obtain ⟨hs, hd⟩ := Finset.mem_filter.mp h
            exact Finset.mem_filter.mpr
              ⟨hs, (dvd_mul_of_dvd_right (dvd_refl d) p).trans hd⟩
        · exact fun k _ _ => hw k
  have major (d : ℕ) : d ≠ 0 → (d : ℝ) * A d ≤ W := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro hd
      by_cases e : d = 1
      · simp [e, hA1]
      obtain ⟨p, hp, k, hk⟩ := Nat.exists_prime_and_dvd e
      subst d
      have hkpos : 0 < k := Nat.pos_of_ne_zero (fun h => hd (by simp [h]))
      have hlt : k < p*k := by simpa only [one_mul] using mul_lt_mul_of_pos_right hp.one_lt hkpos
      calc
        ((p*k : ℕ) : ℝ) * A (p*k) = (k : ℝ) * ((p : ℝ) * A (p*k)) := by push_cast; ring
        _ ≤ (k : ℝ) * A k := mul_le_mul_of_nonneg_left (thin p k hp) (Nat.cast_nonneg _)
        _ ≤ W := ih k hlt hkpos.ne'
  have mu_sum (n : ℕ) : (∑ d ∈ n.divisors, u d) = if n = 1 then 1 else 0 := by
    have hi : (∑ d ∈ n.divisors, moebius d) = (if n = 1 then 1 else 0 : ℤ) := by
      rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta] <;> rfl
    dsimp only [u]
    by_cases e : n = 1 <;> simp only [e, ite_true, ite_false] at hi ⊢ <;> exact_mod_cast hi
  have abs_u {d : ℕ} (hd : Squarefree d) : |u d| ≤ 1 := by
    have hs (k : ℕ) : ((-1 : ℤ) ^ k) ^ 2 = 1 := by
      rw [← pow_mul, Nat.mul_comm k 2, pow_mul]
      norm_num
    have hi : moebius d ^ 2 = 1 := by
      rw [moebius_apply_of_squarefree hd]
      exact hs _
    have hr : u d ^ 2 = 1 := by dsimp only [u]; exact_mod_cast hi
    nlinarith only [hr, sq_abs (u d), sq_nonneg (|u d| - 1)]
  have inner (r n : ℕ) (hr : r ∈ D) (hn : n ∈ S) :
      (∑ d ∈ D, if r ∣ d ∧ d ∣ n then u d else 0) = if r = n then u r else 0 := by
    by_cases hd : r ∣ n
    · obtain ⟨k, rfl⟩ := hd
      have hrp := (Finset.mem_Icc.mp hr).1
      have hnp := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      have hk0 : k ≠ 0 := fun e => by simp [e] at hnp
      have he : D.filter (fun d => r ∣ d ∧ d ∣ r*k) =
          k.divisors.image (fun j => r*j) := by
        ext d
        constructor
        · intro h
          obtain ⟨_, ⟨j, rfl⟩, hj⟩ := Finset.mem_filter.mp h
          obtain ⟨i, hi⟩ := hj
          have hdj : j ∣ k := ⟨i, Nat.eq_of_mul_eq_mul_left hrp (hi.trans (Nat.mul_assoc r j i))⟩
          exact Finset.mem_image.mpr ⟨j, Nat.mem_divisors.mpr ⟨hdj, hk0⟩, rfl⟩
        · intro h
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
          have hdj : r*j ∣ r*k := mul_dvd_mul (dvd_refl r) (Nat.mem_divisors.mp hj).1
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (down hn hdj)).1, ⟨j, rfl⟩, hdj⟩
      have mult (j : ℕ) (hj : j ∈ k.divisors) : u (r*j) = u r * u j := by
        have hdj : r*j ∣ r*k := mul_dvd_mul (dvd_refl r) (Nat.mem_divisors.mp hj).1
        have hg : IsUnit (r.gcd j) := (Finset.mem_filter.mp hn).2 (r.gcd j)
          ((mul_dvd_mul (Nat.gcd_dvd_left r j) (Nat.gcd_dvd_right r j)).trans hdj)
        have hc : r.Coprime j := by change r.gcd j = 1; simpa using hg
        have hi : moebius (r*j) = moebius r * moebius j := by
          first | exact isMultiplicative_moebius.map_mul_of_coprime hc | exact?
        dsimp only [u]
        exact_mod_cast hi
      rw [← Finset.sum_filter, he,
        Finset.sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hrp e)]
      calc
        _ = u r * ∑ j ∈ k.divisors, u j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl mult
        _ = _ := by
          rw [mu_sum]
          by_cases hk : k = 1
          · simp [hk]
          · have hne : r ≠ r*k := by
              intro e
              exact hk (Nat.eq_of_mul_eq_mul_left hrp (show r*k = r*1 by simpa using e.symm))
            simp [hk, hne]
    · have hne : r ≠ n := by rintro rfl; exact hd (dvd_refl _)
      rw [if_neg hne]
      apply Finset.sum_eq_zero
      intro d _
      exact if_neg (fun h => hd (h.1.trans h.2))
  refine ⟨?_, outside, ?_, ?_⟩
  · have hu : u 1 = 1 := by simpa using mu_sum 1
    simp [v, hu, hA1, hW.ne']
  · intro d
    by_cases hd : d ∈ S
    · have hA : 0 ≤ A d := Finset.sum_nonneg (fun n _ => hw n)
      have hp := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
      dsimp only [v]
      rw [abs_div, abs_mul, abs_of_nonneg hA, abs_of_pos hW]
      calc
        _ ≤ (d : ℝ) * (1 * A d / W) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (abs_u (Finset.mem_filter.mp hd).2) hA) hW.le)
          (Nat.cast_nonneg _)
        _ = ((d : ℝ) * A d) / W := by ring
        _ ≤ 1 := (div_le_one hW).mpr (major d (Nat.ne_of_gt hp))
    · simp [outside d hd]
  · intro r hr
    have expand (d : ℕ) : (if r ∣ d then v d else 0) =
        (∑ n ∈ S, (if r ∣ d ∧ d ∣ n then u d else 0) * w n) / W := by
      by_cases e : r ∣ d
      · rw [if_pos e]
        dsimp only [v, A, R]
        rw [Finset.sum_filter, Finset.mul_sum]
        apply congrArg (· / W)
        apply Finset.sum_congr rfl
        intro n _
        by_cases hd : d ∣ n <;> simp [e, hd]
      · simp [e]
    calc
      _ = (∑ d ∈ D, ∑ n ∈ S, (if r ∣ d ∧ d ∣ n then u d else 0) * w n) / W := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun d _ => expand d
      _ = (∑ n ∈ S, (if r = n then u r else 0) * w n) / W := by
        rw [Finset.sum_comm]
        apply congrArg (· / W)
        apply Finset.sum_congr rfl
        intro n hn
        rw [← Finset.sum_mul, inner r n hr hn]
      _ = _ := by
        by_cases hs : r ∈ S
        · simp [ite_mul, hs, w, div_eq_mul_inv]
        · have hns : ¬ Squarefree r := fun h => hs (Finset.mem_filter.mpr ⟨hr, h⟩)
          have hu : u r = 0 := by simp [u, moebius_eq_zero_of_not_squarefree hns]
          simp [hu]
```

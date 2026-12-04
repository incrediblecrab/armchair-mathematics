```lean
open ArithmeticFunction in
set_option maxHeartbeats 2500000 in
theorem selberg_exact_gcd_diagonal_minimum (M : ℕ) (hM : 1 ≤ M) :
    IsLeast
      {q : ℝ | ∃ v : ℕ → ℝ, v 1 = 1 ∧
        q = ∑ h ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 M,
          (Nat.gcd h k : ℝ) * v h * v k}
      (1 / ∑ r ∈ (Finset.Icc 1 M).filter Squarefree, (1 : ℝ) / r.totient) := by
  classical
  let D := Finset.Icc 1 M
  let W := ∑ r ∈ D.filter Squarefree, (1 : ℝ) / r.totient
  let u (r : ℕ) : ℝ := (moebius r : ℤ)
  let L (n : ℕ) (v : ℕ → ℝ) (r : ℕ) : ℝ :=
    ∑ d ∈ Finset.Icc 1 n, if r ∣ d then v d else 0
  have hone : 1 ∈ D := Finset.mem_Icc.mpr ⟨le_rfl, hM⟩
  have hW : 0 < W := by
    apply Finset.sum_pos' (fun i _ => by positivity)
    exact ⟨1, Finset.mem_filter.mpr ⟨hone, by simp⟩, by norm_num⟩
  have hmu (n : ℕ) : (∑ d ∈ n.divisors, u d) = if n = 1 then 1 else 0 := by
    have hi : (∑ d ∈ n.divisors, moebius d) = (if n = 1 then 1 else 0 : ℤ) := by
      first
      | exact sum_moebius_eq n
      | simpa only [one_apply] using sum_moebius_eq n
      | rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]
      | rw [← mul_coe_zeta_apply, moebius_mul_coe_zeta, one_apply]
      | exact?
    dsimp only [u]
    by_cases e : n = 1 <;> simp only [e, if_true, if_false] at hi ⊢ <;> exact_mod_cast hi
  have hmu2 (n : ℕ) : u n ^ 2 = if Squarefree n then 1 else 0 := by
    have hs (k : ℕ) : ((-1 : ℤ) ^ k) ^ 2 = 1 := by
      rw [← pow_mul, Nat.mul_comm k 2, pow_mul]
      norm_num
    dsimp only [u]
    by_cases h : Squarefree n
    · rw [if_pos h]
      have hi : moebius n ^ 2 = 1 := by
        first
        | rw [moebius_apply_of_squarefree h]; exact hs _
        | simpa [moebius, h] using hs n.primeFactors.card
        | simp [moebius, h, ← pow_mul, Nat.mul_comm _ 2, pow_mul]
      exact_mod_cast hi
    · rw [if_neg h]
      have hi : moebius n = 0 := by
        first | exact moebius_eq_zero_of_not_squarefree h | simp [moebius, h]
      simp [hi]
  have mass : (∑ r ∈ D, u r ^ 2 / (r.totient : ℝ)) = W := by
    unfold W
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro r hr
    by_cases h : Squarefree r <;> simp [hmu2, h]
  have restrict_sum (n : ℕ) (hn : n ∈ D) (f : ℕ → ℝ) :
      (∑ r ∈ D, if r ∣ n then f r else 0) = ∑ r ∈ n.divisors, f r := by
    obtain ⟨hl, hh⟩ := Finset.mem_Icc.mp hn
    rw [← Finset.sum_filter]
    have he : D.filter (· ∣ n) = n.divisors := by
      ext r
      simp only [D, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨_, hd⟩
        exact ⟨hd, Nat.ne_of_gt hl⟩
      · rintro ⟨hd, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd hl, (Nat.le_of_dvd hl hd).trans hh⟩, hd⟩
    rw [he]
  have switch (v f : ℕ → ℝ) :
      (∑ r ∈ D, f r * L M v r) =
        ∑ h ∈ D, v h * ∑ r ∈ D, if r ∣ h then f r else 0 := by
    simp only [D, L, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro h hh
    apply Finset.sum_congr rfl
    intro r hr
    by_cases hd : r ∣ h <;> simp [hd, mul_comm]
  have dual (v : ℕ → ℝ) : (∑ r ∈ D, u r * L M v r) = v 1 := by
    rw [switch]
    calc
      _ = ∑ h ∈ D, if h = 1 then v 1 else 0 := by
        apply Finset.sum_congr rfl
        intro h hh
        rw [restrict_sum h hh, hmu]
        by_cases e : h = 1 <;> simp [e]
      _ = _ := by simp [hone]
  have kernel {h k : ℕ} (hh : h ∈ D) (hk : k ∈ D) :
      (Nat.gcd h k : ℝ) =
        ∑ r ∈ D, if r ∣ h ∧ r ∣ k then (r.totient : ℝ) else 0 := by
    obtain ⟨hp, hle⟩ := Finset.mem_Icc.mp hh
    have hg : Nat.gcd h k ∈ D := Finset.mem_Icc.mpr
      ⟨Nat.gcd_pos_of_pos_left _ hp, (Nat.le_of_dvd hp (Nat.gcd_dvd_left h k)).trans hle⟩
    calc
      _ = ∑ r ∈ (Nat.gcd h k).divisors, (r.totient : ℝ) := by
        exact_mod_cast (Nat.sum_totient (Nat.gcd h k)).symm
      _ = ∑ r ∈ D, if r ∣ Nat.gcd h k then (r.totient : ℝ) else 0 :=
        (restrict_sum _ hg _).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro r _
        have e : r ∣ Nat.gcd h k ↔ r ∣ h ∧ r ∣ k :=
          ⟨fun hd => ⟨hd.trans (Nat.gcd_dvd_left _ _), hd.trans (Nat.gcd_dvd_right _ _)⟩,
            fun hd => Nat.dvd_gcd hd.1 hd.2⟩
        simp only [e]
  have gram (v : ℕ → ℝ) :
      (∑ h ∈ D, ∑ k ∈ D, (Nat.gcd h k : ℝ) * v h * v k) =
        ∑ r ∈ D, (r.totient : ℝ) * (L M v r) ^ 2 := by
    symm
    calc
      _ = ∑ r ∈ D, ((r.totient : ℝ) * L M v r) * L M v r := by
        simp only [sq, mul_assoc]
      _ = _ := switch v (fun r => (r.totient : ℝ) * L M v r)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro h hh
        have row :
            (∑ r ∈ D, if r ∣ h then (r.totient : ℝ) * L M v r else 0) =
              ∑ k ∈ D, v k * (Nat.gcd h k : ℝ) := by
          calc
            _ = ∑ r ∈ D, (if r ∣ h then (r.totient : ℝ) else 0) * L M v r := by
              simp only [ite_mul, zero_mul]
            _ = _ := switch v (fun r => if r ∣ h then (r.totient : ℝ) else 0)
            _ = _ := by
              apply Finset.sum_congr rfl
              intro k hk
              rw [kernel hh hk]
              apply congrArg (v k * ·)
              apply Finset.sum_congr rfl
              intro r _
              by_cases a : r ∣ h <;> by_cases b : r ∣ k <;> simp [a, b]
        rw [row, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
  have onto (n : ℕ) : ∀ y : ℕ → ℝ, ∃ v : ℕ → ℝ,
      ∀ r ∈ Finset.Icc 1 n, L n v r = y r := by
    induction n with
    | zero => exact fun _ => ⟨fun _ => 0, by simp⟩
    | succ n ih =>
      intro y
      obtain ⟨v, hv⟩ := ih (fun r => y r - if r ∣ n+1 then y (n+1) else 0)
      let w (d : ℕ) := if d = n+1 then y (n+1) else v d
      have he : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
        ext d
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      refine ⟨w, ?_⟩
      intro r hr
      have hold : (∑ d ∈ Finset.Icc 1 n, if r ∣ d then w d else 0) = L n v r := by
        apply Finset.sum_congr rfl
        intro d hd
        have hne : d ≠ n+1 := by have := (Finset.mem_Icc.mp hd).2; omega
        simp [w, hne]
      have hw : w (n+1) = y (n+1) := by simp [w]
      rw [L, he, Finset.sum_insert (by simp), hold, hw]
      obtain ⟨hrp, hrl⟩ := Finset.mem_Icc.mp hr
      by_cases e : r = n+1
      · subst r
        have hz : L n v (n+1) = 0 := by
          apply Finset.sum_eq_zero
          intro d hd
          obtain ⟨hdp, hdl⟩ := Finset.mem_Icc.mp hd
          exact if_neg fun hdvd => by have := Nat.le_of_dvd hdp hdvd; omega
        simp [hz]
      · rw [hv r (Finset.mem_Icc.mpr ⟨hrp, by omega⟩)]
        ring
  let y (r : ℕ) : ℝ := u r / r.totient / W
  have hy : (∑ r ∈ D, u r * y r) = 1 := by
    calc
      _ = (∑ r ∈ D, u r ^ 2 / (r.totient : ℝ)) / W := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun r _ => by dsimp only [y]; ring
      _ = 1 := by rw [mass, div_self hW.ne']
  have hyφ {r : ℕ} (hr : r ∈ D) : (r.totient : ℝ) * y r = u r / W := by
    have hp := (Finset.mem_Icc.mp hr).1
    have hφ : 0 < r.totient := by
      first | exact Nat.totient_pos.mpr hp | exact Nat.totient_pos hp | exact?
    have hφ' : (r.totient : ℝ) ≠ 0 := by exact_mod_cast hφ.ne'
    dsimp only [y]
    field_simp
  have yy : (∑ r ∈ D, (r.totient : ℝ) * y r ^ 2) = 1 / W := by
    calc
      _ = (∑ r ∈ D, u r * y r) / W := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro r hr
        rw [sq, ← mul_assoc, hyφ hr]
        ring
      _ = _ := by rw [hy]
  have cross (v : ℕ → ℝ) :
      (∑ r ∈ D, ((r.totient : ℝ) * y r) * L M v r) = v 1 / W := by
    rw [← dual v, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro r hr
    rw [hyφ hr]
    ring
  change IsLeast {q : ℝ | ∃ v : ℕ → ℝ, v 1 = 1 ∧
    q = ∑ h ∈ D, ∑ k ∈ D, (Nat.gcd h k : ℝ) * v h * v k} (1 / W)
  constructor
  · obtain ⟨v, hv⟩ := onto M y
    have hv1 : v 1 = 1 := by
      rw [← dual v, ← hy]
      exact Finset.sum_congr rfl fun r hr => by rw [hv r hr]
    refine ⟨v, hv1, ?_⟩
    rw [gram, ← yy]
    exact Finset.sum_congr rfl fun r hr => by rw [hv r hr]
  · rintro q ⟨v, hv, rfl⟩
    rw [gram]
    calc
      1 / W = 2 * (∑ r ∈ D, ((r.totient : ℝ) * y r) * L M v r) -
          ∑ r ∈ D, (r.totient : ℝ) * y r ^ 2 := by rw [cross, hv, yy]; ring
      _ ≤ _ := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_le_sum
        intro r hr
        nlinarith only [mul_nonneg (Nat.cast_nonneg (R := ℝ) r.totient)
          (sq_nonneg (L M v r - y r))]
```

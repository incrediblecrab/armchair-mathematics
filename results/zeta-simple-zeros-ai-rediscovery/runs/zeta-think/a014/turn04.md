```lean
private theorem selberg_mu_divisor_sum (q : ℕ) (hq : 0 < q) :
    (∑ a ∈ q.divisors, ArithmeticFunction.moebius a) =
      if q = 1 then (1 : ℤ) else 0 := by
  classical
  have oneq : (1 : ArithmeticFunction ℤ) q = if q = 1 then 1 else 0 := by
    first | rfl | simp [ArithmeticFunction.one_apply, eq_comm]
  refine Eq.trans ?_ oneq
  first
  | simpa only [ArithmeticFunction.mul_coe_zeta_apply] using
      congrArg (fun f : ArithmeticFunction ℤ => f q) ArithmeticFunction.moebius_mul_coe_zeta
  | simpa only [ArithmeticFunction.coe_zeta_mul_apply] using
      congrArg (fun f : ArithmeticFunction ℤ => f q) ArithmeticFunction.coe_zeta_mul_moebius
  | let Z : ArithmeticFunction ℤ := by
      first | exact ArithmeticFunction.zeta | exact ArithmeticFunction.zeta ℤ
    have conv : ArithmeticFunction.moebius * Z = 1 := by
      dsimp only [Z]
      first
      | exact ArithmeticFunction.moebius_mul_coe_zeta
      | exact ArithmeticFunction.moebius_mul_zeta
      | simpa only [mul_comm] using ArithmeticFunction.coe_zeta_mul_moebius
      | simp <;> done
      | exact?
      | rw [mul_comm]; exact?
    have evalZ (f : ArithmeticFunction ℤ) :
        (f * Z) q = ∑ a ∈ q.divisors, f a := by
      dsimp only [Z]
      first
      | exact ArithmeticFunction.mul_coe_zeta_apply f q
      | exact ArithmeticFunction.mul_zeta_apply f q
      | simpa only [mul_comm] using ArithmeticFunction.coe_zeta_mul_apply f q
      | simp <;> done
      | exact?
      | symm; exact?
      | rw [mul_comm]; exact?
      | rw [mul_comm]; symm; exact?
      | rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal]
        apply Finset.sum_congr rfl
        intro a ha
        have hd := (Nat.mem_divisors.mp ha).1
        have hn : q / a ≠ 0 :=
          (Nat.div_pos (Nat.le_of_dvd hq hd) (Nat.pos_of_dvd_of_pos hd hq)).ne'
        simp [ArithmeticFunction.zeta_apply, hn]
    exact (evalZ _).symm.trans (congrArg (fun f : ArithmeticFunction ℤ => f q) conv)

open scoped Classical in
private theorem selberg_packing_bound (M d : ℕ) (hd : 0 < d)
    (u : ℕ → ℝ) (hu : ∀ n, |u n| ≤ 1) :
    let S := (Finset.Icc 1 M).filter (fun n : ℕ => Squarefree n)
    let w : ℕ → ℝ := fun n => 1 / (n.totient : ℝ)
    |(d : ℝ) * (∑ n ∈ S.filter (fun n => d ∣ n), u n * w n) /
        (∑ n ∈ S, w n)| ≤ 1 := by
  classical
  let S := (Finset.Icc 1 M).filter (fun n : ℕ => Squarefree n)
  let w : ℕ → ℝ := fun n => 1 / (n.totient : ℝ)
  let B := S.filter (fun n => d ∣ n)
  change |(d : ℝ) * (∑ n ∈ B, u n * w n) / (∑ n ∈ S, w n)| ≤ 1
  let P := B ×ˢ d.divisors
  let f : ℕ × ℕ → ℕ := fun x => x.1 / x.2
  have data (x : ℕ × ℕ) (hx : x ∈ P) :
      f x ∈ S ∧ x.2 ∣ d ∧ d ∣ x.1 ∧ x.2 * f x = x.1 ∧ Nat.Coprime x.2 (f x) := by
    have hx' : x.1 ∈ B ∧ x.2 ∈ d.divisors := Finset.mem_product.mp hx
    have hn : x.1 ∈ S ∧ d ∣ x.1 := Finset.mem_filter.mp hx'.1
    have hs : x.1 ∈ Finset.Icc 1 M ∧ Squarefree x.1 := Finset.mem_filter.mp hn.1
    have hp : 0 < x.1 := (Finset.mem_Icc.mp hs.1).1
    have ha : x.2 ∣ d := (Nat.mem_divisors.mp hx'.2).1
    have hm : x.2 * f x = x.1 := Nat.mul_div_cancel' (dvd_trans ha hn.2)
    have hf : f x ∣ x.1 := ⟨x.2, hm.symm.trans (Nat.mul_comm _ _)⟩
    have hfp : 0 < f x := Nat.pos_of_dvd_of_pos hf hp
    have hc : Nat.Coprime x.2 (f x) := by
      let g := Nat.gcd x.2 (f x)
      have hg : g * g ∣ x.1 := by
        calc
          g * g ∣ x.2 * f x := Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
          _ = x.1 := hm
      have hg' : IsUnit g := hs.2 g (by simpa only [pow_two] using hg)
      change g = 1
      simpa using hg'
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hfp, ?_⟩, ?_⟩, ha, hn.2, hm, hc⟩
    · exact (Nat.le_of_dvd hp hf).trans (Finset.mem_Icc.mp hs.1).2
    · exact fun k hk => hs.2 k (dvd_trans hk hf)
  have hinj : Set.InjOn f (P : Set (ℕ × ℕ)) := by
    intro x hx y hy he
    obtain ⟨_, hxd, hdx, hmx, hcx⟩ := data x hx
    obtain ⟨_, hyd, hdy, hmy, hcy⟩ := data y hy
    have hab : x.2 ∣ y.2 := hcx.dvd_of_dvd_mul_right (by
      rw [he, hmy]
      exact dvd_trans hxd hdy)
    have hba : y.2 ∣ x.2 := hcy.dvd_of_dvd_mul_right (by
      rw [← he, hmx]
      exact dvd_trans hyd hdx)
    have h₂ := Nat.dvd_antisymm hab hba
    exact Prod.ext (by rw [← hmx, ← hmy, h₂, he]) h₂
  have hweight (x : ℕ × ℕ) (hx : x ∈ P) :
      (x.2.totient : ℝ) * w x.1 = w (f x) := by
    obtain ⟨hf, ha, _, hm, hc⟩ := data x hx
    have hap := Nat.pos_of_dvd_of_pos ha hd
    have hfp : 0 < f x := (Finset.mem_Icc.mp (Finset.mem_filter.mp hf).1).1
    have haφ : (0 : ℝ) < (x.2.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hap
    have hfφ : (0 : ℝ) < ((f x).totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hfp
    have hmφ : x.1.totient = x.2.totient * (f x).totient :=
      (congrArg Nat.totient hm.symm).trans (Nat.totient_mul hc)
    simp only [w, hmφ, Nat.cast_mul]
    field_simp [haφ.ne', hfφ.ne']
  have hsum : (∑ a ∈ d.divisors, (a.totient : ℝ)) = d := by
    exact_mod_cast Nat.sum_totient d
  have hw (n : ℕ) : 0 ≤ w n := by dsimp [w]; positivity
  have hW : 0 ≤ ∑ n ∈ S, w n := Finset.sum_nonneg fun n _ => hw n
  rw [abs_div, abs_of_nonneg hW]
  by_cases hz : (∑ n ∈ S, w n) = 0
  · simp [hz]
  apply (div_le_iff₀ (lt_of_le_of_ne hW (Ne.symm hz))).mpr
  rw [one_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  calc
    (d : ℝ) * |∑ n ∈ B, u n * w n| ≤ (d : ℝ) * ∑ n ∈ B, w n := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      calc
        |∑ n ∈ B, u n * w n| ≤ ∑ n ∈ B, |u n * w n| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ B, w n := by
          apply Finset.sum_le_sum
          intro n _
          rw [abs_mul, abs_of_nonneg (hw n)]
          simpa using mul_le_mul_of_nonneg_right (hu n) (hw n)
    _ = ∑ n ∈ B, ∑ a ∈ d.divisors, (a.totient : ℝ) * w n := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      rw [← Finset.sum_mul, hsum]
    _ = ∑ x ∈ P, (x.2.totient : ℝ) * w x.1 := by dsimp only [P]; rw [Finset.sum_product]
    _ = ∑ x ∈ P, w (f x) := Finset.sum_congr rfl hweight
    _ = ∑ n ∈ P.image f, w n := by
      rw [Finset.sum_image (fun x hx y hy he => hinj hx hy he)]
    _ ≤ ∑ n ∈ S, w n := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro n hn
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
        exact (data x hx).1
      · exact fun n _ _ => hw n

private theorem selberg_invert_rows (M : ℕ) (m v : ℕ → ℝ)
    (hm : ∀ q : ℕ, 0 < q →
      (∑ a ∈ q.divisors, m a) = if q = 1 then 1 else 0)
    {r : ℕ} (hr : r ∈ Finset.Icc 1 M) :
    (∑ d ∈ (Finset.Icc 1 M).filter (fun d => r ∣ d),
      ∑ n ∈ (Finset.Icc 1 M).filter (fun n => d ∣ n), m (n / d) * v n) = v r := by
  classical
  let I := Finset.Icc 1 M
  have hrI : r ∈ I := hr
  have hrpos : 0 < r := (Finset.mem_Icc.mp hr).1
  have kernel (n : ℕ) (hn : n ∈ I) :
      (∑ d ∈ I.filter (fun d => r ∣ d ∧ d ∣ n), m (n / d)) =
        if n = r then 1 else 0 := by
    have hnpos : 0 < n := (Finset.mem_Icc.mp hn).1
    let D := I.filter (fun d => r ∣ d ∧ d ∣ n)
    let f : ℕ → ℕ := fun d => n / d
    have hfact {d : ℕ} (hd : d ∣ n) : d * f d = n := Nat.mul_div_cancel' hd
    have hfpos {d : ℕ} (hd : d ∣ n) : 0 < f d :=
      Nat.div_pos (Nat.le_of_dvd hnpos hd) (Nat.pos_of_dvd_of_pos hd hnpos)
    by_cases hrn : r ∣ n
    · obtain ⟨q, hnq⟩ := hrn
      have hqpos : 0 < q := by
        by_contra h
        have hz : q = 0 := by omega
        simp [hz] at hnq
        omega
      have hinj : Set.InjOn f (D : Set ℕ) := by
        intro a ha b hb he
        have ha' : a ∣ n := (Finset.mem_filter.mp ha).2.2
        have hb' : b ∣ n := (Finset.mem_filter.mp hb).2.2
        apply Nat.eq_of_mul_eq_mul_right (hfpos ha')
        calc
          a * f a = n := hfact ha'
          _ = b * f a := by rw [he]; exact (hfact hb').symm
      have himage : D.image f = q.divisors := by
        ext k
        constructor
        · intro hk
          obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hk
          obtain ⟨hrd, hdn⟩ := (Finset.mem_filter.mp hd).2
          obtain ⟨a, ha⟩ := hrd
          refine Nat.mem_divisors.mpr ⟨⟨a, ?_⟩, hqpos.ne'⟩
          apply Nat.eq_of_mul_eq_mul_left hrpos
          calc
            r * q = d * f d := hnq.symm.trans (hfact hdn).symm
            _ = r * (f d * a) := by rw [ha]; ring
        · intro hk
          obtain ⟨a, ha⟩ := (Nat.mem_divisors.mp hk).1
          have hN : n = (r * a) * k := by rw [hnq, ha]; ring
          have hd : r * a ∣ n := ⟨k, hN⟩
          have hp : 0 < r * a := Nat.pos_of_dvd_of_pos hd hnpos
          refine Finset.mem_image.mpr ⟨r * a, Finset.mem_filter.mpr ⟨?_, ⟨⟨a, rfl⟩, hd⟩⟩, ?_⟩
          · exact Finset.mem_Icc.mpr
              ⟨hp, (Nat.le_of_dvd hnpos hd).trans (Finset.mem_Icc.mp hn).2⟩
          · apply Nat.eq_of_mul_eq_mul_left hp
            exact (hfact hd).trans hN
      have hq1 : q = 1 ↔ n = r := by
        constructor
        · intro h
          simpa [h] using hnq
        · intro h
          apply Nat.eq_of_mul_eq_mul_left hrpos
          simpa only [mul_one] using hnq.symm.trans h
      calc
        (∑ d ∈ D, m (n / d)) = ∑ k ∈ D.image f, m k := by
          rw [Finset.sum_image (fun x hx y hy he => hinj hx hy he)]
        _ = ∑ k ∈ q.divisors, m k := by rw [himage]
        _ = _ := by simpa only [hq1] using hm q hqpos
    · have hne : n ≠ r := by rintro rfl; exact hrn dvd_rfl
      rw [if_neg hne]
      apply Finset.sum_eq_zero
      intro d hd
      obtain ⟨hrd, hdn⟩ := (Finset.mem_filter.mp hd).2
      exact (hrn (dvd_trans hrd hdn)).elim
  change (∑ d ∈ I.filter (fun d => r ∣ d),
    ∑ n ∈ I.filter (fun n => d ∣ n), m (n / d) * v n) = v r
  calc
    _ = ∑ d ∈ I, ∑ n ∈ I, if r ∣ d ∧ d ∣ n then m (n / d) * v n else 0 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d _
      by_cases h : r ∣ d <;> simp [h, Finset.sum_filter]
    _ = ∑ n ∈ I, ∑ d ∈ I, if r ∣ d ∧ d ∣ n then m (n / d) * v n else 0 :=
      Finset.sum_comm
    _ = ∑ n ∈ I, (if n = r then (1 : ℝ) else 0) * v n := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [← kernel n hn, Finset.sum_mul, Finset.sum_filter]
    _ = (if r = r then (1 : ℝ) else 0) * v r := by
      apply Finset.sum_eq_single r
      · intro b _ hbr
        simp [hbr]
      · intro h
        exact (h hrI).elim
    _ = v r := by simp

open scoped Classical in
theorem selberg_bounded_gcd_diagonal_witness (M : ℕ) (hM : 1 ≤ M) :
    let I := Finset.Icc 1 M
    let S := I.filter (fun n : ℕ => Squarefree n)
    let W := ∑ n ∈ S, 1 / (n.totient : ℝ)
    ∃ b : ℕ → ℝ, b 1 = 1 ∧ (∀ d : ℕ, |b d| ≤ 1) ∧
      (∑ h ∈ I, ∑ k ∈ I, (Nat.gcd h k : ℝ) * (b h / h) * (b k / k)) = 1 / W := by
  classical
  let I := Finset.Icc 1 M
  let S := I.filter (fun n : ℕ => Squarefree n)
  let w : ℕ → ℝ := fun n => 1 / (n.totient : ℝ)
  let W := ∑ n ∈ S, w n
  let m : ℕ → ℝ := fun n => (ArithmeticFunction.moebius n : ℤ)
  let v : ℕ → ℝ := fun n => if Squarefree n then m n * w n else 0
  let c : ℕ → ℝ := fun d => ∑ n ∈ I.filter (fun n => d ∣ n), m (n / d) * v n
  let b : ℕ → ℝ := fun d => (d : ℝ) * c d / W
  have h1S : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hM⟩, by simp⟩
  have hw (n : ℕ) : 0 ≤ w n := by dsimp [w]; positivity
  have hW : W ≠ 0 := by
    have h : w 1 ≤ W := Finset.single_le_sum (fun n _ => hw n) h1S
    have hw1 : w 1 = 1 := by simp [w]
    rw [hw1] at h
    linarith
  have hmabs (n : ℕ) : |m n| = if Squarefree n then 1 else 0 := by
    by_cases hs : Squarefree n <;> simp [m, ArithmeticFunction.moebius, hs, abs_pow]
  have hmle (n : ℕ) : |m n| ≤ 1 := by rw [hmabs]; split <;> norm_num
  have hmsq (n : ℕ) (hs : Squarefree n) : m n ^ 2 = 1 := by
    rw [← sq_abs, hmabs, if_pos hs]
    norm_num
  have hm (q : ℕ) (hq : 0 < q) :
      (∑ a ∈ q.divisors, m a) = if q = 1 then 1 else 0 := by
    have hi := selberg_mu_divisor_sum q hq
    dsimp only [m]
    by_cases he : q = 1 <;> simp only [he, if_true, if_false] at hi ⊢ <;> exact_mod_cast hi
  have hc (d : ℕ) :
      c d = ∑ n ∈ S.filter (fun n => d ∣ n), (m (n/d) * m n) * w n := by
    dsimp only [c, S, v]
    simp only [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hs : Squarefree n <;> by_cases hd : d ∣ n <;> simp [hs, hd, mul_assoc]
  have hc1 : c 1 = W := by
    rw [hc]
    have hF : S.filter (fun n => 1 ∣ n) = S := by simp
    rw [hF]
    apply Finset.sum_congr rfl
    intro n hn
    rw [Nat.div_one, ← pow_two, hmsq n (Finset.mem_filter.mp hn).2, one_mul]
  refine ⟨b, by simp [b, hc1, hW], ?_, ?_⟩
  · intro d
    by_cases hd : d = 0
    · simp [hd, b]
    have hu (n : ℕ) : |m (n/d) * m n| ≤ 1 := by
      rw [abs_mul]
      simpa using mul_le_mul (hmle (n/d)) (hmle n) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    change |(d : ℝ) * c d / W| ≤ 1
    rw [hc]
    exact selberg_packing_bound M d (Nat.pos_of_ne_zero hd) _ hu
  · let x : ℕ → ℝ := fun d => b d / d
    let A : ℕ → ℕ → ℝ := fun r d => if r ∣ d then x d else 0
    have row (r : ℕ) (hr : r ∈ I) : (∑ d ∈ I, A r d) = v r / W := by
      calc
        _ = ∑ d ∈ I.filter (fun d => r ∣ d), x d := by rw [Finset.sum_filter]
        _ = (∑ d ∈ I.filter (fun d => r ∣ d), c d) / W := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro d hd
          have hp : 0 < d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
          have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
          dsimp only [x, b]
          field_simp [hd', hW]
        _ = v r / W := congrArg (fun t : ℝ => t / W) (selberg_invert_rows M m v hm hr)
    have entry (h k : ℕ) (hh : h ∈ I) :
        (Nat.gcd h k : ℝ) * x h * x k = ∑ r ∈ I, (r.totient : ℝ) * A r h * A r k := by
      have hp : 0 < h := (Finset.mem_Icc.mp hh).1
      have hgp : 0 < Nat.gcd h k := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left h k) hp
      have hdiv : I.filter (fun r => r ∣ h ∧ r ∣ k) = (Nat.gcd h k).divisors := by
        ext r
        constructor
        · intro hr
          obtain ⟨hrh, hrk⟩ := (Finset.mem_filter.mp hr).2
          exact Nat.mem_divisors.mpr ⟨Nat.dvd_gcd hrh hrk, hgp.ne'⟩
        · intro hr
          have hg := (Nat.mem_divisors.mp hr).1
          have hrh := dvd_trans hg (Nat.gcd_dvd_left h k)
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hrh hp,
            (Nat.le_of_dvd hp hrh).trans (Finset.mem_Icc.mp hh).2⟩,
            hrh, dvd_trans hg (Nat.gcd_dvd_right h k)⟩
      have hg : (∑ r ∈ (Nat.gcd h k).divisors, (r.totient : ℝ)) = Nat.gcd h k := by
        exact_mod_cast Nat.sum_totient (Nat.gcd h k)
      calc
        _ = (∑ r ∈ I.filter (fun r => r ∣ h ∧ r ∣ k), (r.totient : ℝ)) * x h * x k := by
          rw [hdiv, hg]
        _ = _ := by
          rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro r _
          by_cases h₁ : r ∣ h <;> by_cases h₂ : r ∣ k <;> simp [A, h₁, h₂]
    have energy (r : ℕ) (hr : r ∈ I) : (r.totient : ℝ) * (v r / W)^2 =
        if Squarefree r then w r / W^2 else 0 := by
      by_cases hs : Squarefree r
      · have hp : 0 < r := (Finset.mem_Icc.mp hr).1
        have hf : (r.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hp).ne'
        simp only [v, hs, if_true, div_pow, mul_pow, hmsq r hs, one_mul, w]
        field_simp [hf, hW] <;> ring
      · simp [v, hs]
    change (∑ h ∈ I, ∑ k ∈ I, (Nat.gcd h k : ℝ) * x h * x k) = 1 / W
    calc
      _ = ∑ h ∈ I, ∑ k ∈ I, ∑ r ∈ I, (r.totient : ℝ) * A r h * A r k := by
        apply Finset.sum_congr rfl
        intro h hh
        exact Finset.sum_congr rfl (fun k _ => entry h k hh)
      _ = ∑ h ∈ I, ∑ r ∈ I, ∑ k ∈ I, (r.totient : ℝ) * A r h * A r k :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ r ∈ I, ∑ h ∈ I, ∑ k ∈ I, (r.totient : ℝ) * A r h * A r k := Finset.sum_comm
      _ = ∑ r ∈ I, (r.totient : ℝ) * (∑ d ∈ I, A r d)^2 := by
        apply Finset.sum_congr rfl
        intro r _
        calc
          _ = ∑ h ∈ I, ((r.totient : ℝ) * A r h) * ∑ k ∈ I, A r k := by
            simp only [Finset.mul_sum]
          _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum, pow_two, mul_assoc]
      _ = ∑ r ∈ I, if Squarefree r then w r / W^2 else 0 := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [row r hr, energy r hr]
      _ = ∑ r ∈ S, w r / W^2 := by
        change _ = ∑ r ∈ I.filter (fun r : ℕ => Squarefree r), w r / W^2
        conv_rhs => rw [Finset.sum_filter]
      _ = W / W^2 := by
        change _ = (∑ r ∈ S, w r) / W^2
        rw [Finset.sum_div]
      _ = 1 / W := by field_simp [hW] <;> ring
```

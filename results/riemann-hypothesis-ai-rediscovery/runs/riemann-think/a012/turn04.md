```lean
open scoped BigOperators

theorem hyperbola_small_quotients_centered (a : ℕ → ℝ) (N U : ℕ) :
    let v := N / (U + 1)
    |(∑ d ∈ Finset.Icc (v + 1) N, ∑ k ∈ Finset.Icc 1 (N / d), a k) +
        ((v : ℝ) + 1 / 2) * (∑ k ∈ Finset.Icc 1 U, a k) -
        (N : ℝ) * (∑ k ∈ Finset.Icc 1 U, a k / (k : ℝ))| ≤
      (∑ k ∈ Finset.Icc 1 U, |a k|) / 2 := by
  classical
  let v := N / (U + 1)
  let D := Finset.Icc (v + 1) N
  let K := Finset.Icc 1 U
  let q (k : ℕ) : ℝ := (N / k : ℕ)
  change |(∑ d ∈ D, ∑ k ∈ Finset.Icc 1 (N / d), a k) +
      ((v : ℝ) + 1 / 2) * (∑ k ∈ K, a k) -
      (N : ℝ) * (∑ k ∈ K, a k / (k : ℝ))| ≤ (∑ k ∈ K, |a k|) / 2

  have swap {d k : ℕ} (hd : 0 < d) (hk : 0 < k) :
      k ≤ N / d ↔ d ≤ N / k := by
    simp only [Nat.le_div_iff_mul_le hd, Nat.le_div_iff_mul_le hk, Nat.mul_comm k d]

  have row (d : ℕ) (hd : d ∈ D) :
      (∑ k ∈ Finset.Icc 1 (N / d), a k) =
        ∑ k ∈ K, if k ≤ N / d then a k else 0 := by
    have hvd : v + 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hU : N / d ≤ U := by
      by_contra! h
      have hh := (swap (by omega : 0 < d) (Nat.succ_pos U)).mp
        (show U + 1 ≤ N / d by omega)
      change d ≤ v at hh
      omega
    have he : K.filter (fun k => k ≤ N / d) = Finset.Icc 1 (N / d) := by
      ext k
      simp only [K, Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [← he, Finset.sum_filter]

  have col (k : ℕ) (hk : k ∈ K) :
      (∑ d ∈ D, if k ≤ N / d then a k else 0) = (q k - (v : ℝ)) * a k := by
    obtain ⟨hk₁, hkU⟩ := Finset.mem_Icc.mp hk
    have hk₀ : 0 < k := by omega
    have hvk : v ≤ N / k := by
      have hb : v * (U + 1) ≤ N := Nat.div_mul_le_self N (U + 1)
      apply (Nat.le_div_iff_mul_le hk₀).2
      simpa only [Nat.mul_comm k v] using
        (Nat.mul_le_mul_left v (show k ≤ U + 1 by omega)).trans hb
    have he : D.filter (fun d => k ≤ N / d) = Finset.Icc (v + 1) (N / k) := by
      ext d
      simp only [D, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hd, _⟩, h⟩
        exact ⟨hd, (swap (by omega) hk₀).mp h⟩
      · rintro ⟨hd, h⟩
        exact ⟨⟨hd, h.trans (Nat.div_le_self N k)⟩, (swap (by omega) hk₀).mpr h⟩
    have hc : (Finset.Icc (v + 1) (N / k)).card = N / k - v := by
      rw [Nat.card_Icc]
      omega
    calc
      _ = ∑ d ∈ D.filter (fun d => k ≤ N / d), a k := by rw [Finset.sum_filter]
      _ = _ := by
        rw [he, Finset.sum_const, hc, nsmul_eq_mul, Nat.cast_sub hvk]

  have hsum : (∑ d ∈ D, ∑ k ∈ Finset.Icc 1 (N / d), a k) =
      ∑ k ∈ K, (q k - (v : ℝ)) * a k := calc
    _ = ∑ d ∈ D, ∑ k ∈ K, if k ≤ N / d then a k else 0 :=
      Finset.sum_congr rfl row
    _ = ∑ k ∈ K, ∑ d ∈ D, if k ≤ N / d then a k else 0 := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl col

  have hround (k : ℕ) (hk : k ∈ K) :
      |q k + 1 / 2 - (N : ℝ) / (k : ℝ)| ≤ 1 / 2 := by
    have hk₀ : 0 < k := (Finset.mem_Icc.mp hk).1
    have hkR : 0 < (k : ℝ) := by exact_mod_cast hk₀
    have hl : q k * (k : ℝ) ≤ (N : ℝ) := by
      dsimp only [q]
      exact_mod_cast Nat.div_mul_le_self N k
    have hu : N < (N / k + 1) * k := by
      by_contra! hn
      have hh : N / k + 1 ≤ N / k := (Nat.le_div_iff_mul_le hk₀).2 hn
      omega
    have hu' : (N : ℝ) < (q k + 1) * (k : ℝ) := by
      dsimp only [q]
      exact_mod_cast hu
    exact abs_le.mpr ⟨by linarith only [(div_lt_iff₀ hkR).2 hu'],
      by linarith only [(le_div_iff₀ hkR).2 hl]⟩

  -- Combine the signed main terms before estimating the centered rounding errors.
  have hid :
      (∑ d ∈ D, ∑ k ∈ Finset.Icc 1 (N / d), a k) +
        ((v : ℝ) + 1 / 2) * (∑ k ∈ K, a k) -
        (N : ℝ) * (∑ k ∈ K, a k / (k : ℝ)) =
      ∑ k ∈ K, (q k + 1 / 2 - (N : ℝ) / (k : ℝ)) * a k := by
    rw [hsum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  rw [hid]
  calc
    _ ≤ ∑ k ∈ K, |(q k + 1 / 2 - (N : ℝ) / (k : ℝ)) * a k| := by
      simpa only [Real.norm_eq_abs] using
        norm_sum_le K (fun k => (q k + 1 / 2 - (N : ℝ) / (k : ℝ)) * a k)
    _ ≤ ∑ k ∈ K, (1 / 2 : ℝ) * |a k| := by
      apply Finset.sum_le_sum
      intro k hk
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hround k hk) (abs_nonneg _)
    _ = _ := by rw [← Finset.mul_sum]; ring
```

```lean
theorem pulse_cutoff_two_slab_budget {K B n W δ : ℝ}
    (hK : 0 < K) (hn : 1 ≤ n)
    (htrial : 4608 * K * B^2 ≤ n)
    (hcut : 128 * K * (9 * B^2 + 81 * B^4) ≤ n)
    (hW : |W - 17 / (128 * K)| ≤ 18 * B^2 / n^6)
    (hδ : δ ≤ 4 * (9 * B^2 / n + 81 * B^4 / n^12)) :
    ⌈(8 * K * W)^5⌉₊ = 2 ∧
      8 * K * 2 ^ ⌈(8 * K * W)^5⌉₊ * δ ≤ 1 := by
  have hn' : 0 < n := by linarith
  have shrink (a : ℝ) (ha : 0 ≤ a) (j : ℕ) (hj : 1 ≤ j) :
      a / n^j ≤ a / n := by
    apply div_le_div_of_nonneg_left ha hn'
    simpa only [pow_one] using pow_le_pow_right₀ hn hj
  have herr : 18 * B^2 / n^6 ≤ 1 / (256 * K) := calc
    _ ≤ 18 * B^2 / n := shrink _ (by positivity) 6 (by decide)
    _ ≤ _ := (div_le_div_iff₀ hn' (by positivity)).2 (by nlinarith only [htrial])
  have hs := (le_div_iff₀ (by positivity : 0 < 256 * K)).mp (hW.trans herr)
  have heq : (W - 17 / (128 * K)) * (256 * K) = 256 * K * W - 34 := by
    field_simp [ne_of_gt hK] <;> ring
  have hh : |256 * K * W - 34| ≤ 1 := by
    rw [← heq, abs_mul, abs_of_pos (by positivity : 0 < 256 * K)]
    exact hs
  obtain ⟨hl, hu⟩ := abs_le.mp hh
  have hlo : (33 / 32 : ℝ) ≤ 8 * K * W := by linarith only [hl]
  have hhi : 8 * K * W ≤ (35 / 32 : ℝ) := by linarith only [hu]
  have hpowlo : 1 < (8 * K * W)^5 :=
    lt_of_lt_of_le (by norm_num : (1 : ℝ) < (33 / 32 : ℝ)^5)
      (pow_le_pow_left₀ (by norm_num) hlo 5)
  have hpowhi : (8 * K * W)^5 ≤ 2 :=
    (pow_le_pow_left₀ (by linarith only [hlo]) hhi 5).trans (by norm_num)
  have hceil : ⌈(8 * K * W)^5⌉₊ = 2 := by
    have hu' : ⌈(8 * K * W)^5⌉₊ ≤ 2 := Nat.ceil_le.mpr (by simpa using hpowhi)
    have hl' : ¬ ⌈(8 * K * W)^5⌉₊ ≤ 1 := by
      intro h
      have h' := Nat.ceil_le.mp h
      norm_num at h'
      linarith only [hpowlo, h']
    omega
  have hr := shrink (81 * B^4) (by positivity) 12 (by decide)
  have hd : δ ≤ 4 * (9 * B^2 + 81 * B^4) / n := calc
    _ ≤ _ := hδ
    _ ≤ 4 * (9 * B^2 / n + 81 * B^4 / n) := by linarith only [hr]
    _ = _ := by ring
  have hlast : δ ≤ 1 / (32 * K) :=
    hd.trans ((div_le_div_iff₀ hn' (by positivity)).2 (by nlinarith only [hcut]))
  refine ⟨hceil, ?_⟩
  calc
    8 * K * 2 ^ ⌈(8 * K * W)^5⌉₊ * δ = δ * (32 * K) := by rw [hceil]; ring
    _ ≤ 1 := (le_div_iff₀ (by positivity)).mp hlast
```

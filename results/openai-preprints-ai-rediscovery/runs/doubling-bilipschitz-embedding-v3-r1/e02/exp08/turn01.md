```lean
theorem parallelDisk_pack {S : Set RealL2} {b : ℕ}
    (hd : DoublingAtMost S b) (δ : ℝ) (n : ℕ) :
    ∀ (r : ℝ), 0 < r → 2 * r ≤ (2 : ℝ) ^ n * δ →
    ∀ (x : S) (A : Finset S),
      (∀ u ∈ A, dist u x < r) →
      (∀ u ∈ A, ∀ v ∈ A, u ≠ v → δ ≤ dist u v) →
      A.card ≤ b ^ n := by
  classical
  induction n with
  | zero =>
    intro r hr hs x A hball hsep
    simp only [pow_zero, one_mul] at hs
    rw [pow_zero]
    apply Finset.card_le_one.mpr
    intro u hu v hv
    by_contra hne
    have ht := dist_triangle u x v
    rw [dist_comm x v] at ht
    linarith [hsep u hu v hv hne, hball u hu, hball v hv]
  | succ n ih =>
    intro r hr hs x A hball hsep
    obtain ⟨C, hcard, hcover⟩ := hd x r hr
    let F (c : S) := A.filter (fun u => dist u c < r / 2)
    have hsub : A ⊆ C.biUnion F := by
      intro u hu
      obtain ⟨c, hc, huc⟩ := hcover u (hball u hu)
      exact Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_filter.mpr ⟨hu, huc⟩⟩
    have hs' : 2 * (r / 2) ≤ (2 : ℝ) ^ n * δ := by
      rw [pow_succ] at hs
      nlinarith only [hs]
    have hF (c : S) : (F c).card ≤ b ^ n := by
      apply ih (r / 2) (by linarith) hs' c (F c)
      · intro u hu
        exact (Finset.mem_filter.mp hu).2
      · intro u hu v hv hne
        exact hsep u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 hne
    calc
      A.card ≤ (C.biUnion F).card := Finset.card_le_card hsub
      _ ≤ ∑ c ∈ C, (F c).card := by apply Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ C, b ^ n := Finset.sum_le_sum fun c _ => hF c
      _ = C.card * b ^ n := by simp
      _ ≤ b * b ^ n := Nat.mul_le_mul_right _ hcard
      _ = b ^ (n + 1) := by rw [pow_succ, mul_comm]

theorem parallelDisk_smallMass (b q N : ℕ) (hb : 2 * b ≤ 2 ^ q)
    (r : ℝ) (hr : 0 ≤ r) :
    (∑ i ∈ Finset.range N,
      (b : ℝ) ^ (i + 2) * (r / (2 : ℝ) ^ (i + 1)) ^ q) ≤
      (b : ℝ) * r ^ q := by
  have hb' : (2 : ℝ) * b ≤ (2 : ℝ) ^ q := by exact_mod_cast hb
  have hratio : (b : ℝ) / (2 : ℝ) ^ q ≤ 1 / 2 :=
    (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ q)).2 (by linarith)
  have heq (j : ℕ) :
      (b : ℝ) ^ (j + 1) * (r / (2 : ℝ) ^ j) ^ q =
        ((b : ℝ) * r ^ q) * ((b : ℝ) / (2 : ℝ) ^ q) ^ j := by
    rw [pow_succ, div_pow, div_pow, ← pow_mul, ← pow_mul, Nat.mul_comm j q]
    ring
  have hg (n : ℕ) :
      (∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (i + 1)) + (1 / 2 : ℝ) ^ n = 1 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith [pow_succ (1 / 2 : ℝ) n]
  have hm : 0 ≤ (b : ℝ) * r ^ q := by positivity
  calc
    _ ≤ ∑ i ∈ Finset.range N, ((b : ℝ) * r ^ q) * (1 / 2 : ℝ) ^ (i + 1) := by
      apply Finset.sum_le_sum
      intro i _
      rw [heq (i + 1)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hratio (i + 1)) hm
    _ = ((b : ℝ) * r ^ q) * (∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ (i + 1)) := by
      rw [Finset.mul_sum]
    _ ≤ (b : ℝ) * r ^ q := by
      have hle : (∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ (i + 1)) ≤ 1 := by
        linarith [hg N, show 0 ≤ (1 / 2 : ℝ) ^ N by positivity]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hle hm
```

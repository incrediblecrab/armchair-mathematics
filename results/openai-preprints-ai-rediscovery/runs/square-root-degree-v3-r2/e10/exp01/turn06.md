```lean
private noncomputable def pairH : ℕ → ℝ
  | 0 => 0
  | n+1 => pairH n + ((n+1 : ℕ) : ℝ)⁻¹

private theorem pairH_nonneg (n : ℕ) : 0 ≤ pairH n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 0 ≤ pairH n + ((n+1 : ℕ) : ℝ)⁻¹
    positivity

theorem pair_harmonic_descent
    (G : ℕ → Type*) (B : ∀ {n}, G n → ℝ) (d : ∀ {n}, G n → ℕ)
    (child : ∀ {n}, G (n+1) → Fin (n+1) → Bool → G n)
    (K : ℝ) (hK : 0 ≤ K) (hbase : ∀ g : G 0, B g ≤ 0)
    (hdeg : ∀ {n} (g : G (n+1)) i b, d (child g i b) ≤ d g)
    (hdrop : ∀ {n} (g : G (n+1)),
      (∑ i, (B g - (B (child g i false) + B (child g i true))/2)) ≤ K * d g)
    {n : ℕ} (g : G n) :
    B g ≤ K * d g * pairH n := by
  induction n with
  | zero => simpa [pairH] using hbase g
  | succ n ih =>
    let U := K * d g * pairH n
    have hu (i : Fin (n+1)) (b : Bool) : B (child g i b) ≤ U := by
      apply (ih (child g i b)).trans
      apply mul_le_mul_of_nonneg_right _ (pairH_nonneg n)
      apply mul_le_mul_of_nonneg_left _ hK
      exact_mod_cast hdeg g i b
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin (n+1)) _ =>
      show B g - U ≤ B g - (B (child g i false) + B (child g i true))/2 by
        linarith only [hu i false, hu i true])
    have hs := hh.trans (hdrop g)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    have hp : (0 : ℝ) < ((n+1 : ℕ) : ℝ) := by positivity
    have ht := (le_div_iff₀ hp).mpr (by simpa only [mul_comm] using hs :
      (B g - U) * ((n+1 : ℕ) : ℝ) ≤ K * d g)
    change B g ≤ K * d g * (pairH n + ((n+1 : ℕ) : ℝ)⁻¹)
    rw [mul_add, ← div_eq_mul_inv]
    change B g ≤ U + _
    linarith only [ht]

private theorem pairH_tail (a b : ℕ) :
    pairH (a+b) ≤ pairH a + (b : ℝ) / ((a+1 : ℕ) : ℝ) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hp : (0 : ℝ) < ((a+1 : ℕ) : ℝ) := by positivity
    have hle : ((a+1 : ℕ) : ℝ) ≤ ((a+b+1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : a+1 ≤ a+b+1)
    have hrec : ((a+b+1 : ℕ) : ℝ)⁻¹ ≤ ((a+1 : ℕ) : ℝ)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le hp hle
    change pairH (a+b) + ((a+b+1 : ℕ) : ℝ)⁻¹ ≤
      pairH a + (↑(b+1) : ℝ) / ((a+1 : ℕ) : ℝ)
    calc
      _ ≤ (pairH a + (b : ℝ) / ((a+1 : ℕ) : ℝ)) + ((a+1 : ℕ) : ℝ)⁻¹ :=
        add_le_add ih hrec
      _ = _ := by simp only [Nat.cast_add, Nat.cast_one, add_div, one_div, add_assoc]

theorem pairH_iterate (n r : ℕ) (hn : 1 ≤ n) :
    pairH (n^r) ≤ 1 + (r : ℝ) * (n-1 : ℕ) := by
  induction r with
  | zero => norm_num [pairH]
  | succ r ih =>
    have he : n^(r+1) = n^r + n^r * (n-1) := by
      calc
        _ = n^r * n := pow_succ n r
        _ = n^r * (1+(n-1)) := congrArg (n^r * ·) (by omega)
        _ = _ := by rw [Nat.mul_add, Nat.mul_one]
    rw [he]
    have ht := pairH_tail (n^r) (n^r*(n-1))
    have hb : ((n^r*(n-1) : ℕ) : ℝ) / ((n^r+1 : ℕ) : ℝ) ≤ (n-1 : ℕ) := by
      apply (div_le_iff₀ (by positivity)).mpr
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul]
      nlinarith only [Nat.cast_nonneg (n-1) (α := ℝ)]
    rw [Nat.cast_succ]
    nlinarith only [ht, hb, ih]
```

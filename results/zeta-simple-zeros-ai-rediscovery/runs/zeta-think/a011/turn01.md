```lean
/-- Use the mass transport with `F = 1` at every cutoff. With `x i = log (i+1)`
and `P k i` the coprime prime row, a uniform row error `δ` controls the entire
affine-square diagonal, including its second-moment main term `x n ^ 2 / 3`. -/
theorem affine_diagonal_of_prefix_transport
    (n : ℕ) (w x : ℕ → ℝ) (P : ℕ → ℕ → ℝ) (δ g a b : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hx : Monotone x) (hx0 : x 0 = 0)
    (hδ : 0 ≤ δ) (hg : 0 ≤ g) (hgap : ∀ k < n, x (k+1) - x k ≤ g)
    (htransport : ∀ k ≤ n,
      (∑ i ∈ Finset.range (k+1), w i * x i) =
        ∑ i ∈ Finset.range (k+1), w i * P k i)
    (hrow : ∀ k ≤ n, ∀ i ≤ k, |P k i - (x k - x i)| ≤ δ) :
    |(∑ i ∈ Finset.range (n+1), w i * (a + b * (x i - P n i))^2) -
      (a^2 + b^2 * (x n)^2 / 3) * (∑ i ∈ Finset.range (n+1), w i)| ≤
      b^2 * ((16*δ + 4*g)/3 * x n + δ^2) * (∑ i ∈ Finset.range (n+1), w i) := by
  classical
  let W (k : ℕ) := ∑ i ∈ Finset.range (k+1), w i
  let A (k : ℕ) := ∑ i ∈ Finset.range (k+1), w i * x i
  let B (k : ℕ) := ∑ i ∈ Finset.range (k+1), w i * (x i)^2
  let D (k : ℕ) := 2 * A k - x k * W k
  let R (k : ℕ) := 3 * B k - 4 * x k * A k + (x k)^2 * W k
  have hW (k : ℕ) : 0 ≤ W k := Finset.sum_nonneg fun i _ => hw i
  have hX (k : ℕ) : 0 ≤ x k := by simpa only [hx0] using hx (Nat.zero_le k)
  have ws (k : ℕ) : W (k+1) = W k + w (k+1) := Finset.sum_range_succ _ _
  have as' (k : ℕ) : A (k+1) = A k + w (k+1) * x (k+1) := Finset.sum_range_succ _ _
  have bs (k : ℕ) : B (k+1) = B k + w (k+1) * (x (k+1))^2 := Finset.sum_range_succ _ _
  have sum_bound (k : ℕ) (f : ℕ → ℝ) (c : ℝ) (hf : ∀ i ≤ k, |f i| ≤ c) :
      |∑ i ∈ Finset.range (k+1), w i * f i| ≤ c * W k := by
    calc
      _ ≤ ∑ i ∈ Finset.range (k+1), |w i * f i| := by
        simpa only [Real.norm_eq_abs] using
          (norm_sum_le (Finset.range (k+1)) (fun i => w i * f i))
      _ ≤ ∑ i ∈ Finset.range (k+1), w i * c := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul, abs_of_nonneg (hw i)]
        exact mul_le_mul_of_nonneg_left (hf i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) (hw i)
      _ = c * W k := by rw [← Finset.sum_mul, mul_comm c]
  have hD (k : ℕ) (hk : k ≤ n) : |D k| ≤ δ * W k := by
    have he : D k = ∑ i ∈ Finset.range (k+1), w i * (P k i - (x k - x i)) := by
      simp only [D, A, W, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← htransport k hk] <;> ring
    rw [he]
    exact sum_bound k _ δ (hrow k hk)
  -- A new atom at the right endpoint contributes exactly zero to `R`.
  have step (k : ℕ) : R (k+1) = R k + (x (k+1) - x k) *
      (-2 * D k + (x (k+1) - x k) * W k) := by
    simp only [R, D, ws, as', bs]
    ring
  have hR (k : ℕ) (hk : k ≤ n) : |R k| ≤ (2*δ+g) * x k * W k := by
    induction k with
    | zero => simp [R, B, A, W, hx0]
    | succ k ih =>
      have hkn : k < n := by omega
      let d := x (k+1) - x k
      have hd : 0 ≤ d := sub_nonneg.mpr (hx (Nat.le_succ k))
      have hdg : d ≤ g := hgap k hkn
      have hv : |-2 * D k + d * W k| ≤ (2*δ+g) * W k := by
        calc
          _ ≤ |-2 * D k| + |d * W k| := abs_add_le _ _
          _ = 2 * |D k| + d * W k := by
            norm_num [abs_mul, abs_of_nonneg hd, abs_of_nonneg (hW k)]
          _ ≤ _ := by
            nlinarith only [hD k hkn.le, mul_le_mul_of_nonneg_right hdg (hW k)]
      calc
        |R (k+1)| = |R k + d * (-2 * D k + d * W k)| := congrArg abs (step k)
        _ ≤ |R k| + |d * (-2 * D k + d * W k)| := abs_add_le _ _
        _ = |R k| + d * |-2 * D k + d * W k| := by rw [abs_mul d, abs_of_nonneg hd]
        _ ≤ (2*δ+g) * x k * W k + d * ((2*δ+g) * W k) :=
          add_le_add (ih hkn.le) (mul_le_mul_of_nonneg_left hv hd)
        _ = (2*δ+g) * x (k+1) * W k := by dsimp [d]; ring
        _ ≤ (2*δ+g) * x (k+1) * W (k+1) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) (hX (k+1)))
          rw [ws]
          linarith [hw (k+1)]
  let y (i : ℕ) := x i - P n i
  let z (i : ℕ) := 2*x i - x n
  let V (f : ℕ → ℝ) := ∑ i ∈ Finset.range (n+1), w i * (f i)^2
  have hV : |V y - V z| ≤ δ * (2*x n+δ) * W n := by
    have he : V y - V z = ∑ i ∈ Finset.range (n+1), w i * ((y i)^2 - (z i)^2) := by
      simp only [V, mul_sub, Finset.sum_sub_distrib]
    rw [he]
    apply sum_bound
    intro i hi
    have he' : y i - z i = -(P n i - (x n - x i)) := by dsimp [y, z]; ring
    have hp : |y i - z i| ≤ δ := by rw [he', abs_neg]; exact hrow n le_rfl i hi
    have hz : |z i| ≤ x n := by
      dsimp [z]
      exact abs_le.mpr ⟨by linarith [hX i], by linarith [hx hi]⟩
    have hp' := abs_le.mp hp
    have hz' := abs_le.mp hz
    have hs : |y i + z i| ≤ 2*x n+δ :=
      abs_le.mpr ⟨by linarith [hp'.1, hz'.1], by linarith [hp'.2, hz'.2]⟩
    rw [show (y i)^2 - (z i)^2 = (y i - z i) * (y i + z i) by ring, abs_mul]
    exact mul_le_mul hp hs (abs_nonneg _) hδ
  have hVz : V z - (x n)^2 / 3 * W n =
      (4/3) * R n + (2/3 * x n) * D n := by
    have he (i : ℕ) : w i * (z i)^2 = 4 * (w i * (x i)^2) -
        (4*x n) * (w i * x i) + (x n)^2 * w i := by dsimp [z]; ring
    simp only [V, he, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, R, D, B, A, W] <;> ring
  have hVy : |V y - (x n)^2 / 3 * W n| ≤ ((16*δ+4*g)/3 * x n + δ^2) * W n := by
    have hc : 0 ≤ (2/3 : ℝ) * x n := mul_nonneg (by norm_num) (hX n)
    calc
      _ = |(V y - V z) + ((4/3) * R n + (2/3 * x n) * D n)| := by
        rw [← hVz]
        congr 1 <;> ring
      _ ≤ |V y - V z| + (|(4/3) * R n| + |(2/3 * x n) * D n|) :=
        (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ = |V y - V z| + ((4/3) * |R n| + (2/3 * x n) * |D n|) := by
        rw [abs_mul (4/3 : ℝ), abs_mul ((2/3 : ℝ) * x n),
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4/3), abs_of_nonneg hc]
      _ ≤ δ * (2*x n+δ) * W n + ((4/3) * ((2*δ+g) * x n * W n) +
          (2/3 * x n) * (δ * W n)) :=
        add_le_add hV (add_le_add (mul_le_mul_of_nonneg_left (hR n le_rfl) (by norm_num))
          (mul_le_mul_of_nonneg_left (hD n le_rfl) hc))
      _ = _ := by ring
  have hy : (∑ i ∈ Finset.range (n+1), w i * y i) = 0 := by
    simp only [y, mul_sub, Finset.sum_sub_distrib, ← htransport n le_rfl, sub_self]
  have hsum : (∑ i ∈ Finset.range (n+1), w i * (a + b * y i)^2) =
      a^2 * W n + b^2 * V y := by
    have he (i : ℕ) : w i * (a + b * y i)^2 =
        a^2 * w i + (2*a*b) * (w i * y i) + b^2 * (w i * (y i)^2) := by ring
    simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, hy, mul_zero, add_zero, W, V]
  change |(∑ i ∈ Finset.range (n+1), w i * (a + b * y i)^2) -
    (a^2 + b^2 * (x n)^2 / 3) * W n| ≤ _
  rw [hsum, show a^2 * W n + b^2 * V y - (a^2 + b^2 * (x n)^2/3) * W n =
    b^2 * (V y - (x n)^2/3 * W n) by ring, abs_mul, abs_of_nonneg (sq_nonneg b)]
  calc
    _ ≤ b^2 * (((16*δ+4*g)/3 * x n + δ^2) * W n) :=
      mul_le_mul_of_nonneg_left hVy (sq_nonneg b)
    _ = _ := by change _ = b^2 * ((16*δ+4*g)/3 * x n + δ^2) * W n; ring
```

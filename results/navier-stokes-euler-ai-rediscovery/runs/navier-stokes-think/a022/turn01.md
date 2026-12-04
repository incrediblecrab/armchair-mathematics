```lean
open Filter
open scoped BigOperators Topology

/-- For the signed mild linearization `T = -L_w`, take `p j` to be the path
norm through slab `j`. Only the same-slab gain `q` must be small; the
history gain `M` need not be. The summed Neumann preconditioners converge
in operator norm to an exact right inverse. -/
theorem slabwise_neumann_right_inverse
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (T : X →L[ℝ] X) (p : ℕ → X → ℝ) (N : ℕ)
    {q M ρ : ℝ} (hq : 0 ≤ q) (hM : 0 ≤ M) (hqρ : q < ρ) (hρ : ρ < 1)
    (hp : ∀ j ≤ N, ∀ z : X, p j z ≤ ‖z‖)
    (hend : ∀ z : X, ‖z‖ ≤ p N z)
    (hbase : ∀ z : X, p 0 (T z) ≤ q * p 0 z)
    (hslab : ∀ j < N, ∀ z : X,
      p (j + 1) (T z) ≤ q * p (j + 1) z + M * p j z) :
    ∃ A : X →L[ℝ] X, (1 - T) * A = 1 ∧
      ∀ n : ℕ,
        ‖(1 : X →L[ℝ] X) - (1 - T) * (∑ j ∈ Finset.range n, T ^ j)‖ ≤
          (1 + M / (ρ - q)) ^ N * ρ ^ n ∧
        ‖A - (∑ j ∈ Finset.range n, T ^ j)‖ ≤
          (1 + M / (ρ - q)) ^ N * ρ ^ n * ‖A‖ := by
  let b : ℝ := 1 + M / (ρ - q)
  have hgap : 0 < ρ - q := sub_pos.mpr hqρ
  have hρ0 : 0 ≤ ρ := hq.trans hqρ.le
  have hb : 1 ≤ b := by
    dsimp [b]
    linarith [div_nonneg hM hgap.le]
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have hstep : q * b + M ≤ ρ * b := by
    have hid : (ρ - q) * b = (ρ - q) + M := by
      dsimp [b]
      field_simp [hgap.ne'] <;> ring
    nlinarith only [hid, hgap.le]
  have hbpow (j : ℕ) : 1 ≤ b ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        (1 : ℝ) = 1 * 1 := by norm_num
        _ ≤ b ^ j * b := mul_le_mul ih hb zero_le_one (pow_nonneg hb0 j)
        _ = b ^ (j + 1) := (pow_succ b j).symm
  have hiter (n : ℕ) : ∀ j ≤ N, ∀ z : X,
      p j ((T ^ n) z) ≤ b ^ j * ρ ^ n * ‖z‖ := by
    induction n with
    | zero =>
      intro j hj z
      rw [pow_zero T, pow_zero ρ, mul_one]
      change p j z ≤ b ^ j * ‖z‖
      exact (hp j hj z).trans (by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (hbpow j) (norm_nonneg z))
    | succ n ih =>
      intro j hj z
      rw [pow_succ' T n]
      change p j (T ((T ^ n) z)) ≤ b ^ j * ρ ^ (n + 1) * ‖z‖
      cases j with
      | zero =>
        calc
          _ ≤ q * p 0 ((T ^ n) z) := hbase _
          _ ≤ q * (b ^ 0 * ρ ^ n * ‖z‖) :=
            mul_le_mul_of_nonneg_left (ih 0 (Nat.zero_le N) z) hq
          _ ≤ ρ * (b ^ 0 * ρ ^ n * ‖z‖) :=
            mul_le_mul_of_nonneg_right hqρ.le (by positivity)
          _ = _ := by rw [pow_succ ρ n]; ring
      | succ j =>
        have hj' : j < N := by omega
        calc
          _ ≤ q * p (j + 1) ((T ^ n) z) + M * p j ((T ^ n) z) :=
            hslab j hj' _
          _ ≤ q * (b ^ (j + 1) * ρ ^ n * ‖z‖) +
                M * (b ^ j * ρ ^ n * ‖z‖) :=
            add_le_add (mul_le_mul_of_nonneg_left (ih _ hj z) hq)
              (mul_le_mul_of_nonneg_left (ih j hj'.le z) hM)
          _ = (q * b + M) * (b ^ j * ρ ^ n * ‖z‖) := by
            rw [pow_succ b j]; ring
          _ ≤ (ρ * b) * (b ^ j * ρ ^ n * ‖z‖) :=
            mul_le_mul_of_nonneg_right hstep (by positivity)
          _ = _ := by rw [pow_succ b j, pow_succ ρ n]; ring
  have hops (n : ℕ) : ‖T ^ n‖ ≤ b ^ N * ρ ^ n := by
    apply (T ^ n).opNorm_le_bound (by positivity)
    intro z
    exact (hend ((T ^ n) z)).trans (hiter n N le_rfl z)
  have hg : Summable (fun n : ℕ => b ^ N * ρ ^ n) :=
    (summable_geometric_of_lt_one hρ0 hρ).mul_left _
  have hsum : Summable (fun n : ℕ => T ^ n) :=
    Summable.of_norm_bounded hg hops
  let A : X →L[ℝ] X := ∑' n : ℕ, T ^ n
  have ht : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, T ^ j) atTop (𝓝 A) :=
    hsum.hasSum.tendsto_sum_nat
  have hgeom (n : ℕ) : (1 : X →L[ℝ] X) -
      (1 - T) * (∑ j ∈ Finset.range n, T ^ j) = T ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ← sub_sub, ih, sub_mul, one_mul, pow_succ' T n]
      abel
  have hz : Tendsto (fun n : ℕ => (1 : X →L[ℝ] X) -
      (1 - T) * (∑ j ∈ Finset.range n, T ^ j)) atTop (𝓝 0) := by
    simpa only [hgeom] using hsum.tendsto_atTop_zero
  have hl : Tendsto (fun n : ℕ => (1 : X →L[ℝ] X) -
      (1 - T) * (∑ j ∈ Finset.range n, T ^ j)) atTop (𝓝 (1 - (1 - T) * A)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul ht)
  have hA : (1 - T) * A = 1 :=
    (sub_eq_zero.mp (tendsto_nhds_unique hl hz)).symm
  have hshift : A - 1 = T * A := by
    have he := hA
    rw [sub_mul, one_mul] at he
    calc
      A - 1 = A - (A - T * A) := by rw [he]
      _ = T * A := by abel
  have htail (n : ℕ) : A - (∑ j ∈ Finset.range n, T ^ j) = T ^ n * A := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← sub_sub, ih, pow_succ T n, mul_assoc,
        ← hshift, mul_sub, mul_one]
  refine ⟨A, hA, fun n => ⟨?_, ?_⟩⟩
  · rw [hgeom]
    exact hops n
  · rw [htail]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hops n) (norm_nonneg A))
```

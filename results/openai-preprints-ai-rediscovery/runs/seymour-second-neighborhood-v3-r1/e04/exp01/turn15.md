```lean
namespace ExteriorLoss

variable {V : Type} [Fintype V] [DecidableEq V]

def act (A : V → V → ℚ) (x : V → ℚ) (i : V) := ∑ j, A i j * x j

def dot (a x : V → ℚ) := ∑ i, a i * x i

def residual (B : V → V → ℚ) (row : V → ℚ) (w j : V) : ℚ :=
  (∑ k, row k * B k j) - (if j = w then 1 else 0)

theorem residual_identity (B : V → V → ℚ) (row y : V → ℚ) (w : V) :
    dot row (act B y) - y w = dot (residual B row w) y := by
  classical
  have swap : dot row (act B y) = ∑ j, (∑ k, row k * B k j) * y j := by
    simp only [dot, act, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  rw [swap]
  simp [dot, residual, sub_mul, Finset.sum_sub_distrib, ite_mul]

def pulse (v : V) (x : ℚ) (j : V) : ℚ := if j = v then x else 0

def flow (L : Finset V) (v w : V) (c d t s : ℚ) (j : V) : ℚ :=
  pulse v (c*t) j + pulse w (d*t-s) j - (if j ∈ L then t else 0)

theorem eval_flow (a : V → ℚ) (L : Finset V) (v w : V) (c d t s : ℚ) :
    dot a (flow L v w c d t s) =
      a v*(c*t) + a w*(d*t-s) - (∑ j ∈ L, a j)*t := by
  classical
  simp [dot, flow, pulse, mul_sub, mul_add, mul_ite, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_mul]

-- The full mixed test on the dirty row is exactly a charge for the
-- outside vertices losing the head; joint-only losses are included in L.
theorem charge_iff (B : V → V → ℚ) (v w u : V) (L : Finset V)
    (D : V → V → ℚ) (β : V → ℚ) (c d s : ℚ)
    (hd : act D β = flow L v w c d (β u) s) :
    act D β w ≤ act D (act B (act D β)) w ↔
      (∑ j ∈ L, residual B (D w) w j) * β u ≤
        residual B (D w) w v * (c*β u) +
        residual B (D w) w w * (d*β u-s) := by
  have h := residual_identity B (D w) (act D β) w
  change act D (act B (act D β)) w - act D β w =
    dot (residual B (D w) w) (act D β) at h
  rw [hd, eval_flow] at h
  rw [hd]
  linarith

-- If all losses are internal to the changed tails, and the clean tail
-- does not have enough capacity by itself, the *dirty tail alone* passes
-- every mixed test. No search over the coefficient ratio is necessary.
theorem no_exterior (B D : V → V → ℚ) (v w u : V) (c d : ℚ)
    (hc : 0 ≤ c) (hcap : B u v * c ≤ 1) (hw : 0 < B u w)
    (hcol : ∀ j, 0 ≤ residual B (D w) w j)
    (β : V → ℚ) (hβ : 0 ≤ β u) (s : ℚ)
    (hd : act D β = flow ∅ v w c d (β u) s)
    (hhead : β u ≤ act B (act D β) u) :
    act D β w ≤ act D (act B (act D β)) w := by
  have head : act B (act D β) u =
      B u v*(c*β u) + B u w*(d*β u-s) := by
    change dot (B u) (act D β) = _
    rw [hd, eval_flow]
    simp
  have hclean : (B u v * c) * β u ≤ 1 * β u :=
    mul_le_mul_of_nonneg_right hcap hβ
  have hdirty : 0 ≤ d*β u-s := by
    by_contra! h
    have hneg := mul_neg_of_pos_of_neg hw h
    rw [head] at hhead
    linarith only [hneg, hhead, hclean]
  apply (charge_iff B v w u ∅ D β c d s hd).mpr
  simpa using add_nonneg
    (mul_nonneg (hcol v) (mul_nonneg hc hβ)) (mul_nonneg (hcol w) hdirty)

end ExteriorLoss
```

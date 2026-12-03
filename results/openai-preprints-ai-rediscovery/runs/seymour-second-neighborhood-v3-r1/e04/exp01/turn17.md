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
  constructor <;> intro hle <;> linarith only [h, hle]

private theorem transfer {a b A f g F c t m : ℚ}
    (hb : 0 < b) (hg : 0 ≤ g) (ht : 0 ≤ t)
    (hhead : t ≤ a*(c*t) + b*m - A*t)
    (hbudget : b*(F - c*f) ≤ g*(1 - a*c + A)) :
    F*t ≤ f*(c*t) + g*m := by
  by_contra! h
  have h1 := mul_le_mul_of_nonneg_right hbudget ht
  have h2 := mul_le_mul_of_nonneg_left hhead hg
  have h3 := mul_lt_mul_of_pos_left h hb
  nlinarith only [h1, h2, h3]

theorem exterior_budget (B D : V → V → ℚ) (v w u : V) (L : Finset V)
    (c d : ℚ) (hw : 0 < B u w)
    (R : V → ℚ) (hR : R = residual B (D w) w) (hRw : 0 ≤ R w)
    (hbudget : B u w * ((∑ j ∈ L, R j) - c*R v) ≤
      R w * (1 - B u v*c + ∑ j ∈ L, B u j))
    (β : V → ℚ) (hβ : 0 ≤ β u) (s : ℚ)
    (hd : act D β = flow L v w c d (β u) s)
    (hhead : β u ≤ act B (act D β) u) :
    act D β w ≤ act D (act B (act D β)) w := by
  have head : β u ≤ B u v*(c*β u) + B u w*(d*β u-s) - (∑ j ∈ L, B u j)*β u := by
    change β u ≤ dot (B u) (act D β) at hhead
    rwa [hd, eval_flow] at hhead
  apply (charge_iff B v w u L D β c d s hd).mpr
  rw [← hR]
  exact transfer hw hRw hβ head hbudget

theorem no_exterior (B D : V → V → ℚ) (v w u : V) (c d : ℚ)
    (hc : 0 ≤ c) (hcap : B u v * c ≤ 1) (hw : 0 < B u w)
    (hcol : ∀ j, 0 ≤ residual B (D w) w j)
    (β : V → ℚ) (hβ : 0 ≤ β u) (s : ℚ)
    (hd : act D β = flow ∅ v w c d (β u) s)
    (hhead : β u ≤ act B (act D β) u) :
    act D β w ≤ act D (act B (act D β)) w := by
  apply exterior_budget B D v w u ∅ c d hw _ rfl (hcol w) _ β hβ s hd hhead
  simp only [Finset.sum_empty, zero_sub, add_zero]
  exact (mul_nonpos_of_nonneg_of_nonpos hw.le (neg_nonpos.mpr (mul_nonneg hc (hcol v)))).trans
    (mul_nonneg (hcol w) (sub_nonneg.mpr hcap))

-- Substituting R_j = d B_uj - T_j - δ_wj makes the budget precisely
-- the comparison of the private-pool bound and the head bound.
theorem budget_iff_pool_le_head (a b A Tv Tw TL c d : ℚ)
    (hb : 0 < b) (hT : 0 ≤ Tw) :
    b*((d*A-TL) - c*(d*a-Tv)) ≤ (d*b-Tw-1)*(1-a*c+A) ↔
      (c*Tv + d*Tw - TL)/(1+Tw) ≤ (c*a + d*b - A - 1)/b := by
  rw [div_le_div_iff₀ (by linarith : 0 < 1+Tw) hb]
  constructor <;> intro h <;> nlinarith only [h]

end ExteriorLoss
```

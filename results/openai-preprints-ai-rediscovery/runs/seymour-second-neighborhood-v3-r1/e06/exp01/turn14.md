```lean
namespace ForcingHinge

variable {V : Type} [Fintype V]

def gap (M : V → V → ℚ) (x : V → ℚ) (i : V) : ℚ := ∑ j, M i j * x j
def res (M : V → V → ℚ) (y : V → ℚ) (j : V) : ℚ := ∑ i, y i * M i j

-- A is the row-normalized inverse. For reciprocal strict preferences,
-- choose positive prices that give both heads exactly the same score.
theorem tie_prices (A : V → V → ℚ) (d v : V)
    (hA : ∀ i j, 0 ≤ A i j) (hd : A d d < A v d) (hv : A v v < A d v) :
    ∃ p q H : ℚ, 0 < p ∧ 0 < q ∧ 0 < H ∧
      p * A d d + q * A d v = H ∧ p * A v d + q * A v v = H := by
  let p := A d v - A v v
  let q := A v d - A d d
  have hp : 0 < p := sub_pos.mpr hv
  have hq : 0 < q := sub_pos.mpr hd
  refine ⟨p, q, p * A d d + q * A d v, hp, hq,
    add_pos_of_nonneg_of_pos (mul_nonneg hp.le (hA d d))
      (mul_pos hq ((hA v v).trans_lt hv)), rfl, ?_⟩
  dsimp only [p, q]
  ring

private theorem hit (N : V → V → ℚ) (y f : V → ℚ)
    (hy : ∀ i, 0 ≤ y i) (hp : ∃ i, 0 < y i)
    (hd : ∀ j, res N y j ≤ 0) (hf : ∀ j, 0 ≤ f j) :
    ∃ i, 0 < y i ∧ gap N f i ≤ 0 := by
  classical
  by_contra! h
  obtain ⟨a, ha⟩ := hp
  have hpos : 0 < ∑ i, y i * gap N f i := by
    refine Finset.sum_pos' (fun i _ => ?_) ⟨a, Finset.mem_univ _, mul_pos ha (h a ha)⟩
    by_cases hz : y i = 0
    · simp [hz]
    · exact mul_nonneg (hy i) (h i (lt_of_le_of_ne (hy i) (Ne.symm hz))).le
  apply hpos.not_ge
  calc
    _ = ∑ j, res N y j * f j := by
      simp only [gap, res, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    _ ≤ 0 := Finset.sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (hd j) (hf j)

variable [DecidableEq V]

-- N is the actual common deletion matrix, padded by zeros. E is the
-- positive score excess above the head tie, D the positive shortfall.
-- For every common dual, some positive source must pay not just H but
-- also its private-second losses weighted by D.
theorem shared_dual_blocker (M A N : V → V → ℚ) (x y : V → ℚ)
    (d v : V) (p q H : ℚ) (hH : 0 < H)
    (td : p * A d d + q * A d v = H) (tv : p * A v d + q * A v v = H)
    (bal : ∀ i, gap M x i = 1)
    (inv : ∀ i k, gap M (fun j => x j * A j k) i = if i = k then 1 else 0)
    (hy : ∀ i, 0 ≤ y i) (hp : ∃ i, 0 < y i) (yd : y d = 0) (yv : y v = 0)
    (dual : ∀ j, res N y j ≤ 0)
    (loss : ∀ i, 0 < y i → ∀ j, j ≠ d → j ≠ v → M i j ≤ N i j) :
    let e := fun j => x j * (p * A j d + q * A j v - H)
    let E := fun j => max (e j) 0
    let D := fun j => max (-e j) 0
    ∃ i, 0 < y i ∧
      H + gap (fun a j => N a j - M a j) D i ≤ -gap M E i ∧
      ∃ j, j ≠ d ∧ j ≠ v ∧ 0 < e j ∧ M i j < 0 := by
  classical
  let e := fun j => x j * (p * A j d + q * A j v - H)
  let E := fun j => max (e j) 0
  let D := fun j => max (-e j) 0
  change ∃ i, 0 < y i ∧ H + gap _ D i ≤ -gap M E i ∧
    ∃ j, j ≠ d ∧ j ≠ v ∧ 0 < e j ∧ M i j < 0
  have ed : e d = 0 := by simp [e, td]
  have ev : e v = 0 := by simp [e, tv]
  have parts (j : V) : e j = E j - D j := by
    by_cases h : 0 ≤ e j
    · simp [E, D, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · have h' := le_of_not_ge h
      simp [E, D, max_eq_right h', max_eq_left (neg_nonneg.mpr h')]
  obtain ⟨i, hi, hND⟩ := hit N y D hy hp dual (fun j => le_max_right _ _)
  have hid : i ≠ d := by rintro rfl; simpa [yd] using hi
  have hiv : i ≠ v := by rintro rfl; simpa [yv] using hi
  have he : gap M e i = -H := calc
    _ = p * gap M (fun j => x j * A j d) i + q * gap M (fun j => x j * A j v) i -
        H * gap M x i := by
      simp only [gap, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by dsimp only [e]; ring
    _ = _ := by simp [inv, bal, hid, hiv]
  have eqn : gap N D i =
      gap (fun a j => N a j - M a j) D i + gap M E i - gap M e i := by
    simp only [gap, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [parts j]
    ring
  have budget : H + gap (fun a j => N a j - M a j) D i ≤ -gap M E i := by
    linarith
  refine ⟨i, hi, budget, ?_⟩
  have cost : 0 ≤ gap (fun a j => N a j - M a j) D i := by
    apply Finset.sum_nonneg
    intro j _
    by_cases hj : j = d
    · simp [hj, D, ed]
    by_cases hv : j = v
    · simp [hv, D, ev]
    exact mul_nonneg (sub_nonneg.mpr (loss i hi j hj hv)) (le_max_right _ _)
  by_contra! no
  have hn : 0 ≤ gap M E i := by
    apply Finset.sum_nonneg
    intro j _
    by_cases h : 0 < e j
    · have hj : j ≠ d := by rintro rfl; simp [ed] at h
      have hv : j ≠ v := by rintro rfl; simp [ev] at h
      exact mul_nonneg (no j hj hv h) (le_max_right _ _)
    · simp [E, max_eq_right (le_of_not_gt h)]
  linarith

end ForcingHinge
```

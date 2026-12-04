```lean
namespace ClippedVariation

def clip (d x : ℝ) : ℝ := max (-d) (min d x)

def charge (d x : ℝ) : ℝ := max 0 (d - |x|)

def crossing (p q : ℝ) : ℝ := if p * q < 0 then 1 else 0

theorem charge_nonneg (d x : ℝ) : 0 ≤ charge d x := le_max_left _ _

theorem clip_bounds {d : ℝ} (hd : 0 ≤ d) (x : ℝ) :
    -d ≤ clip d x ∧ clip d x ≤ d :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem pos_endpoint {d x : ℝ} (hd : 0 ≤ d) (hx : 0 ≤ x) :
    d ≤ clip d x + charge d x := by
  have hm : -d ≤ min d x := le_min (by linarith) (by linarith)
  unfold clip charge
  rw [max_eq_right hm, abs_of_nonneg hx]
  rcases le_total d x with h | h
  · rw [min_eq_left h]
    linarith [le_max_left (0 : ℝ) (d - x)]
  · rw [min_eq_right h]
    linarith [le_max_right (0 : ℝ) (d - x)]

private theorem neg_endpoint {d x : ℝ} (hd : 0 ≤ d) (hx : x ≤ 0) :
    d ≤ -clip d x + charge d x := by
  unfold clip charge
  rw [min_eq_right (hx.trans hd), abs_of_nonpos hx]
  rcases le_total (-d) x with h | h
  · rw [max_eq_right h]
    linarith [le_max_right (0 : ℝ) (d - -x)]
  · rw [max_eq_left h]
    linarith [le_max_left (0 : ℝ) (d - -x)]

theorem edge {d : ℝ} (hd : 0 ≤ d) (p q : ℝ) :
    |clip d p - clip d q| ≤ 2 * d * crossing p q + charge d p + charge d q := by
  obtain ⟨hp₁, hp₂⟩ := clip_bounds hd p
  obtain ⟨hq₁, hq₂⟩ := clip_bounds hd q
  have hwp := charge_nonneg d p
  have hwq := charge_nonneg d q
  by_cases h : p * q < 0
  · rw [crossing, if_pos h, mul_one]
    apply abs_le.mpr
    constructor <;> linarith
  · rw [crossing, if_neg h, mul_zero, zero_add]
    rcases mul_nonneg_iff.mp (le_of_not_gt h) with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · have hp' := pos_endpoint hd hp
      have hq' := pos_endpoint hd hq
      apply abs_le.mpr
      constructor <;> linarith
    · have hp' := neg_endpoint hd hp
      have hq' := neg_endpoint hd hq
      apply abs_le.mpr
      constructor <;> linarith

theorem partition_bound {d : ℝ} (hd : 0 ≤ d) (x : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), |clip d (x i) - clip d (x (i + 1))|) ≤
      2 * d * (∑ i ∈ Finset.range (n + 1), crossing (x i) (x (i + 1))) +
      charge d (x 0) + charge d (x (n + 1)) +
      2 * (∑ i ∈ Finset.range n, charge d (x (i + 1))) := by
  induction n with
  | zero => simpa using edge hd (x 0) (x 1)
  | succ n ih =>
    have he := edge hd (x (n + 1)) (x ((n + 1) + 1))
    simp only [Nat.succ_eq_add_one, Finset.sum_range_succ] at ih ⊢
    linarith only [ih, he]

end ClippedVariation
```

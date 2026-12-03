```lean
namespace OneDirtyRatio

variable {V : Type*} [DecidableEq V]

-- Delete v → u and w → u. The clean row at v has dropped to coefficient 1.
-- The dirty row at w retains its singleton coefficient d.
-- Write a j = B u j and T j = ∑_{k private at w} B k j.
-- Normalize the two tail weights by p + d*q = 1, so p = 1 - d*q.
def admissible (v w : V) (d : ℚ) (a T : V → ℚ) (q : ℚ) : Prop :=
  0 ≤ q ∧ d*q ≤ 1 ∧ ∀ j,
    (if j = v then 1 - d*q else 0) +
      q * (T j + (if j = w then 1 else 0)) ≤ a j

def leastShare (v : V) (d : ℚ) (a T : V → ℚ) : ℚ :=
  (1 - a v) / (d - T v)

theorem column_interval {v w : V} (hvw : v ≠ w)
    {d : ℚ} (hd : 0 < d) {a T : V → ℚ}
    (ha : ∀ j, 0 ≤ a j) (hv : a v < 1)
    (hs : ∀ j, T j + (if j = w then 1 else 0) ≤ d * a j) (q : ℚ) :
    admissible v w d a T q ↔ leastShare v d a T ≤ q ∧ d*q ≤ 1 := by
  have ht : T v ≤ d * a v := by simpa [hvw] using hs v
  have hden : 0 < d - T v := by
    have := mul_lt_mul_of_pos_left hv hd
    linarith
  have hpos : 0 < leastShare v d a T := div_pos (sub_pos.mpr hv) hden
  constructor
  · rintro ⟨_, hq, hcol⟩
    refine ⟨(div_le_iff₀ hden).mpr ?_, hq⟩
    have hj := hcol v
    simp only [if_pos rfl, if_neg hvw, add_zero] at hj
    nlinarith
  · rintro ⟨hlo, hq⟩
    have hq0 := hpos.le.trans hlo
    refine ⟨hq0, hq, fun j => ?_⟩
    by_cases hj : j = v
    · subst j
      have h := (div_le_iff₀ hden).mp hlo
      simp only [if_pos rfl, if_neg hvw, add_zero]
      nlinarith
    · rw [if_neg hj, zero_add]
      calc
        _ ≤ q * (d * a j) := mul_le_mul_of_nonneg_left (hs j) hq0
        _ = (d*q) * a j := by ring
        _ ≤ 1 * a j := mul_le_mul_of_nonneg_right hq (ha j)
        _ = _ := one_mul _

-- For a test z = BDβ ≥ β, take slack = (z-β)_u and
-- loss = ∑_{k private at w} (z-β)_k. Only the least dirty share needs testing.
theorem eliminate_share {v w : V} (hvw : v ≠ w)
    {d : ℚ} (hd : 0 < d) {a T : V → ℚ}
    (ha : ∀ j, 0 ≤ a j) (hv : a v < 1)
    (hs : ∀ j, T j + (if j = w then 1 else 0) ≤ d * a j)
    {Z : Type*} (slack loss : Z → ℚ) (hloss : ∀ z, 0 ≤ loss z) :
    (∃ q, admissible v w d a T q ∧ ∀ z, q * loss z ≤ slack z) ↔
      ∀ z, (1 - a v) * loss z ≤ (d - T v) * slack z := by
  have ht : T v ≤ d * a v := by simpa [hvw] using hs v
  have hden : 0 < d - T v := by
    have := mul_lt_mul_of_pos_left hv hd
    linarith
  let m := leastShare v d a T
  have hm : m * (d - T v) = 1 - a v := by
    dsimp [m, leastShare]
    field_simp [ne_of_gt hden]
  have hcap : d*m ≤ 1 := by
    apply (mul_le_mul_iff_left₀ hden).mp
    calc
      (d*m) * (d - T v) = d * (1 - a v) := by rw [mul_assoc, hm]
      _ ≤ 1 * (d - T v) := by linarith
  have scale (z : Z) :
      m * loss z ≤ slack z ↔ (1 - a v) * loss z ≤ (d - T v) * slack z := by
    calc
      _ ↔ (m * loss z) * (d - T v) ≤ slack z * (d - T v) :=
        (mul_le_mul_iff_left₀ hden).symm
      _ ↔ _ := by rw [← hm]; constructor <;> intro h <;> linarith only [h]
  constructor
  · rintro ⟨q, hcol, htest⟩ z
    have hlo := ((column_interval hvw hd ha hv hs q).mp hcol).1
    exact (scale z).mp ((mul_le_mul_of_nonneg_right hlo (hloss z)).trans (htest z))
  · intro h
    exact ⟨m, (column_interval hvw hd ha hv hs m).mpr ⟨le_rfl, hcap⟩,
      fun z => (scale z).mpr (h z)⟩

end OneDirtyRatio
```

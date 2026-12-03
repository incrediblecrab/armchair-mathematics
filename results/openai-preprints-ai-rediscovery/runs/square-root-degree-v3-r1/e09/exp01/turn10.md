```lean
namespace SwitchedFlat

/-- Conditional first absolute moment after the selector identifies two signs.
The identified pair contributes `c = u+v` or `c = u-v`, with `u ≥ v`. -/
def fourMoment (c a b : ℝ) : ℝ :=
  max (max c a) (max b ((c + a + b) / 2))

set_option maxHeartbeats 1000000 in
theorem fourMoment_exact (c a b : ℝ) (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (|c+a+b| + |c+a-b| + |c-a+b| + |c-a-b|) / 4 = fourMoment c a b := by
  have ab (x : ℝ) : |x| = if 0 ≤ x then x else -x := by
    split_ifs with h
    · exact abs_of_nonneg h
    · exact abs_of_neg (lt_of_not_ge h)
  rw [abs_of_nonneg (show 0 ≤ c+a+b by linarith)]
  simp only [ab, fourMoment, max_def]
  split_ifs <;> linarith

private theorem maxSq {x y T : ℝ} (hx : x^2 ≤ T) (hy : y^2 ≤ T) :
    (max x y)^2 ≤ T := by
  rcases le_total x y with h | h
  · simpa only [max_eq_right h] using hy
  · simpa only [max_eq_left h] using hx

/-- The two triple costs are forced odd masks of the unpunctured branch flat. -/
theorem four_constructive (u v a b R : ℝ) (hv : 0 ≤ v) (huv : v ≤ u)
    (hA : u^2+a^2+b^2 ≤ R^2) (hV : u^2+v^2+b^2 ≤ R^2) :
    (fourMoment (u+v) a b)^2 ≤ R^2 + 2*u*v := by
  have hp := mul_nonneg hv (show 0 ≤ u by linarith)
  unfold fourMoment
  refine maxSq (maxSq ?_ ?_) (maxSq ?_ ?_)
  · nlinarith only [hV, sq_nonneg b]
  · nlinarith only [hA, sq_nonneg u, sq_nonneg b, hp]
  · nlinarith only [hA, sq_nonneg u, sq_nonneg a, hp]
  · have cs : ((u+v+a+b)/2)^2 ≤ u^2+v^2+a^2+b^2 := by
      nlinarith only [sq_nonneg (u-v), sq_nonneg (u-a), sq_nonneg (u-b),
        sq_nonneg (v-a), sq_nonneg (v-b), sq_nonneg (a-b)]
    nlinarith only [cs, hA, mul_nonneg hv (show 0 ≤ 2*u-v by linarith)]

/-- Division-free certificate for the exceptional destructive four-axis slice.
`L` is the other slice's first moment. It need not have four axes. -/
theorem four_destructive (u v a b R L : ℝ) (hR : 0 < R)
    (hv : 0 ≤ v) (ha : 0 ≤ a) (hab : a ≤ b)
    (hA : u^2+a^2+b^2 ≤ R^2) (hV : u^2+v^2+b^2 ≤ R^2)
    (hL : L^2 ≤ R^2 + 2*u*v) :
    L + fourMoment (u-v) a b ≤ 2*R := by
  have combine (s : ℝ) (hs : 2*R*s ≤ 2*R^2-2*u*v) : s ≤ 2*R-L := by
    by_contra! bad
    nlinarith only [hs, hL, sq_nonneg (L-R), mul_pos hR (sub_pos.mpr bad)]
  have small (s : ℝ) (hs : s^2 ≤ R^2-2*u*v) : s ≤ 2*R-L := by
    apply combine
    nlinarith only [hs, sq_nonneg (R-s)]
  have sos (t : ℝ) (ht : u^2+b^2+t^2 ≤ R^2) :
      (u+b)*R + 2*u*t ≤ 2*R^2 := by
    nlinarith only [ht, sq_nonneg (3*t-2*u), sq_nonneg (5*u-3*R),
      sq_nonneg (3*b-R), sq_nonneg R]
  have H : fourMoment (u-v) a b ≤ 2*R-L := by
    unfold fourMoment
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
    · apply small
      nlinarith only [hV, sq_nonneg b]
    · apply small
      nlinarith only [hV, sq_nonneg (u-v),
        mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ b+a by linarith)]
    · apply small
      nlinarith only [hV, sq_nonneg (u-v)]
    · apply combine
      rcases le_total (2*u) R with h | h
      · nlinarith only [hA, sq_nonneg (R-u), sq_nonneg (R-a), sq_nonneg (R-b),
          mul_nonneg hv (sub_nonneg.mpr h)]
      · rcases le_total a v with hav | hva
        · have hs := sos v (by linarith only [hV])
          nlinarith only [hs, mul_nonneg hR.le (sub_nonneg.mpr hav)]
        · have hs := sos a (by linarith only [hA])
          nlinarith only [hs, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hva)]
  linarith only [H]

end SwitchedFlat
```

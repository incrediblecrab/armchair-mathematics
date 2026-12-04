```lean
namespace DemandCuts

theorem balanced_radii {X : Type*} [PseudoMetricSpace X] (o p q : X)
    (h : dist (dist p o) (dist q o) < dist p q / 4) :
    3 * dist p q / 8 ≤ dist p o ∧ 3 * dist p q / 8 ≤ dist q o := by
  rw [Real.dist_eq, abs_lt] at h
  have ht := dist_triangle p o q
  rw [dist_comm o q] at ht
  constructor <;> linarith

theorem radial_color_separation {X : Type*} [PseudoMetricSpace X]
    (o p q z : X) (A e : ℝ) (hA : 1 ≤ A)
    (hq : 3 * dist p q / 8 ≤ dist q o) (hq' : dist q o ≤ A * dist p q)
    (hz : 3 * e / 8 ≤ dist z o) (hz' : dist z o ≤ A * e)
    (hc : dist p z ≤ dist p q / 2 ∨
      8 * A * e ≤ dist p q ∨ 8 * A * dist p q ≤ e) :
    dist p q / 4 ≤ dist q z := by
  rcases hc with h | h | h
  · have H := dist_triangle p z q
    rw [dist_comm z q] at H
    linarith [dist_nonneg (x := p) (y := q)]
  · linarith [dist_triangle q z o]
  · have H := dist_triangle z q o
    rw [dist_comm z q] at H
    nlinarith only [H, h, hq', hz, mul_nonneg (sub_nonneg.mpr hA)
      (dist_nonneg (x := p) (y := q)), dist_nonneg (x := p) (y := q)]

#check Metric.infDist
#check Metric.infDist_le_dist_of_mem
#check Metric.le_infDist
#check Metric.infDist_zero_of_mem
#check Metric.lipschitz_infDist_pt
#check Metric.abs_infDist_sub_le
#check Nat.le_of_dvd
#check Nat.modEq_iff_dvd'
#check Nat.ModEq.dvd
#check exists_nat_pow_near
#check exists_nat_pow_near_of_one_lt
#check exists_nat_pow_near_of_lt_one

end DemandCuts
```

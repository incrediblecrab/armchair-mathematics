```lean
noncomputable def cubicTriSquare (x y z : ℝ) : ℝ :=
  (1 + x*y + y*z + z*x)^2 / 4

private theorem cubicTri_reduce (x y z : ℝ)
    (hx : x^2 = 1) (hy : y^2 = 1) (hz : z^2 = 1) :
    cubicTriSquare x y z = 1 + x*y + y*z + z*x := by
  unfold cubicTriSquare
  linear_combination ((y^2 + 1 + 2*y*z)/4)*hx +
    ((z^2 + 1 + 2*z*x)/4)*hy + ((x^2 + 1 + 2*x*y)/4)*hz

-- F is the all-positive value; a is the singleton coefficient vector;
-- h is the vector of first differences at that vertex. q evaluates two
-- flips, except that q i i evaluates just one. l and r are the minus
-- and plus endpoints of a uniformly random edge in direction i.
theorem cubic_triangle_sos_identity {ι α : Type*} [Fintype ι] [Fintype α]
    (F A : ℝ) (a h : ι → ℝ) (q : ι → ι → ℝ) (l r : ι → α → ℝ)
    (hF : F^2 = 1) (hp : ∀ i, (F - 2*h i)^2 = 1)
    (hq : ∀ i j, (q i j)^2 = 1)
    (hl : ∀ i x, (l i x)^2 = 1) (hr : ∀ i x, (r i x)^2 = 1)
    (hA : ∑ i, a i = A) (hH : ∑ i, h i = 3*F - 2*A)
    (hrow : ∀ i, (∑ j, (q i j - (F - 2*h i))) =
      10*h i - 8*a i - 2*(3*F - 2*A))
    (hm : ∀ i, average (fun x => (r i x - l i x)/2) = a i)
    (he : (∑ i, average (fun x => ((r i x - l i x)/2)^2)) =
      3 - 2 * ∑ i, (a i)^2) :
    8*A^2 +
      (∑ i, ∑ j, cubicTriSquare F (-(F - 2*h i)) (q i j))/2 +
      (∑ i, average (fun x => cubicTriSquare (F - 2*h i) (l i x) (-(r i x)))) +
      (∑ i, (h i + 2*a i)^2) = 21 := by
  classical
  let U := ∑ i, h i * a i
  let Q := ∑ i, (a i)^2
  let d (i : ι) (x : α) := (r i x - l i x)/2
  have hd (i : ι) : average (d i) = a i := hm i
  have hE : (∑ i, average (fun x => (d i x)^2)) = 3 - 2*Q := he
  have hh (i : ι) : (h i)^2 = F*h i := by nlinarith only [hp i, hF]
  have loc (i j : ι) : cubicTriSquare F (-(F - 2*h i)) (q i j) =
      (2*h i)*(q i j - (F - 2*h i)) := by
    rw [cubicTri_reduce _ _ _ hF (by nlinarith only [hp i]) (hq i j)]
    nlinarith only [hp i]
  have row (i : ι) : (∑ j, cubicTriSquare F (-(F - 2*h i)) (q i j)) =
      (20*F)*h i - 16*(h i*a i) - (4*(3*F-2*A))*h i := by
    simp_rw [loc]
    rw [← Finset.mul_sum, hrow]
    nlinarith only [hh i]
  have S₁ : (∑ i, ∑ j, cubicTriSquare F (-(F - 2*h i)) (q i j)) =
      (20*F)*(3*F-2*A) - 16*U - (4*(3*F-2*A))*(3*F-2*A) := by
    simp_rw [row]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hH, U]
  have rnd (i : ι) (x : α) :
      cubicTriSquare (F - 2*h i) (l i x) (-(r i x)) =
      2*(d i x)^2 - (2*(F - 2*h i))*d i x := by
    rw [cubicTri_reduce _ _ _ (hp i) (hl i x) (by nlinarith only [hr i x])]
    dsimp only [d]
    nlinarith only [hl i x, hr i x]
  have subavg (u v : α → ℝ) :
      average (fun x => u x - v x) = average u - average v := by
    unfold average
    rw [Finset.sum_sub_distrib, mul_sub]
  have erow (i : ι) :
      average (fun x => cubicTriSquare (F - 2*h i) (l i x) (-(r i x))) =
      2*average (fun x => (d i x)^2) - (2*F)*a i + 4*(h i*a i) := by
    simp_rw [rnd]
    rw [subavg (fun x => 2*(d i x)^2) (fun x => (2*(F - 2*h i))*d i x),
      cut_avg_scale 2 (fun x => (d i x)^2), cut_avg_scale (2*(F - 2*h i)) (d i), hd]
    ring
  have S₂ : (∑ i, average (fun x => cubicTriSquare (F - 2*h i) (l i x) (-(r i x)))) =
      2*(3-2*Q) - (2*F)*A + 4*U := by
    simp_rw [erow]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hA, hE, U]
  have wrow (i : ι) : (h i+2*a i)^2 =
      F*h i + 4*(h i*a i) + 4*(a i)^2 := by nlinarith only [hh i]
  have S₃ : (∑ i, (h i+2*a i)^2) = F*(3*F-2*A) + 4*U + 4*Q := by
    simp_rw [wrow]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hH, U, Q]
  rw [S₁, S₂, S₃]
  nlinarith only [hF]
```

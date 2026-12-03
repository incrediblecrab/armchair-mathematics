```lean
open Matrix in
/-- For the graph factor `a*z+b`, differentiation constrains the pencil on
its entire left and right kernels, without assuming a simple determinant root. -/
theorem graph_kernel_rayleigh_identity {R n : Type} [CommRing R] [Fintype n]
    (D : R →+ R) (hD : ∀ r s : R, D (r * s) = D r * s + r * D s)
    (a b : R) (M Z : Matrix n n R) (hZ : ∀ i j, D (Z i j) = 0)
    (u v : n → R)
    (hleft : ∀ w : n → R,
      a * dotProduct u (M.mulVec w) = b * dotProduct u (Z.mulVec w))
    (hright : ∀ w : n → R,
      a * dotProduct w (M.mulVec v) = b * dotProduct w (Z.mulVec v)) :
    a ^ 2 * dotProduct u ((M.map D).mulVec v) =
      (a * D b - b * D a) * dotProduct u (Z.mulVec v) := by
  classical
  let B (s : n → R) (H : Matrix n n R) (t : n → R) : R :=
    ∑ i, s i * ∑ j, H i j * t j
  change ∀ w : n → R, a * B u M w = b * B u Z w at hleft
  change ∀ w : n → R, a * B w M v = b * B w Z v at hright
  change a ^ 2 * B u (M.map D) v = (a * D b - b * D a) * B u Z v
  have hdiff (H : Matrix n n R) :
      D (B u H v) = B (fun i => D (u i)) H v + B u (H.map D) v +
        B u H (fun j => D (v j)) := by
    simp only [B, Matrix.map_apply, map_sum, hD, Finset.sum_add_distrib, mul_add, add_assoc]
  have hz : Z.map D = (0 : Matrix n n R) := by
    apply Matrix.ext
    intro i j
    exact hZ i j
  have hzero : B u (0 : Matrix n n R) v = 0 := by simp [B]
  have h := congrArg (fun r : R => D r) (hright u)
  change D (a * B u M v) = D (b * B u Z v) at h
  simp only [hD, hdiff, hz, hzero, add_zero] at h
  linear_combination a * h - D a * (hright u) -
    a * (hright (fun i => D (u i))) - a * (hleft (fun j => D (v j)))
```

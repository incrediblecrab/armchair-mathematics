```lean
namespace VortexTube.AffineCore

-- An exact Euler core, now with the transported line field equal to curl v.
-- In Cartesian coordinates v = (-x/2-c*y, c*x-y/2, z)/ε, ε' = -1.
-- The resulting acceleration is minus the gradient of
-- ((1/4+c²)*(x²+y²)/2-z²)/ε².
theorem material_acceleration {x y z ε : ℝ → ℝ} {c t : ℝ}
    (he : 0 < ε t) (ht : HasDerivAt ε (-1) t)
    (hx : HasDerivAt x ((-(x t / 2) - c * y t) / ε t) t)
    (hy : HasDerivAt y ((c * x t - y t / 2) / ε t) t)
    (hz : HasDerivAt z (z t / ε t) t) :
    HasDerivAt (fun s => (-(x s / 2) - c * y s) / ε s)
      (-((1 / 4 + c ^ 2) * x t) / ε t ^ 2) t ∧
    HasDerivAt (fun s => (c * x s - y s / 2) / ε s)
      (-((1 / 4 + c ^ 2) * y t) / ε t ^ 2) t ∧
    HasDerivAt (fun s => z s / ε s) (2 * z t / ε t ^ 2) t := by
  refine ⟨?_, ?_, ?_⟩
  · convert (((hx.div_const 2).neg.sub (hy.const_mul c)).div ht he.ne') using 1 <;>
      first | rfl | (simp only [Pi.sub_apply, Pi.neg_apply] <;> field_simp [he.ne'] <;> ring)
  · convert (((hx.const_mul c).sub (hy.div_const 2)).div ht he.ne') using 1 <;>
      first | rfl | (simp only [Pi.sub_apply] <;> field_simp [he.ne'] <;> ring)
  · convert hz.div ht he.ne' using 1 <;> first | rfl | (field_simp [he.ne'] <;> ring)

-- A material disk has area A ε; the vorticity is (0,0,2c/ε).
-- Z is its initial axial separation at ε=1, not a time-dependent endpoint.
theorem vertical_tube {ε : ℝ → ℝ} {t : ℝ} (A Z c : ℝ)
    (he : 0 < ε t) (ht : HasDerivAt ε (-1) t) :
    (A * ε t) * (2 * c / ε t) = 2 * c * A ∧
    HasDerivAt (fun s => Z / ε s) ((Z / ε t) / ε t) t := by
  constructor
  · field_simp [he.ne']
  · convert (hasDerivAt_const t Z).div ht he.ne' using 1 <;>
      first | rfl | (field_simp [he.ne'] <;> ring)

-- At the final cap the axial height is H. At the previous doubling it was H/2.
-- The tube-averaged curvature term is zero and the cap difference is L/ε.
-- Dividing the actual length gain by the maximal projected cap rate gives
-- exactly half the elapsed time. The flux does not shrink.
theorem doubling_budget (A c e H : ℝ) (hA : 0 < A) (hc : 0 < c)
    (he : 0 < e) (hH : 0 < H) :
    let Φ := 2 * c * A
    let Z := e * H
    (2 * c / e = 2 * (2 * c / (2 * e))) ∧
    (Z / e = 2 * (Z / (2 * e))) ∧
    (Φ * (Z / e - Z / (2 * e))) / (Φ * ((Z / e) / e)) = e / 2 := by
  dsimp only
  constructor
  · field_simp [he.ne'] <;> ring
  constructor
  · field_simp [he.ne'] <;> ring
  · field_simp [hA.ne', hc.ne', he.ne', hH.ne'] <;> ring

end VortexTube.AffineCore
```

```lean
-- A continuous dual certificate for a subfamily of the tile menu.
-- Put t=λ₀+λ₁, x=λ₀-λ₁, y=λ₂-λ₃. On 0<t<1/2 use two disks of
-- radius t centered at (0,±(1-2t)), each with inverse-square-root
-- density 1/π. On the other half exchange x,y and replace t by 1-t.
-- Each disk fits its rectangular section. Total mass is 1. In-plane
-- fibers have load ≤2/sqrt(a²+b²) for velocity (0,a,b).
-- The key remaining load is that of the transverse midpoint axis.

theorem tileCone_fiber_quadratic (x y h σ : ℝ) (hs : σ ∈ ({1,-1} : Set ℝ)) :
    (1/2-h)^2 - x^2 - (y-2*σ*h)^2 =
      (1/4-x^2-y^2) - (1-4*σ*y)*h - 3*h^2 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
  rcases hs with rfl | rfl <;> ring

-- For H>0 this is sqrt(3) times the integral of
-- (H-d*h-3*h²)^(-1/2) over h>=0 where the radicand is positive.
-- For H<=0 it is an upper bound: a full chord costs π and a parabola
-- with d>=0 has no positive part on h>=0.
noncomputable def tileCone_angle (H d : ℝ) : ℝ :=
  if 0 < H then Real.pi/2 - Real.arctan (d/(2*Real.sqrt (3*H)))
  else if d < 0 then Real.pi else 0

theorem tileCone_paired_angles (H d e : ℝ) (hde : 0 ≤ d+e) :
    tileCone_angle H d + tileCone_angle H e ≤ Real.pi := by
  by_cases hp : 0 < H
  · have hq : -(d/(2*Real.sqrt (3*H))) ≤ e/(2*Real.sqrt (3*H)) := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hm : Real.arctan (-(d/(2*Real.sqrt (3*H)))) ≤
        Real.arctan (e/(2*Real.sqrt (3*H))) := by
      first
      | exact Real.strictMono_arctan.monotone hq
      | exact Real.arctan_le_arctan hq
      | gcongr
    rw [Real.arctan_neg] at hm
    simp only [tileCone_angle, if_pos hp]
    linarith only [hm]
  · simp only [tileCone_angle, if_neg hp]
    by_cases hd : d < 0
    · have he : ¬ e < 0 := by linarith
      simp [hd, he]
    · by_cases he : e < 0 <;> simp [hd, he, Real.pi_pos.le]

theorem tileCone_midpoint_load (H x y : ℝ) :
    ((tileCone_angle H (1-4*y) + tileCone_angle H (1+4*y)) +
     (tileCone_angle H (1-4*x) + tileCone_angle H (1+4*x))) /
      (Real.pi * Real.sqrt 3) ≤ 2 / Real.sqrt 3 := by
  have pair (z : ℝ) :=
    tileCone_paired_angles H (1-4*z) (1+4*z) (by linarith)
  calc
    _ ≤ (Real.pi+Real.pi)/(Real.pi*Real.sqrt 3) :=
      div_le_div_of_nonneg_right (add_le_add (pair y) (pair x)) (by positivity)
    _ = _ := by field_simp

-- The bound 2/sqrt(3) cannot be lowered for this density. At x=y=9/25
-- one sign in EACH half contributes a full chord between the two roots
-- in (0,1/2); the other sign contributes zero.
theorem tileCone_full_chord_witness :
    let z : ℝ := 9/25
    let H := 1/4-z^2-z^2
    let d := 1-4*z
    H < 0 ∧ d < 0 ∧ 0 < d^2+12*H ∧ -d/6 < 1/2 ∧ H-d/2-3/4 < 0 := by
  norm_num
```

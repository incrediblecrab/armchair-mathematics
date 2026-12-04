```lean
open Set MeasureTheory

namespace Shift13Axes

abbrev Z2 := Fin 2 → ℤ
abbrev Z3 := Fin 3 → ℤ

-- Ordered simplex coordinates are (b+c+d,c+d,d) for barycentric (a,b,c,d).
def generator : Fin 13 → Z3 :=
  ![![1,0,0], ![1,1,0], ![1,1,1], ![0,1,0], ![0,1,1], ![0,0,1],
    ![1,2,1], ![1,0,1], ![1,0,-1],
    ![3,2,1], ![1,-2,-1], ![1,2,-1], ![1,2,3]]

def pivot : Fin 13 → Fin 3 :=
  ![0,0,0,1,1,2,0,0,0,2,0,0,0]

def rate10 (k : Fin 13) : ℤ := if k.val < 6 then 10 else if k.val < 9 then 7 else 4

theorem primitive_pivot (k : Fin 13) : generator k (pivot k) = 1 := by
  fin_cases k <;> decide

-- After splitting off the pivot, this bijection indexes all sites by height
-- and transverse line label, without imposing any bounds on the selected bases.
def lineChart (d : Z2) : ℤ × Z2 ≃ ℤ × Z2 where
  toFun z := (z.1, fun j => z.2 j - z.1 * d j)
  invFun z := (z.1, fun j => z.2 j + z.1 * d j)
  left_inv z := by ext j <;> simp
  right_inv z := by ext j <;> simp

theorem same_line (d : Z2) (z w : ℤ × Z2) :
    (lineChart d z).2 = (lineChart d w).2 ↔
      ∃ h : ℤ, z.1 = w.1 + h ∧ ∀ j, z.2 j = w.2 j + h*d j := by
  constructor
  · intro he
    refine ⟨z.1-w.1, by ring, fun j => ?_⟩
    have hj := congrFun he j
    change z.2 j - z.1*d j = w.2 j - w.1*d j at hj
    linear_combination hj
  · rintro ⟨h,hh,ht⟩
    funext j
    change z.2 j - z.1*d j = w.2 j - w.1*d j
    rw [ht,hh]
    ring

theorem shifted_label (d : Z2) (n : ℤ × Z2) (x : ℝ × VoxelPlane) (j : Fin 2) :
    ((n.2 j : ℝ) + x.2 j) - (n.1 + x.1) * (d j : ℝ) =
      (((lineChart d n).2 j : ℤ) : ℝ) + (x.2 j - x.1*(d j : ℝ)) := by
  change _ = ((n.2 j - n.1*d j : ℤ) : ℝ) + _
  push_cast
  ring

-- Columns of A are the three physical mesh steps, pivot first, in an
-- orthonormal frame whose last coordinate points along the chosen axis.
def transverse (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![A 0 1, A 0 2; A 1 1, A 1 2]

theorem projected_map (A : Matrix (Fin 3) (Fin 3) ℝ) (p q : ℝ)
    (h₀ : A 0 0 + A 0 1*p + A 0 2*q = 0)
    (h₁ : A 1 0 + A 1 1*p + A 1 2*q = 0)
    (x y z : ℝ) (i : Fin 2) :
    (transverse A).mulVec ![y-x*p,z-x*q] i = A.mulVec ![x,y,z] i.castSucc := by
  fin_cases i <;>
    simp [transverse, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three] <;>
    first | linear_combination -x*h₀ | linear_combination -x*h₁

theorem projected_det (A : Matrix (Fin 3) (Fin 3) ℝ) (p q t : ℝ)
    (h₀ : A 0 0 + A 0 1*p + A 0 2*q = 0)
    (h₁ : A 1 0 + A 1 1*p + A 1 2*q = 0)
    (h₂ : A 2 0 + A 2 1*p + A 2 2*q = t) :
    A.det = (transverse A).det * t := by
  have e₀ : A 0 0 = -(A 0 1*p + A 0 2*q) := by linarith
  have e₁ : A 1 0 = -(A 1 1*p + A 1 2*q) := by linarith
  have e₂ : A 2 0 = t - (A 2 1*p + A 2 2*q) := by linarith
  simp [Matrix.det_fin_three, transverse, Matrix.det_fin_two, e₀, e₁, e₂]
  <;> ring

theorem projected_mesh_covolume (A : Matrix (Fin 3) (Fin 3) ℝ) (p q t V L : ℝ)
    (h₀ : A 0 0 + A 0 1*p + A 0 2*q = 0)
    (h₁ : A 1 0 + A 1 1*p + A 1 2*q = 0)
    (h₂ : A 2 0 + A 2 1*p + A 2 2*q = t)
    (hvol : |A.det| = 6*V/22^3) (hstep : |t| = L/22) (hL : 0 < L) :
    |(transverse A).det| = 6*V/(484*L) := by
  rw [projected_det A p q t h₀ h₁ h₂, abs_mul, hstep] at hvol
  apply (eq_div_iff (by positivity : 484*L ≠ 0)).2
  linarith only [hvol]

-- For vertices 000,011,101,110 the squared diameter is 2. This tests each
-- physical primitive generator, not merely its unit direction.
def regularNormSq (d : Z3) : ℤ :=
  (d 1)^2 + (d 0 - d 1 + d 2)^2 + (d 0 - d 2)^2

theorem regular_lengths (k : Fin 13) :
    regularNormSq (generator k) = (if k.val < 6 then 2 else if k.val < 9 then 4 else 12) ∧
    (rate10 k)^2 * regularNormSq (generator k) ≤ 100 * 2 := by
  fin_cases k <;> decide

end Shift13Axes
```

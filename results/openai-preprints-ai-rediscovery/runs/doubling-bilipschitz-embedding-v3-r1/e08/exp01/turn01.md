```lean
namespace SquaredChart
noncomputable section

variable {ι : Type*} [Fintype ι]

def dot (x y : ι → ℝ) : ℝ := ∑ i, x i * y i
def mass (x : ι → ℝ) : ℝ := dot x x
def delta (x y : ι → ℝ) : ℝ := ∑ i, (x i - y i)^2

def pos (x : ι → ℝ) (i : ι) : ℝ := (1 + mass x) * x i
def neg (x : ι → ℝ) (i : ι) : ℝ := (1 - mass x) * x i
def quad (x : ι → ℝ) (ij : ι × ι) : ℝ := Real.sqrt 2 * x ij.1 * x ij.2

theorem delta_eq (x y : ι → ℝ) :
    delta x y = mass x + mass y - 2 * dot x y := by
  calc
    delta x y = ∑ i, (x i * x i + y i * y i - 2 * (x i * y i)) :=
      Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by
      simp only [mass, dot, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

theorem dot_scale (a b : ℝ) (x y : ι → ℝ) :
    dot (fun i => a * x i) (fun i => b * y i) = a * b * dot x y := by
  simp only [dot, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem dot_quad (x y : ι → ℝ) :
    dot (quad x) (quad y) = 2 * (dot x y)^2 := by
  classical
  calc
    dot (quad x) (quad y) = ∑ i, ∑ j, 2 * (x i * y i) * (x j * y j) := by
      rw [dot, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      dsimp [quad]
      linear_combination (x i * x j * y i * y j) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    _ = _ := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul, dot]
      ring

def K (x y : ι → ℝ) : ℝ :=
  dot (pos x) (pos y) -
    (dot (neg x) (neg y) + mass x * mass y + dot (quad x) (quad y))

theorem K_eq (x y : ι → ℝ) :
    K x y = 2 * (mass x + mass y) * dot x y - mass x * mass y - 2 * (dot x y)^2 := by
  simp only [K, pos, neg, dot_scale, dot_quad]
  ring

theorem quartic_factorization (x y : ι → ℝ) :
    delta (pos x) (pos y) -
      (delta (neg x) (neg y) + (mass x - mass y)^2 + delta (quad x) (quad y)) =
    (delta x y)^2 := by
  calc
    _ = K x x + K y y - 2 * K x y := by
      simp only [delta_eq, K, mass]
      ring
    _ = _ := by
      simp only [K_eq, delta_eq, mass]
      ring

theorem euclidean_sq (x y : EuclideanSpace ℝ ι) :
    dist x y ^ 2 = delta (fun i => x i) (fun i => y i) := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [delta, Real.dist_eq, sq_abs]

#check Matrix.rank_mul_le_left
#check Matrix.rank_mul_le_right
#check Matrix.rank_le_card_width
#check Matrix.rank_add_le
#check Matrix.PosSemidef
#check Matrix.rank_sub_le

end
end SquaredChart
```

```lean
namespace SquaredChart
noncomputable section

variable {ι : Type*} [Fintype ι]

def dot (x y : ι → ℝ) : ℝ := ∑ i, x i * y i
def mass (x : ι → ℝ) : ℝ := dot x x
def delta (x y : ι → ℝ) : ℝ := ∑ i, (x i - y i)^2

def pos (x : ι → ℝ) : ι → ℝ := fun i => (1 + mass x) * x i
def neg (x : ι → ℝ) : ι → ℝ := fun i => (1 - mass x) * x i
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
  unfold K pos neg
  rw [dot_scale, dot_scale, dot_quad]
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

abbrev Addr (ι : Type*) := Unit ⊕ Unit ⊕ ι ⊕ ι ⊕ Unit ⊕ (ι × ι)

def row (x : ι → ℝ) : Addr ι → ℝ :=
  Sum.elim (fun _ => mass x ^ 2) <| Sum.elim (fun _ => 1) <|
  Sum.elim (pos x) <| Sum.elim (neg x) <| Sum.elim (fun _ => mass x) (quad x)

def col (y : ι → ℝ) : Addr ι → ℝ :=
  Sum.elim (fun _ => 1) <| Sum.elim (fun _ => mass y ^ 2) <|
  Sum.elim (fun i => (-2) * pos y i) <| Sum.elim (fun i => 2 * neg y i) <|
  Sum.elim (fun _ => 2 * mass y) (fun ij => 2 * quad y ij)

theorem dot_sum {κ : Type*} [Fintype κ] (f h : ι → ℝ) (g k : κ → ℝ) :
    dot (Sum.elim f g) (Sum.elim h k) = dot f h + dot g k := by
  simp [dot, Fintype.sum_sum_type]

theorem dot_unit (a b : ℝ) :
    dot (fun _ : Unit => a) (fun _ => b) = a*b := by simp [dot]

theorem dot_scale_right (a : ℝ) (x y : ι → ℝ) :
    dot x (fun i => a * y i) = a * dot x y := by
  simpa only [one_mul] using dot_scale 1 a x y

theorem row_col (x y : ι → ℝ) :
    dot (row x) (col y) = (delta x y)^2 := by
  simp only [row, col, dot_sum, dot_unit, dot_scale_right, delta_eq]
  have h := K_eq x y
  unfold K at h
  linear_combination (-2) * h

theorem chart_low_rank {X : Type*} [Fintype X] [PseudoMetricSpace X]
    (u : X → EuclideanSpace ℝ ι) (L : ℝ)
    (hu : ∀ i j, dist i j ≤ dist (u i) (u j)^2 ∧ dist (u i) (u j)^2 ≤ L * dist i j) :
    ∃ M : Matrix X X ℝ,
      M.rank ≤ (Fintype.card ι)^2 + 2 * Fintype.card ι + 3 ∧
      ∀ i j, dist i j ^ 2 ≤ M i j ∧ M i j ≤ (L * dist i j)^2 := by
  classical
  let A : Matrix X (Addr ι) ℝ := fun i => row (fun t => u i t)
  let B : Matrix (Addr ι) X ℝ := fun t j => col (fun s => u j s) t
  refine ⟨A * B, ?_, ?_⟩
  · calc
      (A * B).rank ≤ A.rank := Matrix.rank_mul_le_left A B
      _ ≤ Fintype.card (Addr ι) := Matrix.rank_le_card_width A
      _ = _ := by simp [Addr] <;> ring
  · intro i j
    have e : (A * B) i j = (dist (u i) (u j)^2)^2 := by
      rw [euclidean_sq]
      exact row_col _ _
    rw [e]
    exact ⟨pow_le_pow_left₀ dist_nonneg (hu i j).1 2,
      pow_le_pow_left₀ (sq_nonneg _) (hu i j).2 2⟩

end
end SquaredChart
```

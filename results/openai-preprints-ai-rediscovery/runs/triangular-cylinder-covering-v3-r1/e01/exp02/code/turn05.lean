import Mathlib

open Set MeasureTheory

namespace Problem

abbrev Space := EuclideanSpace ℝ (Fin 3)

def IsConvexBody (K : Set Space) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

noncomputable def projection (u z : Space) : Space := z - (inner ℝ u z) • u

noncomputable def area (B : Set Space) : ℝ := (Measure.euclideanHausdorffMeasure 2 B).toReal

noncomputable def shadowArea (K : Set Space) (u : Space) : ℝ := area (projection u '' K)

noncomputable def minShadowArea (K : Set Space) : ℝ :=
  sInf {a : ℝ | ∃ u : Space, ‖u‖ = 1 ∧ a = shadowArea K u}

structure Cylinder where
  axis : Space
  base : Set Space
  unit_axis : ‖axis‖ = 1
  perpendicular : ∀ z ∈ base, inner ℝ axis z = 0
  measurable : MeasurableSet base
  finite_area : Measure.euclideanHausdorffMeasure 2 base ≠ ⊤

def Cylinder.carrier (c : Cylinder) : Set Space :=
  {z | ∃ b ∈ c.base, ∃ r : ℝ, z = b + r • c.axis}

def Covers (K : Set Space) {m : ℕ} (c : Fin m → Cylinder) : Prop :=
  ∀ z ∈ K, ∃ i : Fin m, z ∈ (c i).carrier

noncomputable def totalArea {m : ℕ} (c : Fin m → Cylinder) : ℝ :=
  ∑ i : Fin m, area (c i).base

def P : Prop :=
  ∀ K : Set Space, IsConvexBody K → ∀ (m : ℕ) (c : Fin m → Cylinder),
    Covers K c → minShadowArea K / 2 ≤ totalArea c


namespace EighthMesh

abbrev Point := ℕ × ℕ × ℕ × ℕ
abbrev Key := ℕ × ℕ × ℕ × Bool
abbrev Tile := Fin 3 × Fin 8 × Fin 8 × Bool

-- Masses in units of 1/11520, followed by homogeneous barycentric coordinates.
def datum : Fin 14 → ℕ × Point :=
  ![(318,23,8,7,6), (436,27,20,19,18), (573,29,24,21,14),
    (792,81,17,5,1), (1485,34,9,7,2), (1485,56,29,18,1),
    (1485,41,24,17,2), (302,35,27,25,1), (893,64,33,9,2),
    (928,65,38,13,4), (204,43,29,13,3), (912,38,37,16,1),
    (610,57,27,3,1), (1097,47,34,5,2)]

def row (p : Point) : List Key :=
  let (a,b,c,d) := p
  let s := a+b+c+d
  let edge : ℕ → ℕ → Key := fun i j =>
    (0, 8*i/s, 8*j/s, decide (s < 2*(i+j)))
  let bin : ℕ → ℕ := fun i =>
    let k := 16*(a+i)/s
    min k (15-k)
  let mid : ℕ → ℕ → Key := fun i j =>
    (1, min (bin i) (bin j), max (bin i) (bin j), false)
  let alt : ℕ → ℕ → ℕ → Key := fun i j k =>
    let x := 8*(i-j)/s
    let y := 8*(j-k)/s
    (2, x, y, decide (x+y < 8*(i-k)/s))
  [edge a b, edge a c, edge a d, edge b c, edge b d, edge c d,
   mid b c, mid b d, mid c d, alt a b c, alt a b d, alt a c d, alt b c d]

def key (t : Tile) : Key := (t.1.val, t.2.1.val, t.2.2.1.val, t.2.2.2)
def hits (j : Fin 14) (t : Tile) : ℕ := (row (datum j).2).count (key t)

-- Lower bounds on orbit costs, in units of sqrt(2)/11520.
-- The two irrational factors sqrt(2), sqrt(6) are rounded DOWN to 22/16, 39/16.
def capacity (t : Tile) : ℕ :=
  let (f,x,y,upper) := key t
  let m := if x=y then 1 else 2
  if f=0 then
    let s := x+y
    if x<y ∨ 8≤s then 0 else
      2160*m*(if upper then
        (if s<3 then 0 else if s=3 ∨ s=7 then 1 else 2)
        else (if s<3 then 2 else if s=3 then 1 else 0))
  else if f=1 then
    if y<x ∨ upper=true then 0 else 1485*m
  else
    let s := x+2*y
    if 8≤s then 0 else
      1755*(if upper then
        (if s=7 then 0 else if s=6 then 1 else 2)
        else (if s=7 then 1 else 2))

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem mass_ok : (∑ j : Fin 14, (datum j).1) = 11520 := by decide +kernel

theorem loads_ok : ∀ t : Tile,
    (∑ j : Fin 14, (datum j).1 * hits j t) ≤ capacity t := by decide +kernel

theorem eighth_fractional_bound (S : Finset Tile) (price : Tile → ℝ)
    (nonneg : ∀ t ∈ S, 0 ≤ price t)
    (cover : ∀ j : Fin 14, 1 ≤ ∑ t ∈ S, (hits j t : ℝ) * price t) :
    (11520 : ℝ) ≤ ∑ t ∈ S, (capacity t : ℝ) * price t := by
  have hload (t : Tile) :
      (∑ j : Fin 14, ((datum j).1 : ℝ) * (hits j t : ℝ)) ≤ (capacity t : ℝ) := by
    exact_mod_cast loads_ok t
  calc
    (11520 : ℝ) = ∑ j : Fin 14, ((datum j).1 : ℝ) := by exact_mod_cast mass_ok.symm
    _ ≤ ∑ j : Fin 14, ((datum j).1 : ℝ) * (∑ t ∈ S, (hits j t : ℝ) * price t) := by
      apply Finset.sum_le_sum
      intro j _
      simpa only [mul_one] using
        (mul_le_mul_of_nonneg_left (cover j) (show (0 : ℝ) ≤ (datum j).1 by positivity))
    _ = ∑ t ∈ S, (∑ j : Fin 14, ((datum j).1 : ℝ) * (hits j t : ℝ)) * price t := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    _ ≤ _ := Finset.sum_le_sum fun t ht =>
      mul_le_mul_of_nonneg_right (hload t) (nonneg t ht)

end EighthMesh



end Problem

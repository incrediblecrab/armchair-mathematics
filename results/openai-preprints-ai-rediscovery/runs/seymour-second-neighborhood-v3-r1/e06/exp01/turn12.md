```lean
namespace TwoDeletionExample

open _root_.Problem.Problem (signedNeighbor)

abbrev V := Fin 14

def G (i j : V) : Bool :=
  decide ((i.val / 7 = j.val / 7 ∧
      (j.val % 7 = (i.val + 1) % 7 ∨ (i.val % 7 = 0 ∧ j.val % 7 = 3))) ∨
    (i.val / 7 ≠ j.val / 7 ∧ j.val % 7 = 4 ∧
      (i.val % 7 = 1 ∨ i.val % 7 = 3 ∨ i.val % 7 = 5 ∨ i.val % 7 = 6)))

def d (b : Bool) : V := if b then 4 else 11
def v (b : Bool) : V := if b then 11 else 4
def cut (b : Bool) (i j : V) : Bool := decide (i ≠ d b ∧ j ≠ d b) && G i j

def entry (f : V → V → Bool) (i j : V) : ℤ :=
  if f i j = true then 1
  else if j ≠ i ∧ ∃ k, f i k = true ∧ f k j = true then -1 else 0

theorem entry_eq_signed (f : V → V → Bool) (i j : V) :
    entry f i j = signedNeighbor (fun a b => f a b = true) i j := by
  classical
  by_cases he : f i j = true
  · simp [signedNeighbor, firstNeighbors, secondNeighbors, entry, he]
  · by_cases hp : j ≠ i ∧ ∃ k, f i k = true ∧ f k j = true <;>
      simp [signedNeighbor, firstNeighbors, secondNeighbors, entry, he, hp]

set_option maxHeartbeats 0 in
theorem oriented : IsOriented (fun i j => G i j = true) := by
  constructor
  · intro i
    fin_cases i <;> decide
  · intro i j
    fin_cases i <;> fin_cases j <;> decide

def row (M : V → V → ℤ) (x : V → ℤ) (i : V) := ∑ j, M i j * x j
def col (M : V → V → ℤ) (y : V → ℤ) (j : V) := ∑ i, y i * M i j

def swap (b : Bool) (i : V) : V :=
  if b then ⟨(i.val + 7) % 14, Nat.mod_lt _ (by decide)⟩ else i

def x (b : Bool) (i : V) : ℤ :=
  ![6,3,3,2,1,0,7,4,2,2,2,0,0,4] (swap b i)

def w (b : Bool) (i : V) : ℤ :=
  ![8,4,4,12,2,10,0,42,21,21,12,0,0,51] (swap b i)

def ray (b : Bool) (i : V) : ℤ := if (swap b i).val < 7 then 1 else 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem prices (b : Bool) (i : V) :
    0 ≤ x b i ∧ 0 ≤ w b i ∧
    (i ≠ d b → 1 ≤ row (entry (cut b)) (x b) i + (if i = v b then 8 else 0)) ∧
    (i ≠ d b → 1 ≤ row (entry (cut b)) (w b) i + entry G i (d b) * 9) := by
  cases b <;> fin_cases i <;> decide

private theorem bound (N : V → V → ℤ) (h : V) (x y p : V → ℤ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hz : y h = 0)
    (hd : ∀ j, col N y j ≤ 0)
    (hp : ∀ i, i ≠ h → 1 ≤ row N x i + p i) :
    (∑ i, y i) ≤ ∑ i, y i * p i := by
  have hc : (∑ i, y i * row N x i) ≤ 0 := calc
    _ = ∑ j, col N y j * x j := by
      simp only [row, col, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    _ ≤ 0 := Finset.sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (hd j) (hx j)
  have he : (∑ i, y i) ≤ ∑ i, y i * (row N x i + p i) := by
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i = h
    · simp [hi, hz]
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left (hp i hi) (hy i)
  simp only [mul_add, Finset.sum_add_distrib] at he
  linarith

theorem forced_and_single_separated (b : Bool) (y : V → ℤ)
    (hy : ∀ i, 0 ≤ y i) (hz : y (d b) = 0)
    (hd : ∀ j, col (entry (cut b)) y j ≤ 0) :
    (∑ i, y i) ≤ y (v b) * 8 ∧
    (∑ i, y i) ≤ col (entry G) y (d b) * 9 := by
  constructor
  · have H := bound (entry (cut b)) (d b) (x b) y
      (fun i => if i = v b then 8 else 0) (fun i => (prices b i).1) hy hz hd
      (fun i => (prices b i).2.2.1)
    simpa [mul_ite] using H
  · have H := bound (entry (cut b)) (d b) (w b) y
      (fun i => entry G i (d b) * 9) (fun i => (prices b i).2.1) hy hz hd
      (fun i => (prices b i).2.2.2)
    simpa only [col, Finset.sum_mul, mul_assoc] using H

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem two_rays (b : Bool) (j : V) :
    ray b (d b) = 0 ∧ ray b (v b) = 1 ∧ 0 ≤ ray b j ∧
    col (entry (cut b)) (ray b) j ≤ 0 ∧
    col (entry G) (ray b) (d b) = 1 ∧ col (entry G) (ray b) (v b) = -1 ∧
    col (entry G) (ray false) j + col (entry G) (ray true) j ≤ 0 := by
  cases b <;> fin_cases j <;> decide

end TwoDeletionExample
```

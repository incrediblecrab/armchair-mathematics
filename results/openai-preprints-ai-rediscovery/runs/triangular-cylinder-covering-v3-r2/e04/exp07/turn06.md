```lean
namespace RepairDual

def edgeRows : List (List ℤ) :=
  [[16,8,24,-6,-78,-58,-45,-34,-16,-6,-16,-16,-16],
   [0,6,-4,-44,-13,0,0,10,0,0,0],
   [32,30,1,-16,-32,-22,-32,-32,-32],
   [57,28,-18,0,8,8,8],
   [78,132,130,148,172],
   [166,174,210],
   [278]]

def edgeNode (i j : ℕ) : ℤ :=
  (edgeRows.getD (min i j) []).getD (max i j - min i j) 0

def midNode (i j : ℕ) : ℤ :=
  if i = 5 ∧ j = 5 then 42
  else if min i j = 5 ∧ max i j = 6 then 66
  else if i = 6 ∧ j = 6 then 114 else 0

-- q times the interpolant at (x/q,y/q).
def interp (mainDiag : Bool) (node : ℕ → ℕ → ℤ) (q x y : ℕ) : ℤ :=
  let i := x / q
  let j := y / q
  let f := x % q
  let g := y % q
  let t := if mainDiag then min f g else f + g - q
  ((q + t - f - g : ℕ) : ℤ) * node i j +
    ((f - t : ℕ) : ℤ) * node (i+1) j +
    ((g - t : ℕ) : ℤ) * node i (j+1) +
    (t : ℤ) * node (i+1) (j+1)

def edgeSum (q a b c d : ℕ) : ℤ :=
  let e := interp false edgeNode q
  e a b + e a c + e a d + e b c + e b d + e c d

def midSum (q a b c d : ℕ) : ℤ :=
  let fold := fun t : ℕ => min t (12*q-t)
  let x := fold (a+b)
  let y := fold (a+c)
  let z := fold (a+d)
  let m := interp true midNode q
  m x y + m x z + m y z

def gridCheck (q : ℕ) : Bool :=
  let n := 12*q
  (List.range (n/4+1)).all fun a =>
    (List.range (n/3+1)).all fun b =>
      (List.range (n/2+1)).all fun c =>
        if a ≤ b ∧ b ≤ c ∧ a+b+c+c ≤ n then
          decide (edgeSum q a b c (n-a-b-c) ≤ midSum q a b c (n-a-b-c))
        else true

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked : gridCheck 3 = true ∧ gridCheck 4 = true := by decide

theorem vertex_bound (q a b c d : ℕ) (hq : q = 3 ∨ q = 4)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hs : a+b+c+d = 12*q) :
    edgeSum q a b c d ≤ midSum q a b c d := by
  have h : gridCheck q = true := by
    rcases hq with rfl | rfl
    · exact checked.1
    · exact checked.2
  simp only [gridCheck, List.all_eq_true, List.mem_range] at h
  have hv := h a (by omega) b (by omega) c (by omega)
  have hc : a+b+c+c ≤ 12*q := by omega
  have hd : 12*q-a-b-c = d := by omega
  simpa [hab, hbc, hc, hd] using hv

-- Integrate a product of two affine functions on a unit grid triangle.
-- This is 24 times its integral (the triangle area is 1/2).
def triangleProduct (a b c x y z : ℤ) : ℤ :=
  (a+b+c)*(x+y+z) + a*x+b*y+c*z

def edgeIntegral : ℤ :=
  ((List.range 12).map fun i =>
    ((List.range (12-i)).map fun j =>
      let ell := fun x y : ℕ =>
        let l := 12-x-y
        ((l + (if max i j < 6 then min l (x+y) else 0) : ℕ) : ℤ)
      let e := edgeNode
      triangleProduct (e i j) (e (i+1) j) (e i (j+1))
        (ell i j) (ell (i+1) j) (ell i (j+1)) +
      (if i+j < 11 then
        triangleProduct (e (i+1) (j+1)) (e (i+1) j) (e i (j+1))
          (ell (i+1) (j+1)) (ell (i+1) j) (ell i (j+1))
       else 0)).sum).sum

-- Six times the integral on the unfolded [0,12]^2.
def midIntegral : ℤ :=
  ((List.range 6).map fun i =>
    ((List.range 6).map fun j =>
      4 * (2*midNode i j + midNode (i+1) j + midNode i (j+1) +
        2*midNode (i+1) (j+1))).sum).sum

theorem separator_integrals : edgeIntegral = 60660 ∧ midIntegral = 3504 := by decide

theorem separator_strict : 1 / Real.sqrt 2 < (1685 / 2336 : ℝ) := by
  have hp := Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)
  rw [div_lt_iff₀ hp]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    mul_self_nonneg (Real.sqrt 2 - 2336/1685),
    mul_pos hp (by norm_num : (0 : ℝ) < 1)]

end RepairDual
```

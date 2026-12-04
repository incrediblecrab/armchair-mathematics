```lean
noncomputable section

def hlRow8 : ℕ → ℝ × ℝ × ℝ × ℝ
  | 0 => (30, -10, -10, 30)
  | 1 => (30, 10, -10, 30)
  | 2 => (15, 5, -5, 15)
  | 3 => (10, 10, 10, 10)
  | 4 => (0, 2, 0, 2)
  | 5 => (-10, 10, -10, 10)
  | 6 => (-15, 5, 5, 15)
  | 7 => (-30, 10, 10, 30)
  | 8 => (-30, -10, 10, 30)
  | _ => (0, 0, 0, 0)

def hlDot8 (t : ℕ) (m h p : ℝ) : ℝ :=
  (hlRow8 t).1 * m + (hlRow8 t).2.1 * h + (hlRow8 t).2.2.1 * p

theorem hl_row8_point (m h p : ℝ)
    (hf : ∀ e d : Bool, sign e * (2*h) + sign d * (2*m+2*p) ≤ 2 ∧
                         sign e * (2*h) + sign d * (3*(2*m)-2*p) ≤ 6)
    (t : ℕ) (ht : t < 9) :
    hlDot8 t m h p ≤ (hlRow8 t).2.2.2 := by
  have a := hf false false
  have b := hf false true
  have c := hf true false
  have d := hf true true
  norm_num [sign] at a b c d
  interval_cases t <;> norm_num [hlDot8, hlRow8] <;> linarith (config := {splitHypotheses := true})

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem hl_cert8_transform (v l : ℕ → ℝ)
    (hd : ∀ z : ℝ, (∑ t ∈ Finset.range 9, v t * ((1-z)^t * (1+z)^(8-t))) =
      (2:ℝ)^8 * ∑ t ∈ Finset.range 9, l t * z^t) :
    (∑ t ∈ Finset.range 9, (hlRow8 t).1 * v t) = 1120*l 1 - 160*l 7 ∧
    (∑ t ∈ Finset.range 9, (hlRow8 t).2.1 * v t) = 1680*l 0 - 48*l 4 - 880*l 8 ∧
    (∑ t ∈ Finset.range 9, (hlRow8 t).2.2.1 * v t) = -160*l 3 + 160*l 5 - 320*l 7 := by
  have n4 := hd (-4)
  have n3 := hd (-3)
  have n2 := hd (-2)
  have n1 := hd (-1)
  have z0 := hd 0
  have p1 := hd 1
  have p2 := hd 2
  have p3 := hd 3
  have p4 := hd 4
  norm_num [hlRow8, Finset.sum_range_succ] at n4 n3 n2 n1 z0 p1 p2 p3 p4 ⊢
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (253*n4 - 2694*n3 + 14126*n2 - 56462*n1 + 56462*p1 - 14126*p2 + 2694*p3 - 253*p4) / 16128
  · linear_combination (-101*n4 + 1228*n3 - 7868*n2 + 22036*n1 + 2086210*z0 + 22036*p1 - 7868*p2 + 1228*p3 - 101*p4) / 322560
  · linear_combination (65*n4 - 642*n3 + 2758*n2 - 3850*n1 + 3850*p1 - 2758*p2 + 642*p3 - 65*p4) / 16128

end
```

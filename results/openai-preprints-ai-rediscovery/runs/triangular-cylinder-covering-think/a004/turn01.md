```lean
theorem tetra_median_sheet_octant (ε : Fin 3 → ℝ) (hε : ∀ i, |ε i| = 1) :
    ∃ o p q : Fin 3 → ℝ,
      (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s + t ≤ 1 →
        let z := o + s • p + t • q
        |z 0| ≤ 1 - z 2 ∧ |z 1| ≤ z 2) ∧
      ∀ v : Fin 3 → ℝ, |(Matrix.of ![p, q, v]).det| =
        |ε 0 * v 0 + ε 1 * v 1 + 2 * ε 2 * v 2| := by
  -- Pick one endpoint of each of the two opposite horizontal edges.
  -- The third vertex is the midpoint of the two unchosen endpoints.
  let h := ε 0 * ε 2
  let k := -(ε 1 * ε 2)
  let o : Fin 3 → ℝ := ![h, 0, 0]
  let p : Fin 3 → ℝ := ![-h, k, 1]
  let q : Fin 3 → ℝ := ![-(3*h/2), -k/2, 1/2]
  have hh : |h| = 1 := by simp [h, abs_mul, hε]
  have hk : |k| = 1 := by simp [k, abs_mul, hε]
  refine ⟨o, p, q, ?_, ?_⟩
  · intro s t hs ht hst
    change |h + s * (-h) + t * (-(3*h/2))| ≤
        1 - (0 + s*1 + t*(1/2)) ∧
      |0 + s*k + t*(-k/2)| ≤ 0 + s*1 + t*(1/2)
    rw [show h + s * (-h) + t * (-(3*h/2)) = h*(1-s-3*t/2) by ring,
      show 0 + s*k + t*(-k/2) = k*(s-t/2) by ring]
    simp only [abs_mul, hh, hk, one_mul, abs_le]
    constructor <;> constructor <;> linarith
  · intro v
    have hdet : (Matrix.of ![p, q, v]).det =
        k*v 0 - h*v 1 + 2*h*k*v 2 := by
      norm_num [Matrix.det_fin_three, p, q] <;> ring
    have hsq (i : Fin 3) : (ε i)^2 = 1 := by
      rw [← sq_abs, hε i]
      norm_num
    have he : k*v 0 - h*v 1 + 2*h*k*v 2 =
        (-(ε 0 * ε 1 * ε 2)) *
          (ε 0 * v 0 + ε 1 * v 1 + 2 * ε 2 * v 2) := by
      dsimp only [h, k]
      linear_combination
        (ε 1 * ε 2 * v 0) * hsq 0 + (ε 0 * ε 2 * v 1) * hsq 1
    rw [hdet, he, abs_mul]
    simp [abs_mul, hε]
```

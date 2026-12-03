```lean
def pencilSwitch {n : ℕ} (e : Cube n) : Cube n ≃ Cube n where
  toFun x i := if e i then x i else !(x i)
  invFun x i := if e i then x i else !(x i)
  left_inv x := by funext i; cases h : e i <;> simp [h]
  right_inv x := by funext i; cases h : e i <;> simp [h]

def pencilSpin {n : ℕ} (e x : Cube n) (i : Fin n) : ℝ :=
  cubeCoord (pencilSwitch e x) i

theorem pencilSpin_eq {n : ℕ} (e x : Cube n) (i : Fin n) :
    pencilSpin e x i = if x i = e i then 1 else -1 := by
  change (if (if e i then x i else !(x i)) then (1 : ℝ) else -1) = _
  cases e i <;> cases x i <;> rfl

theorem pencilFlip_twice {n : ℕ} (i : Fin n) (x : Cube n) :
    flipAt i (flipAt i x) = x := by
  funext j
  by_cases h : j = i
  · subst j; simp [flipAt]
  · simp [flipAt, h]

def pencilFlipEquiv {n : ℕ} (i : Fin n) : Cube n ≃ Cube n where
  toFun := flipAt i
  invFun := flipAt i
  left_inv := pencilFlip_twice i
  right_inv := pencilFlip_twice i

theorem pencilSpin_flip {n : ℕ} (e x : Cube n) (i : Fin n) :
    pencilSpin e (flipAt i x) i = -pencilSpin e x i := by
  simp only [pencilSpin_eq, flipAt, Function.update_self]
  cases x i <;> cases e i <;> norm_num

theorem pencil_absSum {n : ℕ} (e : Cube n) :
    (∑ x : Cube n, |∑ i : Fin n, pencilSpin e x i|) ≤
      (2 : ℝ)^n * Real.sqrt (n : ℝ) := by
  classical
  let S := fun x : Cube n => ∑ i : Fin n, cubeCoord x i
  change (∑ x : Cube n, |S (pencilSwitch e x)|) ≤ _
  rw [(pencilSwitch e).sum_comp (fun x => |S x|)]
  by_cases hn : n = 0
  · subst n; simp [S]
  have h2 := (block_even_moments n).1 (0 : ℝ)
  have hm : (∑ x : Cube n, (S x)^2) / (2 : ℝ)^n = n := by
    simpa [S, blockMoment] using h2
  have hs := (div_eq_iff (by positivity : (2 : ℝ)^n ≠ 0)).mp hm
  have hc : (∑ _x : Cube n, (n : ℝ)) = (2 : ℝ)^n * n := by
    simp [Cube, nsmul_eq_mul]
  have hr : 0 < Real.sqrt (n : ℝ) :=
    Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hn)
  have hr2 := Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have bound (x : Cube n) : |S x| * (2 * Real.sqrt n) ≤ (S x)^2 + n := by
    nlinarith only [sq_nonneg (|S x| - Real.sqrt n), sq_abs (S x), hr2]
  apply (mul_le_mul_iff_of_pos_right (show 0 < 2 * Real.sqrt (n : ℝ) by positivity)).mp
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ x : Cube n, ((S x)^2 + n) := Finset.sum_le_sum fun x _ => bound x
    _ = _ := by
      rw [Finset.sum_add_distrib, hs, hc, show (2 : ℝ)^n * Real.sqrt n *
        (2 * Real.sqrt n) = (2 : ℝ)^n * (Real.sqrt n)^2 * 2 by ring, hr2]
      ring
```

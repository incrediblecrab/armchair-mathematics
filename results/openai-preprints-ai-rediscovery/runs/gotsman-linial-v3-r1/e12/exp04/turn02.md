```lean
theorem lr_edge_flux (a b d x : ℝ) (hx : x = 1 ∨ x = -1)
    (hab : a - b = 2*x*d) :
    2 * (if thresholdSign a ≠ thresholdSign b then (1 : ℝ) else 0) =
      (thresholdSign a - thresholdSign b) * x * thresholdSign d := by
  rcases hx with rfl | rfl <;>
    by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b <;> by_cases hd : 0 ≤ d <;>
    norm_num [thresholdSign, ha, hb, hd] <;> linarith

theorem lr_diag_dom (a d m x : ℝ) (hx : x = 1 ∨ x = -1) :
    (thresholdSign a + thresholdSign m) * x * thresholdSign d ≤
      (thresholdSign a + thresholdSign m) * x * thresholdSign (d + m*x) := by
  rcases hx with rfl | rfl <;>
    simp only [thresholdSign, mul_one, mul_neg_one] <;>
    split_ifs <;> norm_num <;> linarith

theorem lr_paired_flux (a b d m x : ℝ) (hx : x = 1 ∨ x = -1)
    (hab : a - b = 2*x*d) :
    2 * (if thresholdSign a ≠ thresholdSign b then (1 : ℝ) else 0) ≤
      (thresholdSign a + thresholdSign m) * x * thresholdSign (d + m*x) +
      (thresholdSign b + thresholdSign m) * (-x) * thresholdSign (d + m*(-x)) := by
  have hneg : -x = 1 ∨ -x = -1 := by rcases hx with rfl | rfl <;> norm_num
  rw [lr_edge_flux a b d x hx hab]
  calc
    _ = (thresholdSign a + thresholdSign m) * x * thresholdSign d +
        (thresholdSign b + thresholdSign m) * (-x) * thresholdSign d := by ring
    _ ≤ _ := add_le_add (lr_diag_dom a d m x hx) (lr_diag_dom b d m (-x) hneg)

theorem lr_flip_flip {n : ℕ} (i : Fin n) (x : Cube n) :
    flipAt i (flipAt i x) = x := by
  funext j
  by_cases h : j = i
  · subst j
    simp [flipAt]
  · simp [flipAt, h]

def lrFlipPerm {n : ℕ} (i : Fin n) : Cube n ≃ Cube n where
  toFun := flipAt i
  invFun := flipAt i
  left_inv := lr_flip_flip i
  right_inv := lr_flip_flip i

theorem lr_coord_flip {n : ℕ} (i : Fin n) (x : Cube n) :
    cubeCoord (flipAt i x) i = -cubeCoord x i := by
  cases h : x i <;> simp [cubeCoord, flipAt, h]

theorem lr_coordinate_bound {n : ℕ} (q g : Cube n → ℝ) (i : Fin n) (m : ℝ)
    (hdiff : ∀ x, q x - q (flipAt i x) =
      2 * cubeCoord x i * (g x - m * cubeCoord x i))
    (hflip : ∀ x, g (flipAt i x) = g x - 2*m*cubeCoord x i) :
    ((sensitiveVertices (fun x => thresholdSign (q x)) i).card : ℝ) ≤
      ∑ x : Cube n,
        (thresholdSign (q x) + thresholdSign m) * cubeCoord x i * thresholdSign (g x) := by
  classical
  let F (x : Cube n) :=
    (thresholdSign (q x) + thresholdSign m) * cubeCoord x i * thresholdSign (g x)
  have pair (x : Cube n) :
      2 * (if thresholdSign (q x) ≠ thresholdSign (q (flipAt i x)) then (1 : ℝ) else 0)
        ≤ F x + F (flipAt i x) := by
    have hx : cubeCoord x i = 1 ∨ cubeCoord x i = -1 := by
      cases h : x i <;> simp [cubeCoord, h]
    have h := lr_paired_flux (q x) (q (flipAt i x))
      (g x - m*cubeCoord x i) m (cubeCoord x i) hx (hdiff x)
    have h₁ : g x - m*cubeCoord x i + m*cubeCoord x i = g x := by ring
    have h₂ : g x - m*cubeCoord x i + m*(-cubeCoord x i) = g (flipAt i x) := by
      rw [hflip]
      ring
    rw [h₁, h₂] at h
    simpa only [F, lr_coord_flip] using h
  have total := Finset.sum_le_sum (s := (Finset.univ : Finset (Cube n))) (fun x _ => pair x)
  have perm : (∑ x : Cube n, F (flipAt i x)) = ∑ x : Cube n, F x :=
    Equiv.sum_comp (lrFlipPerm i) F
  rw [← Finset.mul_sum, Finset.sum_add_distrib, perm] at total
  have cnt : (∑ x : Cube n,
      if thresholdSign (q x) ≠ thresholdSign (q (flipAt i x)) then (1 : ℝ) else 0) =
      ((sensitiveVertices (fun x => thresholdSign (q x)) i).card : ℝ) := by
    rw [← Finset.sum_filter]
    simp [sensitiveVertices]
  rw [cnt] at total
  change _ ≤ ∑ x : Cube n, F x
  linarith only [total]

noncomputable def lrOrient {n : ℕ} (m : Fin n → ℝ) (x : Cube n) : Cube n :=
  fun i => if 0 ≤ m i then x i else !(x i)

theorem lr_orient_twice {n : ℕ} (m : Fin n → ℝ) (x : Cube n) :
    lrOrient m (lrOrient m x) = x := by
  funext i
  by_cases h : 0 ≤ m i <;> simp [lrOrient, h]

noncomputable def lrOrientEquiv {n : ℕ} (m : Fin n → ℝ) : Cube n ≃ Cube n where
  toFun := lrOrient m
  invFun := lrOrient m
  left_inv := lr_orient_twice m
  right_inv := lr_orient_twice m

theorem lr_coord_orient {n : ℕ} (m : Fin n → ℝ) (x : Cube n) (i : Fin n) :
    cubeCoord (lrOrient m x) i = thresholdSign (m i) * cubeCoord x i := by
  by_cases h : 0 ≤ m i <;> cases h' : x i <;>
    simp [lrOrient, cubeCoord, thresholdSign, h, h']

theorem lr_sign_mul_le_abs (a t : ℝ) : thresholdSign a * t ≤ |t| := by
  by_cases h : 0 ≤ a
  · rw [thresholdSign, if_pos h, one_mul]
    exact le_abs_self _
  · rw [thresholdSign, if_neg h, neg_one_mul]
    exact neg_le_abs _

theorem lr_width_bound {n : ℕ} (q : Cube n → ℝ) (g : Fin n → Cube n → ℝ)
    (m : Fin n → ℝ) (U : Cube n → ℝ)
    (hdiff : ∀ i x, q x - q (flipAt i x) =
      2 * cubeCoord x i * (g i x - m i * cubeCoord x i))
    (hflip : ∀ i x, g i (flipAt i x) = g i x - 2*m i*cubeCoord x i)
    (hU : ∀ x y, |∑ i : Fin n, cubeCoord x i * thresholdSign (g i y)| ≤ U x) :
    averageSensitivity (fun x => thresholdSign (q x)) ≤
      (2 * ∑ x : Cube n, U x) / (2 : ℝ)^n := by
  classical
  have point (x : Cube n) :
      (∑ i : Fin n, (thresholdSign (q x) + thresholdSign (m i)) *
        cubeCoord x i * thresholdSign (g i x)) ≤ U x + U (lrOrient m x) := by
    calc
      _ = thresholdSign (q x) * (∑ i : Fin n, cubeCoord x i * thresholdSign (g i x)) +
          ∑ i : Fin n, cubeCoord (lrOrient m x) i * thresholdSign (g i x) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [lr_coord_orient]
        ring
      _ ≤ _ := add_le_add ((lr_sign_mul_le_abs _ _).trans (hU x x))
        ((le_abs_self _).trans (hU (lrOrient m x) x))
  have hc := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
    (fun i _ => lr_coordinate_bound q (g i) i (m i) (hdiff i) (hflip i))
  rw [Finset.sum_comm] at hc
  have ht := Finset.sum_le_sum (s := (Finset.univ : Finset (Cube n))) (fun x _ => point x)
  have perm : (∑ x : Cube n, U (lrOrient m x)) = ∑ x : Cube n, U x :=
    Equiv.sum_comp (lrOrientEquiv m) U
  rw [Finset.sum_add_distrib, perm] at ht
  unfold averageSensitivity
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [hc.trans ht]
```

```lean
noncomputable section

private def rgSum {n : ℕ} (a : Fin n → ℝ) (x : Cube n) : ℝ :=
  ∑ i, a i * cubeCoord x i

private def rgMax : {n : ℕ} → (Fin n → ℝ) → Cube n → ℝ
  | 0, _, _ => 0
  | n+1, a, x =>
    max (rgMax (n := n) (fun i => a i.succ) (fun i => x i.succ)) |rgSum a x|

private def rgPick {n : ℕ} (a : Fin n → ℝ) (k : ℕ) (x : Cube n) : ℝ :=
  ∑ i, if k ≤ i.val then a i * cubeCoord x i else 0

private theorem rgSplit {n : ℕ} (v : Cube (n+1) → ℝ) :
    (∑ z, v z) = (∑ x : Cube n, v (Fin.cons false x)) +
      ∑ x : Cube n, v (Fin.cons true x) := by
  rw [← (blockSplitCube n).sum_comp v, Fintype.sum_prod_type, Fintype.sum_bool] <;>
    first | rfl | exact add_comm _ _

private theorem rgSumCons {n : ℕ} (a : Fin (n+1) → ℝ) (b : Bool) (x : Cube n) :
    rgSum a (Fin.cons b x) =
      (if b then a 0 else -a 0) + rgSum (fun i : Fin n => a i.succ) x := by
  unfold rgSum
  rw [Fin.sum_univ_succ]
  cases b <;> simp [cubeCoord]

private theorem rgMaxNN {n : ℕ} (a : Fin n → ℝ) (x : Cube n) : 0 ≤ rgMax a x := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact (abs_nonneg _).trans (le_max_right _ _)

private theorem rgPickLe {n : ℕ} (a : Fin n → ℝ) (k : ℕ) (x : Cube n) :
    |rgPick a k x| ≤ rgMax a x := by
  induction n generalizing k with
  | zero => simp [rgPick, rgMax]
  | succ n ih =>
    cases k with
    | zero =>
      simpa [rgPick, rgSum, rgMax] using
        (le_max_right (rgMax (fun i : Fin n => a i.succ) (fun i => x i.succ)) |rgSum a x|)
    | succ k =>
      apply le_trans _ (le_max_left _ _)
      simpa [rgPick, Fin.sum_univ_succ, cubeCoord] using
        ih (fun i : Fin n => a i.succ) k (fun i => x i.succ)

private theorem rgSecond {n : ℕ} (a : Fin n → ℝ) :
    (∑ x : Cube n, (rgSum a x)^2) = (2 : ℝ)^n * ∑ i, (a i)^2 := by
  induction n with
  | zero => simp [rgSum]
  | succ n ih =>
    rw [rgSplit (fun x => (rgSum a x)^2)]
    simp_rw [rgSumCons]
    simp only [Bool.false_eq_true, if_false, if_true, ← Finset.sum_add_distrib]
    let t := fun i : Fin n => a i.succ
    have pair (x : Cube n) : (-a 0 + rgSum t x)^2 + (a 0 + rgSum t x)^2 =
        2*(a 0)^2 + 2*(rgSum t x)^2 := by ring
    change (∑ x : Cube n, ((-a 0 + rgSum t x)^2 + (a 0 + rgSum t x)^2)) = _
    simp_rw [pair]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ih t, Fin.sum_univ_succ, pow_succ]
    simp [Cube, Fintype.card_pi, t] <;> ring

private def rgPotential (m s : ℝ) : ℝ := m^2 - 2*m*|s|

private theorem rgStep (m s a : ℝ) (hm : 0 ≤ m) :
    rgPotential (max m |s-a|) (s-a) + rgPotential (max m |s+a|) (s+a) ≤
      2 * rgPotential m s := by
  have one (v : ℝ) : rgPotential (max m |v|) v ≤ rgPotential m v := by
    rcases le_total m |v| with h | h
    · rw [max_eq_right h]
      unfold rgPotential
      nlinarith only [sq_nonneg (m-|v|)]
    · rw [max_eq_left h]
  have h : 2*|s| ≤ |s-a| + |s+a| := by
    calc
      _ = |(s-a)+(s+a)| := by
        rw [show (s-a)+(s+a) = 2*s by ring, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      _ ≤ _ := abs_add_le _ _
  apply (add_le_add (one _) (one _)).trans
  unfold rgPotential
  nlinarith only [mul_le_mul_of_nonneg_left h hm]

private theorem rgPotentialSum {n : ℕ} (a : Fin n → ℝ) :
    (∑ x : Cube n, rgPotential (rgMax a x) (rgSum a x)) ≤ 0 := by
  induction n with
  | zero => simp [rgMax, rgSum, rgPotential]
  | succ n ih =>
    let t := fun i : Fin n => a i.succ
    rw [rgSplit (fun x => rgPotential (rgMax a x) (rgSum a x)), ← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ x : Cube n, 2 * rgPotential (rgMax t x) (rgSum t x) := by
        apply Finset.sum_le_sum
        intro x _
        simpa [rgMax, rgSumCons, t, sub_eq_neg_add, add_comm] using
          rgStep (rgMax t x) (rgSum t x) (a 0) (rgMaxNN t x)
      _ ≤ 0 := by rw [← Finset.mul_sum]; linarith only [ih t]

private theorem rgSelection {n : ℕ} (a : Fin n → ℝ) (K : Cube n → ℕ) :
    (∑ x : Cube n, |rgPick a (K x) x|) ≤
      2 * (2 : ℝ)^n * Real.sqrt (∑ i, (a i)^2) := by
  let M := rgMax a
  let S := rgSum a
  have hp := rgPotentialSum a
  have hsq : (∑ x : Cube n, (M x)^2) ≤ 4*((2 : ℝ)^n * ∑ i, (a i)^2) := by
    have hh : (∑ x : Cube n, (M x)^2) ≤
        ∑ x : Cube n, (2 * rgPotential (M x) (S x) + 4*(S x)^2) := by
      apply Finset.sum_le_sum
      intro x _
      unfold rgPotential
      nlinarith only [sq_nonneg (M x - 2*|S x|), sq_abs (S x)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hh
    dsimp only [M, S] at hh ⊢
    rw [rgSecond] at hh
    linarith only [hh, hp]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Cube n))
    (fun _ => (1 : ℝ)) M
  have hcard : (Fintype.card (Cube n) : ℝ) = (2 : ℝ)^n := by simp [Cube, Fintype.card_pi]
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, hcard] at hcs
  apply (Finset.sum_le_sum (fun x _ => rgPickLe a (K x) x)).trans
  change (∑ x : Cube n, M x) ≤ _
  apply (sq_le_sq₀ (Finset.sum_nonneg fun x _ => rgMaxNN a x) (by positivity)).mp
  have hv := mul_le_mul_of_nonneg_left hsq (show 0 ≤ (2 : ℝ)^n by positivity)
  have he := Real.sq_sqrt (Finset.sum_nonneg (s := Finset.univ) (fun i _ => sq_nonneg (a i)))
  nlinarith only [hcs, hv, he,
    congrArg (fun z : ℝ => (2 : ℝ)^n * (2 : ℝ)^n * z) he]

def rgGate {n : ℕ} (K : Cube n → ℕ) (i : Fin n) (x : Cube n) : ℝ :=
  if K x ≤ i.val then 1 else 0

private theorem rgGateSum {n : ℕ} (a : Fin n → ℝ) (K : Cube n → ℕ) (x : Cube n) :
    (∑ i, a i * cubeCoord x i * rgGate K i x) = rgPick a (K x) x := by
  unfold rgPick
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : K x ≤ i.val <;> simp [rgGate, h]

/-- A nested family of coordinate-specific cuts, evaluated at the positive
endpoint of each edge rather than at one common vertex. `K` need not be
linear or symmetric. Each cut only needs to be monotone on its own edges,
with an orientation `e i` that can vary with the coordinate. -/
theorem nestedEndpointFlux {n : ℕ} (a e : Fin n → ℝ) (K : Cube n → ℕ)
    (he : ∀ i, e i = 1 ∨ e i = -1)
    (hmono : ∀ (i : Fin n) (x : Cube n),
      |rgGate K i (Function.update x i true) - rgGate K i x| =
        e i * (rgGate K i (Function.update x i true) - rgGate K i x)) :
    (∑ x : Cube n, |∑ i, a i * cubeCoord x i * rgGate K i (Function.update x i true)|) ≤
      4 * (2 : ℝ)^n * Real.sqrt (∑ i, (a i)^2) := by
  classical
  let g := rgGate K
  let U (i : Fin n) (x : Cube n) := g i (Function.update x i true)
  let c (i : Fin n) := |a i| * e i
  have back (i : Fin n) (x : Cube n) : flipAt i (flipAt i x) = x := by
    funext j
    by_cases h : j = i <;> simp [flipAt, h]
  have zero (i : Fin n) : (∑ x : Cube n, c i * cubeCoord x i * U i x) = 0 := by
    let π : Cube n ≃ Cube n := ⟨flipAt i, flipAt i, back i, back i⟩
    have hi (x : Cube n) : U i (flipAt i x) = U i x := by
      dsimp only [U]
      congr 1
      funext j
      by_cases h : j = i <;> simp [Function.update, flipAt, h]
    have hn (x : Cube n) : cubeCoord (flipAt i x) i = -cubeCoord x i := by
      cases h : x i <;> simp [cubeCoord, flipAt, h]
    have hh := π.sum_comp (fun x => c i * cubeCoord x i * U i x)
    change (∑ x : Cube n, c i * cubeCoord (flipAt i x) i * U i (flipAt i x)) = _ at hh
    simp_rw [hi, hn, mul_neg, neg_mul, Finset.sum_neg_distrib] at hh
    linarith only [hh]
  have diff (i : Fin n) (x : Cube n) :
      |a i * cubeCoord x i * (U i x - g i x)| =
        c i * cubeCoord x i * g i x - c i * cubeCoord x i * U i x := by
    cases hx : x i with
    | false =>
      have hm : |U i x - g i x| = e i * (U i x - g i x) := hmono i x
      rw [abs_mul, hm]
      simp [cubeCoord, hx, c] <;> ring
    | true =>
      have h : Function.update x i true = x := by
        funext j
        by_cases hj : j = i <;> simp [Function.update, hj, hx]
      have h' : U i x = g i x := by simp only [U, h]
      simp [h']
  have cost : (∑ x : Cube n, ∑ i, |a i * cubeCoord x i * (U i x - g i x)|) =
      ∑ x : Cube n, rgPick c (K x) x := by
    simp_rw [diff, Finset.sum_sub_distrib]
    have hz : (∑ x : Cube n, ∑ i, c i * cubeCoord x i * U i x) = 0 := by
      rw [Finset.sum_comm]
      simp [zero]
    simp only [hz, sub_zero, g, rgGateSum]
  have point (x : Cube n) :
      |∑ i, a i * cubeCoord x i * U i x| ≤
        |rgPick a (K x) x| + ∑ i, |a i * cubeCoord x i * (U i x - g i x)| := by
    have eqn : (∑ i, a i * cubeCoord x i * U i x) =
        rgPick a (K x) x + ∑ i, a i * cubeCoord x i * (U i x - g i x) := by
      rw [← rgGateSum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [g]
      ring
    rw [eqn]
    exact (abs_add_le _ _).trans (add_le_add_left (Finset.abs_sum_le_sum_abs _ _) _)
  have hc : ∀ i, (c i)^2 = (a i)^2 := by
    intro i
    rcases he i with h | h <;> simp [c, h, sq_abs]
  have hbound := Finset.sum_le_sum (fun (x : Cube n) (_ : x ∈ Finset.univ) => point x)
  rw [Finset.sum_add_distrib, cost] at hbound
  have h₁ := rgSelection a K
  have h₂ := rgSelection c K
  simp_rw [hc] at h₂
  have h₃ : (∑ x : Cube n, rgPick c (K x) x) ≤ ∑ x : Cube n, |rgPick c (K x) x| :=
    Finset.sum_le_sum fun x _ => le_abs_self _
  change (∑ x : Cube n, |∑ i, a i * cubeCoord x i * U i x|) ≤ _
  linarith only [hbound, h₁, h₂, h₃]

end
```

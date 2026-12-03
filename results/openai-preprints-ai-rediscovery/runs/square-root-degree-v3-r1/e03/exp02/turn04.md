```lean
namespace SinkCylinder

open Classical
noncomputable section

variable {ι : Type*} [Fintype ι]

def toggle (i : ι) (x : Cube ι) : Cube ι := fun j => if j = i then !(x j) else x j

theorem twice (i : ι) (x : Cube ι) : toggle i (toggle i x) = x := by
  funext j
  by_cases h : j = i <;> simp [toggle, h]

theorem toggle_sign (i : ι) (x : Cube ι) : sign (toggle i x i) = -sign (x i) := by
  cases h : x i <;> norm_num [toggle, sign, h]

theorem fixed_agree {b : Finset ι} {i : ι} (hi : i ∉ b) (x : Cube ι) :
    ∀ j ∈ b, x j = toggle i x j := by
  intro j hj
  have h : j ≠ i := fun e => hi (e ▸ hj)
  simp [toggle, h]

theorem cancel_toggle (i : ι) (g : Cube ι → ℝ)
    (h : ∀ x, g (toggle i x) = -g x) : ∑ x, g x = 0 := by
  let e : Cube ι ≃ Cube ι := ⟨toggle i, toggle i, twice i, twice i⟩
  have hh := e.sum_comp g
  change ∑ x, g (toggle i x) = ∑ x, g x at hh
  simp only [h, Finset.sum_neg_distrib] at hh
  linarith

def Y (B : Cube ι → Finset ι) (i : ι) (x : Cube ι) : ℝ :=
  if i ∈ B x then sign (x i) else 0

def Stable (B : Cube ι → Finset ι) : Prop :=
  ∀ x y, (∀ j ∈ B x, x j = y j) → B x = B y

theorem replace_free (B : Cube ι → Finset ι) (hB : Stable B) (i : ι) (H : Cube ι → ℝ)
    (hh : ∀ x, i ∉ B x → H (toggle i x) = H x) :
    ∑ x, H x * Y B i x = ∑ x, H x * sign (x i) := by
  have unfix (x : Cube ι) (hx : i ∉ B x) : B (toggle i x) = B x :=
    (hB x _ (fixed_agree hx x)).symm
  have hz := cancel_toggle i (fun x => H x * Y B i x - H x * sign (x i)) (by
    intro x
    by_cases hx : i ∈ B x
    · have hy : i ∈ B (toggle i x) := by
        by_contra hn
        have he := unfix (toggle i x) hn
        rw [twice] at he
        exact hn (he ▸ hx)
      simp [Y, hx, hy]
    · simp [Y, unfix x hx, hx, hh x hx, toggle_sign])
  simpa only [Finset.sum_sub_distrib, sub_eq_zero] using hz

theorem cross_zero (B : Cube ι → Finset ι) (hB : Stable B) {i j : ι} (hij : i ≠ j) :
    ∑ x, Y B i x * Y B j x = 0 := by
  calc
    _ = ∑ x, Y B i x * sign (x j) := replace_free B hB j (Y B i) (by
      intro x hx
      have he := hB x _ (fixed_agree hx x)
      unfold Y
      rw [← he]
      simp only [toggle, if_neg hij])
    _ = ∑ x : Cube ι, sign (x j) * Y B i x := by
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = ∑ x : Cube ι, sign (x j) * sign (x i) :=
      replace_free B hB i (fun x => sign (x j)) (by
        intro x _
        simp [toggle, hij.symm])
    _ = 0 := cancel_toggle i _ (by
      intro x
      dsimp only
      rw [toggle_sign]
      simp [toggle, hij.symm])

theorem score_second_moment (B : Cube ι → Finset ι) (hB : Stable B) (r : ι → ℝ) :
    (∑ x : Cube ι, (∑ i, r i * Y B i x) ^ 2) =
      ∑ x : Cube ι, ∑ i ∈ B x, r i ^ 2 := by
  have diag (i : ι) (x : Cube ι) : Y B i x * Y B i x = if i ∈ B x then 1 else 0 := by
    by_cases h : i ∈ B x <;> cases hv : x i <;> norm_num [Y, h, sign, hv]
  have moment (x : Cube ι) : (∑ i, r i * Y B i x) ^ 2 =
      ∑ i, ∑ j, (r i * r j) * (Y B i x * Y B j x) := by
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  calc
    _ = ∑ i, ∑ j, (r i * r j) * (∑ x, Y B i x * Y B j x) := by
      simp only [moment]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = ∑ i, (r i * r i) * (∑ x : Cube ι, if i ∈ B x then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i]
      · simp only [diag]
      · intro j _ hji
        rw [cross_zero B hB hji.symm, mul_zero]
      · simp
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      calc
        _ = ∑ i ∈ B x, (r i * r i) * (if i ∈ B x then (1 : ℝ) else 0) := by
          symm
          apply Finset.sum_subset (Finset.subset_univ (B x))
          intro i _ hn
          simp [hn]
        _ = _ := by
          apply Finset.sum_congr rfl
          intro i hi
          simp [hi, pow_two]

theorem weighted_bound {f : Cube ι → ℝ} (hb : IsBoolean f) (B : Cube ι → Finset ι)
    (closed : ∀ x y, (∀ j ∈ B x, x j = y j) → B x = B y ∧ f x = f y)
    (r : ι → ℝ) (D : ℝ) (cost : ∀ x, (∑ i ∈ B x, r i ^ 2) ≤ D) :
    (∑ i, fourierCoeff f {i} * r i) ^ 2 ≤ D := by
  classical
  let N : ℝ := Fintype.card (Cube ι)
  have hN : 0 < N := by dsimp [N]; positivity
  let R (x : Cube ι) := ∑ i, r i * Y B i x
  let z := ∑ i, fourierCoeff f {i} * r i
  have hB : Stable B := fun x y h => (closed x y h).1
  have co (i : ι) : N * fourierCoeff f {i} = ∑ x, f x * sign (x i) := by
    change N * (N⁻¹ * ∑ x, f x * character {i} x) = _
    rw [← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul]
    simp [character]
  have h1 : ∑ x, f x * R x = N * z := by
    calc
      _ = ∑ x, ∑ i, r i * (f x * Y B i x) := by
        apply Finset.sum_congr rfl
        intro x _
        dsimp only [R]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = ∑ i, r i * (∑ x, f x * Y B i x) := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ = ∑ i, N * (fourierCoeff f {i} * r i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [replace_free B hB i f (fun x hx => (closed x _ (fixed_agree hx x)).2.symm), ← co i]
        ring
      _ = _ := (Finset.mul_sum _ _ _).symm
  have h2 : ∑ x, R x ^ 2 ≤ N * D := calc
    _ = ∑ x : Cube ι, ∑ i ∈ B x, r i ^ 2 := score_second_moment B hB r
    _ ≤ ∑ _x : Cube ι, D := Finset.sum_le_sum fun x _ => cost x
    _ = _ := by simp [N, nsmul_eq_mul]
  have he (x : Cube ι) : (R x - z * f x)^2 = (R x ^ 2 - (2*z) * (f x * R x)) + z^2 := by
    rcases hb x with h | h <;> rw [h] <;> ring
  have hs := Finset.sum_nonneg (s := Finset.univ) (fun (x : Cube ι) _ => sq_nonneg (R x - z * f x))
  simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  change 0 ≤ (∑ x, R x ^ 2) - (2*z) * (N*z) + N*z^2 at hs
  change z ^ 2 ≤ D
  apply le_of_not_gt
  intro hn
  nlinarith only [hs, h2, mul_pos hN (sub_pos.mpr hn)]

end
end SinkCylinder
```

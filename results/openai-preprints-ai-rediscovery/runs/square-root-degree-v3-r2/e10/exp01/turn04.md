```lean
private def pairWeight {n : ℕ} (x : Cube (Fin n)) : ℕ :=
  (Finset.univ.filter (fun i => x i = true)).card

private noncomputable def pairCost {n : ℕ}
    (e : Cube (Fin n) ≃ Cube (Fin n)) : ℝ :=
  average fun x => ((n : ℝ) - pairWeight x - pairWeight (e x))^2

private theorem pair_linear {n : ℕ} (x : Cube (Fin n)) :
    acL n x = (n : ℝ) - 2 * pairWeight x := by
  classical
  have he (i : Fin n) : character {i} x =
      1 - (if x i = true then (2 : ℝ) else 0) := by
    cases h : x i <;> norm_num [character, sign, h]
  unfold acL
  simp_rw [he]
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter]
  simp [pairWeight, nsmul_eq_mul, mul_comm]

theorem monochromatic_pair_cost_bound {n : ℕ} (f : Cube (Fin n) → ℝ)
    (hf : IsBoolean f) (e : Cube (Fin n) ≃ Cube (Fin n))
    (hmono : ∀ x, f (e x) = f x) :
    (singletonSum f)^2 ≤ (1 - (average f)^2) * pairCost e := by
  classical
  let L := acL n
  let M (x : Cube (Fin n)) := (L x + L (e x))/2
  let u := average f
  let p := (Fintype.card (Cube (Fin n)) : ℝ)⁻¹
  have hc : (Fintype.card (Cube (Fin n)) : ℝ) ≠ 0 := by positivity
  have avgE (g : Cube (Fin n) → ℝ) : average (fun x => g (e x)) = average g := by
    unfold average
    rw [e.sum_comp]
  have avgAdd (g h : Cube (Fin n) → ℝ) :
      average (fun x => g x + h x) = average g + average h := by
    simp only [average, Finset.sum_add_distrib, mul_add]
  have avgSub (g h : Cube (Fin n) → ℝ) :
      average (fun x => g x - h x) = average g - average h := by
    simp only [average, Finset.sum_sub_distrib, mul_sub]
  have hM : M = fun x => (1/2 : ℝ) * (L x + L (e x)) := by
    funext x; dsimp [M]; ring
  have hzero : average M = 0 := by
    rw [hM, cut_avg_scale, avgAdd L (fun x => L (e x)), avgE L]
    simp [L, (acL_moments n).1]
  have hA : average (fun x => f x * L x) = singletonSum f := by
    simp only [singletonSum, coeffAvg (inferInstance : Fintype (Cube (Fin n))),
      L, acL, Finset.mul_sum, cut_avg_sum]
  have hcross : average (fun x => f x * M x) = singletonSum f := by
    let G (x : Cube (Fin n)) := f x * L x
    have pt (x : Cube (Fin n)) : f x * M x = (1/2 : ℝ) * (G x + G (e x)) := by
      dsimp only [M, G]; rw [hmono]; ring
    simp_rw [pt]
    rw [cut_avg_scale, avgAdd G (fun x => G (e x)), avgE G,
      show average G = singletonSum f from hA]
    ring
  have hcov : average (fun x => (f x-u)*M x) = singletonSum f := by
    simp only [sub_mul]
    rw [avgSub, cut_avg_scale, hzero, mul_zero, sub_zero, hcross]
  have hvar : average (fun x => (f x-u)^2) = 1-u^2 := by
    rw [show u = average f from rfl, ac_var_raw]
    have pt (x : Cube (Fin n)) : (f x)^2 = 1 := by
      rcases hf x with h | h <;> rw [h] <;> norm_num
    simp [pt, average, hc]
  have hcost : average (fun x => (M x)^2) = pairCost e := by
    apply congrArg average
    funext x
    dsimp only [M, L]
    rw [pair_linear, pair_linear]
    ring
  have av (g : Cube (Fin n) → ℝ) : (∑ x, p * g x) = average g :=
    (Finset.mul_sum ..).symm
  have hh := ac_weighted_cs (fun _ : Cube (Fin n) => p) (fun x => f x-u) M
    (fun _ => by dsimp [p]; positivity)
  rw [av, av, av, hcov, hvar, hcost] at hh
  exact hh
```

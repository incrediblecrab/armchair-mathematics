```lean
noncomputable def vcRadMean {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  (∑ x, f x) / (2 : ℝ)^n

noncomputable def vcDot {n : ℕ} (x : Cube n) (a : Fin n → ℝ) : ℝ :=
  ∑ i, cubeCoord x i * a i

theorem vcDot_cons {n : ℕ} (b : Bool) (x : Cube n) (a : Fin (n+1) → ℝ) :
    vcDot (Fin.cons b x) a =
      (if b then a 0 else -a 0) + vcDot x (fun i => a i.succ) := by
  unfold vcDot
  rw [Fin.sum_univ_succ]
  cases b <;> simp [cubeCoord]

theorem vcRadMean_cons {n : ℕ} (f : Cube (n+1) → ℝ) :
    vcRadMean f = (vcRadMean (fun x => f (Fin.cons true x)) +
      vcRadMean (fun x => f (Fin.cons false x))) / 2 := by
  classical
  unfold vcRadMean
  rw [← (blockSplitCube n).sum_comp f, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [blockSplitCube, Equiv.coe_fn_mk, pow_succ]
  ring

set_option maxHeartbeats 1000000 in
theorem vcRadMGF {n : ℕ} (a : Fin n → ℝ) (t : ℝ) :
    vcRadMean (fun x => Real.exp (t * vcDot x a)) ≤
      Real.exp (t^2 * (∑ i, (a i)^2) / 2) := by
  induction n with
  | zero => simp [vcRadMean, vcDot, Cube]
  | succ n ih =>
    let c : Fin n → ℝ := fun i => a i.succ
    let M := vcRadMean (fun x => Real.exp (t * vcDot x c))
    have hM : 0 ≤ M := by
      dsimp only [M, vcRadMean]
      positivity
    have hs (b : Bool) :
        vcRadMean (fun x : Cube n => Real.exp (t * vcDot (Fin.cons b x) a)) =
          Real.exp (t * (if b then a 0 else -a 0)) * M := by
      dsimp only [M, c, vcRadMean]
      simp only [vcDot_cons, mul_add, Real.exp_add, ← Finset.mul_sum]
      ring
    calc
      _ = Real.cosh (t*a 0) * M := by
        rw [vcRadMean_cons (fun x => Real.exp (t * vcDot x a)), hs true, hs false,
          Real.cosh_eq]
        simp only [Bool.false_eq_true, if_false, if_true, mul_neg]
        ring
      _ ≤ Real.exp ((t*a 0)^2/2) * Real.exp (t^2 * (∑ i, (c i)^2) / 2) :=
        mul_le_mul (Real.cosh_le_exp_half_sq _) (ih c) hM (Real.exp_pos _).le
      _ = _ := by
        rw [← Real.exp_add, Fin.sum_univ_succ (fun i : Fin (n+1) => (a i)^2)]
        congr 1
        dsimp only [c]
        ring

theorem vcRadJensen {n : ℕ} (f : Cube n → ℝ) (t : ℝ) :
    Real.exp (t * vcRadMean f) ≤ vcRadMean (fun x => Real.exp (t*f x)) := by
  let μ := vcRadMean f
  have hN : (0 : ℝ) < 2^n := by positivity
  have hc : (Fintype.card (Cube n) : ℝ) = 2^n := by simp [Cube, Fintype.card_pi]
  have hμ : ∑ x, f x = (2 : ℝ)^n * μ := by
    dsimp only [μ, vcRadMean]
    field_simp
  have ht (x : Cube n) :
      Real.exp (t*μ) * (t*(f x-μ)+1) ≤ Real.exp (t*f x) := by
    calc
      _ ≤ Real.exp (t*μ) * Real.exp (t*(f x-μ)) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have H : (∑ x : Cube n, Real.exp (t*μ) * (t*(f x-μ)+1)) ≤
      ∑ x, Real.exp (t*f x) := Finset.sum_le_sum fun x _ => ht x
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at H
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc, hμ, sub_self,
    mul_zero, zero_add, mul_one] at H
  exact (le_div_iff₀ hN).mpr H

set_option maxHeartbeats 1000000 in
theorem vcMassartStep {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → Fin n → ℝ) (V : ℝ) (hV : 0 < V)
    (hw : ∀ j, ∑ i, (w j i)^2 ≤ V)
    (Z : Cube n → ℝ) (hZ : ∀ x, ∃ j, Z x = vcDot x (w j)) :
    vcRadMean Z ≤ Real.sqrt (2*V*Real.log (Fintype.card ι)) := by
  classical
  have hk : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (Fintype.card_pos (α := ι))
  have hm (t : ℝ) : Real.exp (t * vcRadMean Z) ≤
      (Fintype.card ι : ℝ) * Real.exp (t^2*V/2) := by
    apply (vcRadJensen Z t).trans
    have hp (x : Cube n) :
        Real.exp (t*Z x) ≤ ∑ j : ι, Real.exp (t * vcDot x (w j)) := by
      obtain ⟨j, hj⟩ := hZ x
      rw [hj]
      exact Finset.single_le_sum (fun k _ => (Real.exp_pos (t * vcDot x (w k))).le)
        (Finset.mem_univ j)
    calc
      _ ≤ vcRadMean (fun x => ∑ j : ι, Real.exp (t * vcDot x (w j))) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => hp x) (by positivity)
      _ = ∑ j : ι, vcRadMean (fun x => Real.exp (t * vcDot x (w j))) := by
        simp only [vcRadMean, div_eq_mul_inv, Finset.sum_mul]
        exact Finset.sum_comm
      _ ≤ ∑ _j : ι, Real.exp (t^2*V/2) := by
        apply Finset.sum_le_sum
        intro j _
        apply (vcRadMGF (w j) t).trans
        exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hw j) (sq_nonneg t)) (by norm_num))
      _ = _ := by simp
  let t := vcRadMean Z / V
  have H := Real.log_le_log (Real.exp_pos _) (hm t)
  rw [Real.log_exp, Real.log_mul hk.ne' (Real.exp_pos _).ne', Real.log_exp] at H
  have he : (vcRadMean Z)^2 ≤ 2*V*Real.log (Fintype.card ι) := by
    calc
      _ = (t*vcRadMean Z - t^2*V/2)*(2*V) := by
        dsimp only [t]
        field_simp [hV.ne'] <;> ring
      _ ≤ Real.log (Fintype.card ι)*(2*V) :=
        mul_le_mul_of_nonneg_right (by linarith only [H]) (by positivity)
      _ = _ := by ring
  have hr := Real.sqrt_le_sqrt he
  rw [Real.sqrt_sq_eq_abs] at hr
  exact (le_abs_self _).trans hr
```

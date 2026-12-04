```lean
noncomputable def vcMean {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  (∑ x, f x) / (2 : ℝ)^n

theorem vcMean_cons {n : ℕ} (f : Cube (n+1) → ℝ) :
    vcMean f = (vcMean (fun x => f (Fin.cons true x)) +
      vcMean (fun x => f (Fin.cons false x))) / 2 := by
  classical
  unfold vcMean
  rw [← (blockSplitCube n).sum_comp f, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [blockSplitCube, Equiv.coe_fn_mk, pow_succ]
  ring

theorem vcMean_le_add {n : ℕ} (f g : Cube n → ℝ) (c : ℝ)
    (h : ∀ x, f x ≤ g x + c) : vcMean f ≤ vcMean g + c := by
  classical
  have H : (∑ x, f x) ≤ ∑ x, (g x + c) :=
    Finset.sum_le_sum fun x _ => h x
  have hc : (Fintype.card (Cube n) : ℝ) = 2^n := by simp [Cube, Fintype.card_pi]
  have hp : (0 : ℝ) < 2^n := by positivity
  unfold vcMean
  rw [div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
  simpa [Finset.sum_add_distrib, hc, mul_comm c] using H

set_option maxHeartbeats 2000000 in
theorem vcCubeLaplace {n : ℕ} (f : Cube n → ℝ)
    (h : ∀ (i : Fin n) (x y : Cube n), (∀ j, j ≠ i → x j = y j) →
      |f x - f y| ≤ 2) (t : ℝ) :
    vcMean (fun x => Real.exp (t * f x)) ≤
      Real.exp (t * vcMean f + (n : ℝ)*t^2/2) := by
  induction n with
  | zero => simp [vcMean, Cube]
  | succ n ih =>
    let g (b : Bool) (x : Cube n) := f (Fin.cons b x)
    let a := vcMean (g true)
    let b := vcMean (g false)
    let z := t * (a-b)/2
    let m := t * ((a+b)/2) + (n : ℝ)*t^2/2
    have hg (b : Bool) (i : Fin n) (x y : Cube n)
        (he : ∀ j, j ≠ i → x j = y j) : |g b x - g b y| ≤ 2 := by
      apply h i.succ
      intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · simp
      · intro hk
        exact he k (fun e => hk (congrArg Fin.succ e))
    have hpt (x : Cube n) : |g true x - g false x| ≤ 2 := by
      apply h 0
      intro j
      refine Fin.cases ?_ (fun k => ?_) j <;> simp
    have hu : a ≤ b + 2 := vcMean_le_add (g true) (g false) 2 (fun x => by
      linarith only [(abs_le.mp (hpt x)).2])
    have hl : b ≤ a + 2 := vcMean_le_add (g false) (g true) 2 (fun x => by
      linarith only [(abs_le.mp (hpt x)).1])
    have hz : z^2 ≤ t^2 := by
      have H := mul_nonneg (show 0 ≤ 2-(a-b) by linarith)
        (show 0 ≤ 2+(a-b) by linarith)
      dsimp only [z]
      nlinarith only [mul_nonneg (sq_nonneg t) H]
    have hi₁ := ih (g true) (hg true)
    have hi₂ := ih (g false) (hg false)
    calc
      _ = (vcMean (fun x => Real.exp (t*g true x)) +
          vcMean (fun x => Real.exp (t*g false x))) / 2 :=
        vcMean_cons (fun x : Cube (n+1) => Real.exp (t * f x))
      _ ≤ (Real.exp (t*a + (n:ℝ)*t^2/2) + Real.exp (t*b + (n:ℝ)*t^2/2))/2 :=
        div_le_div_of_nonneg_right (add_le_add hi₁ hi₂) (by norm_num)
      _ = Real.exp m * Real.cosh z := by
        rw [show t*a + (n:ℝ)*t^2/2 = m+z by dsimp only [m,z]; ring,
          show t*b + (n:ℝ)*t^2/2 = m+(-z) by dsimp only [m,z]; ring,
          Real.exp_add m z, Real.exp_add m (-z), Real.cosh_eq]
        ring
      _ ≤ Real.exp m * Real.exp (t^2/2) :=
        mul_le_mul_of_nonneg_left
          ((Real.cosh_le_exp_half_sq z).trans (Real.exp_le_exp.mpr (by linarith only [hz])))
          (Real.exp_pos _).le
      _ = _ := by
        rw [← Real.exp_add, vcMean_cons f, Nat.cast_succ]
        congr 1
        dsimp only [m,a,b,g]
        ring

theorem vcRestrictedLaplace {α : Type*} [Fintype α]
    (A : Finset α) (f : α → ℝ) (t μ : ℝ)
    (hμ : ∑ x ∈ A, f x = (A.card : ℝ)*μ) :
    (A.card : ℝ)*Real.exp (t*μ) ≤ ∑ x, Real.exp (t*f x) := by
  classical
  have ht (x : α) :
      (t*(f x-μ)+1)*Real.exp (t*μ) ≤ Real.exp (t*f x) := by
    calc
      _ ≤ Real.exp (t*(f x-μ))*Real.exp (t*μ) :=
        mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  calc
    _ = ∑ x ∈ A, (t*(f x-μ)+1)*Real.exp (t*μ) := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
      simp [hμ]
    _ ≤ ∑ x ∈ A, Real.exp (t*f x) := Finset.sum_le_sum fun x _ => ht x
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun x _ _ => (Real.exp_pos _).le)

theorem vcOptimize (a b L m : ℝ) (hm : 0 < m)
    (h : ∀ t : ℝ, t*a ≤ L + (t*b + m*t^2/2)) :
    a ≤ b + Real.sqrt (2*m*L) := by
  let t := (a-b)/m
  have he : (a-b)^2 ≤ 2*m*L := by
    calc
      (a-b)^2 = (t*a - (t*b + m*t^2/2))*(2*m) := by
        dsimp only [t]
        field_simp [hm.ne'] <;> ring
      _ ≤ L*(2*m) := mul_le_mul_of_nonneg_right (by linarith only [h t]) (by positivity)
      _ = _ := by ring
  have hr := Real.sqrt_le_sqrt he
  rw [Real.sqrt_sq_eq_abs] at hr
  linarith only [(le_abs_self (a-b)).trans hr]

theorem vcConditionalMean {n : ℕ} (hn : 0 < n) (A : Finset (Cube n))
    (hA : A.Nonempty) (f : Cube n → ℝ) (μ : ℝ)
    (hμ : ∑ x ∈ A, f x = (A.card : ℝ)*μ)
    (h : ∀ (i : Fin n) (x y : Cube n), (∀ j, j ≠ i → x j = y j) →
      |f x - f y| ≤ 2) :
    μ ≤ vcMean f + Real.sqrt (2*(n : ℝ)*Real.log ((2 : ℝ)^n / A.card)) := by
  have hN : (0 : ℝ) < 2^n := by positivity
  have hk : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr hA
  apply vcOptimize _ _ _ _ (by exact_mod_cast hn)
  intro t
  let U := t*vcMean f + (n : ℝ)*t^2/2
  have hu := vcCubeLaplace f h t
  change (∑ x : Cube n, Real.exp (t*f x)) / (2 : ℝ)^n ≤ Real.exp U at hu
  have H := (vcRestrictedLaplace A f t μ hμ).trans ((div_le_iff₀ hN).mp hu)
  have he : Real.exp (t*μ) ≤ ((2 : ℝ)^n / A.card) * Real.exp U := by
    calc
      _ ≤ (Real.exp U * (2 : ℝ)^n) / A.card :=
        (le_div_iff₀ hk).mpr (by simpa only [mul_comm (Real.exp (t*μ))] using H)
      _ = _ := by ring
  have hl := Real.log_le_log (Real.exp_pos _) he
  rw [Real.log_exp, Real.log_mul (div_pos hN hk).ne' (Real.exp_pos U).ne', Real.log_exp] at hl
  exact hl
```

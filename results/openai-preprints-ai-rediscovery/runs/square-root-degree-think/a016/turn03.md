```lean
namespace AffineChartThinning

private theorem rad_mgf {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Finset ι) (o : ι → Bool) (t : ℝ) :
    average (fun x : Cube ι => Real.exp (t * ∑ i ∈ R, sign (o i) * sign (x i))) =
      (Real.cosh t)^R.card := by
  induction R using Finset.induction_on with
  | empty => simp [average]
  | @insert i R hi ih =>
    let F (x : Cube ι) := Real.exp (t * ∑ j ∈ R, sign (o j) * sign (x j))
    let G (x : Cube ι) := Real.exp (t * (sign (o i) * sign (x i))) * F x
    have fixed (x : Cube ι) : F (cutToggle i x) = F x := by
      apply congrArg (fun z : ℝ => Real.exp (t*z))
      apply Finset.sum_congr rfl
      intro j hj
      have hij : i ≠ j := by rintro rfl; exact hi hj
      simp [cutToggle, hij]
    have pair (x : Cube ι) : G x + G (cutToggle i x) = (2 * Real.cosh t) * F x := by
      dsimp only [G]
      rw [fixed, ← add_mul]
      apply congrArg (· * F x)
      cases h : o i <;> cases b : x i <;>
        simp [cutToggle, sign, h, b, Real.cosh_eq] <;> ring
    have hh := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => pair x)
    rw [Finset.sum_add_distrib, (cutToggle i).sum_comp G, ← Finset.mul_sum] at hh
    have ha : average G = Real.cosh t * average F := by
      unfold average
      linear_combination ((Fintype.card (Cube ι) : ℝ)⁻¹ / 2) * hh
    have hF : average F = (Real.cosh t)^R.card := ih
    calc
      _ = average G := by
        apply congrArg average
        funext x
        simp only [Finset.sum_insert hi, mul_add, Real.exp_add, G, F]
      _ = _ := by rw [ha, hF, Finset.card_insert_of_notMem hi, pow_succ]; ring

private theorem exp_mid (t u v : ℝ) :
    Real.exp (t*((u+v)/2)) + Real.exp (t*((u+v)/2)) ≤
      Real.exp (t*u) + Real.exp (t*v) := by
  have cross : Real.exp (t*((u+v)/2)) = Real.exp (t*u/2) * Real.exp (t*v/2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have diag (z : ℝ) : Real.exp (t*z) = Real.exp (t*z/2) * Real.exp (t*z/2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [cross, diag u, diag v]
  nlinarith only [sq_nonneg (Real.exp (t*u/2) - Real.exp (t*v/2))]

theorem chart_mgf_minorant {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (s : κ → Finset ι) (hs : ∀ a, (s a).Nonempty) :
    ∃ r : ℕ, r ≤ Fintype.card ι ∧ Fintype.card ι ≤ r + Fintype.card κ ∧
      ∀ (o : ι → Bool) (c : κ → ℝ) (m t : ℝ),
        Real.exp (t*m) * (Real.cosh t)^r ≤
          average (fun x : Cube ι => Real.exp (t * (m +
            (∑ i, sign (o i) * sign (x i)) + ∑ a, c a * character (s a) x))) := by
  obtain ⟨D, hd, htest⟩ := affine_chart_convex_minorant s hs
  refine ⟨(Dᶜ).card, Finset.card_le_univ _, ?_, ?_⟩
  · have hc : D.card + (Dᶜ).card = Fintype.card ι := by
      simpa using Finset.sum_add_sum_compl D (fun _ => (1 : ℕ))
    omega
  · intro o c m t
    calc
      _ = average (fun x : Cube ι => Real.exp
            (t * (m + ∑ i ∈ Dᶜ, sign (o i) * sign (x i)))) := by
        simp only [mul_add, Real.exp_add]
        rw [cut_avg_scale, rad_mgf]
      _ ≤ _ := htest (fun i => sign (o i)) c m (fun z => Real.exp (t*z)) (exp_mid t)

private theorem full_mgf (n : ℕ) (t : ℝ) :
    average (fun x => Real.exp (t * acL n x)) = (Real.cosh t)^n := by
  simpa [acL, character, sign] using
    rad_mgf (Finset.univ : Finset (Fin n)) (fun _ => false) t

/-- Only the positive color needs a cover. Its exponent deficit is charged
with the actual cell masses, not the maximum over the cover. -/
theorem one_color_entropy_bound {κ : Type*} [Fintype κ] (n : ℕ)
    (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (p : κ → ℝ) (q : κ → Cube (Fin n) → ℝ) (r : κ → ℕ)
    (hp : ∀ b, 0 ≤ p b) (hμ : 0 < ∑ b, p b) (hr : ∀ b, r b ≤ n)
    (hc : ∀ x, ∑ b, p b * q b x =
      if f x = 1 then (Fintype.card (Cube (Fin n)) : ℝ)⁻¹ else 0)
    (hm : ∀ b t, Real.exp (t * ∑ x, q b x * acL n x) * (Real.cosh t)^(r b) ≤
      ∑ x, q b x * Real.exp (t * acL n x)) (t : ℝ) :
    t * singletonSum f / 2 ≤
      -(∑ b, p b) * Real.log (∑ b, p b) +
        (∑ b, p b * ((n-r b : ℕ) : ℝ)) * Real.log (Real.cosh t) := by
  classical
  let μ := ∑ b, p b
  let u := (Fintype.card (Cube (Fin n)) : ℝ)⁻¹
  let M (b : κ) := ∑ x, q b x * acL n x
  let c (b : κ) : ℝ := ((n-r b : ℕ) : ℝ)
  let h := Real.log (Real.cosh t)
  have hμ' : 0 < μ := hμ
  have combine (g : Cube (Fin n) → ℝ) :
      (∑ b, p b * ∑ x, q b x * g x) =
        ∑ x, (if f x = 1 then u else 0) * g x := by
    calc
      _ = ∑ b, ∑ x, (p b * q b x) * g x := by simp only [Finset.mul_sum, mul_assoc]
      _ = ∑ x, ∑ b, (p b * q b x) * g x := Finset.sum_comm
      _ = _ := by simp only [← Finset.sum_mul, hc, u]
  have hLA : singletonSum f = average (fun x => f x * acL n x) := by
    simp only [singletonSum, coeffAvg (inferInstance : Fintype (Cube (Fin n))),
      acL, Finset.mul_sum, cut_avg_sum]
  have hmean : singletonSum f = 2 * ∑ b, p b * M b := by
    unfold M
    rw [combine, hLA]
    have pt (x : Cube (Fin n)) : u * (f x * acL n x) + u * acL n x =
        2 * ((if f x = 1 then u else 0) * acL n x) := by
      rcases hf x with hx | hx <;> rw [hx] <;> norm_num <;> ring
    have e := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => pt x)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at e
    have ez := (acL_moments n).1
    change u * (∑ x, acL n x) = 0 at ez
    change u * (∑ x, f x * acL n x) = _
    linarith only [e, ez]
  have pw (k : ℕ) : Real.exp ((k : ℝ)*h) = (Real.cosh t)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, Real.exp_add, ih,
        show Real.exp h = Real.cosh t from Real.exp_log (Real.cosh_pos t), pow_succ]
  let Z (b : κ) := t*M b - c b*h
  have localBound (b : κ) : Real.exp (Z b) * (Real.cosh t)^n ≤
      ∑ x, q b x * Real.exp (t * acL n x) := by
    calc
      _ = Real.exp (t*M b) * (Real.cosh t)^(r b) := by
        rw [← pw n, ← pw (r b), ← Real.exp_add, ← Real.exp_add]
        apply congrArg Real.exp
        simp only [Z, c, Nat.cast_sub (hr b)]
        ring
      _ ≤ _ := hm b t
  have upper : (∑ b, p b * ∑ x, q b x * Real.exp (t * acL n x)) ≤
      (Real.cosh t)^n := by
    rw [combine]
    calc
      _ ≤ ∑ x, u * Real.exp (t * acL n x) := by
        apply Finset.sum_le_sum
        intro x _
        by_cases hx : f x = 1
        · simp [hx]
        · simp only [if_neg hx, zero_mul]
          dsimp [u]
          positivity
      _ = _ := by
        rw [← Finset.mul_sum]
        exact full_mgf n t
  have sumExp : (∑ b, p b * Real.exp (Z b)) ≤ 1 := by
    apply (mul_le_mul_iff_of_pos_right (pow_pos (Real.cosh_pos t) n)).mp
    rw [one_mul, Finset.sum_mul]
    simp only [mul_assoc]
    exact (Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (localBound b) (hp b)).trans upper
  have tangent (b : κ) :
      (p b * M b)*t - (p b*c b)*h + p b*Real.log μ + p b ≤
        (p b * Real.exp (Z b))*μ := by
    have hh := Real.add_one_le_exp (Z b + Real.log μ)
    rw [Real.exp_add, Real.exp_log hμ'] at hh
    have H := mul_le_mul_of_nonneg_left hh (hp b)
    dsimp only [Z] at H ⊢
    linarith only [H]
  have HH := Finset.sum_le_sum (s := Finset.univ) (fun b _ => tangent b)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul] at HH
  have cap := mul_le_mul_of_nonneg_right sumExp hμ'.le
  rw [one_mul] at cap
  rw [hmean]
  change t * (2 * ∑ b, p b * M b) / 2 ≤ -μ * Real.log μ + (∑ b, p b * c b) * h
  change (∑ b, p b * M b)*t - (∑ b, p b*c b)*h + μ*Real.log μ + μ ≤ _ at HH
  linarith only [HH, cap]

end AffineChartThinning
```

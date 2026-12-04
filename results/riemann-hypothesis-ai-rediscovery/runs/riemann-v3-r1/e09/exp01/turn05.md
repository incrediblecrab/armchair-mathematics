```lean
open Filter Set
open scoped Topology BigOperators

noncomputable def dyadicEtaPair (n : ℕ) (z : ℂ) : ℂ :=
  ((2*n+1 : ℕ) : ℂ) ^ (-z) - (((2*n+1 : ℕ) : ℂ) + 1) ^ (-z)

noncomputable def dyadicEta (z : ℂ) : ℂ := ∑' n, dyadicEtaPair n z

theorem dyadic_eta_pair_entire (n : ℕ) : Differentiable ℂ (dyadicEtaPair n) := by
  have h₁ : ((2*n+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show 2*n+1 ≠ 0 by omega)
  have h₂ : ((2*n+1 : ℕ) : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (show (2*n+1)+1 ≠ 0 by omega)
  unfold dyadicEtaPair
  simp only [Complex.cpow_def_of_ne_zero h₁, Complex.cpow_def_of_ne_zero h₂]
  fun_prop

theorem dyadic_eta_pair_bound (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    ‖dyadicEtaPair n z‖ ≤ ‖z‖ * ((n : ℝ)+1) ^ (-z.re-1) := by
  have hx : (n : ℝ)+1 ≤ ((2*n+1 : ℕ) : ℝ) := by push_cast; linarith
  simpa only [dyadicEtaPair, Complex.ofReal_natCast] using
    dyadic_cpow_step z (by linarith) (show 0 < (n : ℝ)+1 by positivity) hx

theorem dyadic_eta_weights {p : ℝ} (hp : p < -1) :
    Summable (fun n : ℕ => ((n : ℝ)+1)^p) := by
  have h : Summable (fun n : ℕ => (n : ℝ)^p) := Real.summable_nat_rpow.mpr hp
  simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h

theorem dyadic_eta_summable {z : ℂ} (hz : 0 < z.re) : Summable (fun n => dyadicEtaPair n z) :=
  ((dyadic_eta_weights (show -z.re-1 < -1 by linarith)).mul_left ‖z‖).of_norm_bounded
    (fun n => dyadic_eta_pair_bound n hz)

theorem dyadic_eta_diff : DifferentiableOn ℂ dyadicEta {z : ℂ | 0 < z.re} := by
  intro s hs
  change 0 < s.re at hs
  let a := s.re / 2
  let R := ‖s‖ + 1
  let U := {z : ℂ | a < z.re} ∩ Metric.ball 0 R
  have ha : 0 < a := by dsimp [a]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have ho : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hsu : s ∈ U := by
    refine ⟨show a < s.re by dsimp [a]; linarith, ?_⟩
    simp [Metric.mem_ball, R]
  have hb (n : ℕ) (z : ℂ) (hz : z ∈ U) :
      ‖dyadicEtaPair n z‖ ≤ R * ((n : ℝ)+1)^(-a-1) := by
    have hz₁ : a < z.re := hz.1
    have hz₂ : ‖z‖ ≤ R := by simpa only [dist_zero_right] using (Metric.mem_ball.mp hz.2).le
    refine (dyadic_eta_pair_bound n (ha.trans hz₁)).trans (mul_le_mul hz₂ ?_ ?_ hR)
    · exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
        (by linarith)
    · positivity
  have hd : DifferentiableOn ℂ dyadicEta U :=
    Complex.differentiableOn_tsum_of_summable_norm
      ((dyadic_eta_weights (show -a-1 < -1 by linarith)).mul_left R)
      (fun n => (dyadic_eta_pair_entire n).differentiableOn) ho hb
  exact ((hd s hsu).differentiableAt (ho.mem_nhds hsu)).differentiableWithinAt

theorem dyadic_eta_tail {z : ℂ} {a : ℝ} (ha : 0 < a) (haz : a < z.re) (N : ℕ) :
    ‖dyadicEta z - ∑ n ∈ Finset.range N, dyadicEtaPair n z‖ ≤
      ‖z‖ * ((N : ℝ)+1)^(-a) * ∑' n : ℕ, ((n : ℝ)+1)^(a-z.re-1) := by
  let C := ‖z‖ * ((N : ℝ)+1)^(-a)
  have hs := (dyadic_eta_weights (show a-z.re-1 < -1 by linarith)).mul_left C
  have hb (n : ℕ) : ‖dyadicEtaPair (n+N) z‖ ≤ C * ((n : ℝ)+1)^(a-z.re-1) := by
    let x := ((n+N : ℕ) : ℝ)+1
    have hNx : (N : ℝ)+1 ≤ x := by dsimp [x]; push_cast; linarith
    have hnx : (n : ℝ)+1 ≤ x := by dsimp [x]; push_cast; linarith
    have hx : 0 < x := by dsimp [x]; positivity
    have h₁ : x^(-a) ≤ ((N : ℝ)+1)^(-a) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hNx (by linarith)
    have h₂ : x^(a-z.re-1) ≤ ((n : ℝ)+1)^(a-z.re-1) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hnx (by linarith)
    calc
      _ ≤ ‖z‖ * x^(-z.re-1) := dyadic_eta_pair_bound _ (ha.trans haz)
      _ = ‖z‖ * (x^(-a) * x^(a-z.re-1)) := by
        rw [← Real.rpow_add hx]; congr 2 <;> ring
      _ ≤ ‖z‖ * (((N : ℝ)+1)^(-a) * ((n : ℝ)+1)^(a-z.re-1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (Real.rpow_nonneg hx.le _)
          (Real.rpow_nonneg (by positivity) _)) (norm_nonneg _)
      _ = _ := by dsimp [C]; ring
  have hn := Summable.of_nonneg_of_le (fun n => norm_nonneg (dyadicEtaPair (n+N) z)) hb hs
  have he := (dyadic_eta_summable (ha.trans haz)).sum_add_tsum_nat_add N
  change (∑ n ∈ Finset.range N, dyadicEtaPair n z) + (∑' n : ℕ, dyadicEtaPair (n+N) z) =
    dyadicEta z at he
  rw [← he, add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum hb hs).trans_eq tsum_mul_left)

#find riemannZeta _ = ∑' n : ℕ, _
#find (∑' k : ℕ, _) + (∑' k : ℕ, _) = ∑' k : ℕ, _
```

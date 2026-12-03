```lean
open Metric

theorem unit_disk_quadratic_error {f : ℂ → ℂ} {c : ℂ}
    (hf : DiffContOnCl ℂ f (ball c 1))
    (hM : ∀ w ∈ sphere c 1, ‖f w‖ ≤ 70)
    {z : ℂ} {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (hz : ‖z - c‖ ≤ r) :
    ‖f z - (f c + deriv f c * (z - c) + deriv (deriv f) c / 2 * (z - c)^2)‖
      ≤ 70 * r^3 / (1 - r) := by
  let A (n : ℕ) : ℂ := (n.factorial : ℂ)⁻¹ * iteratedDeriv n f c
  have hA (n : ℕ) : ‖A n‖ ≤ 70 := by
    have H := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
      (show (0 : ℝ) < 1 by norm_num) hf hM
    have hpos : 0 < (n.factorial : ℝ) := by positivity
    rw [show A n = iteratedDeriv n f c / (n.factorial : ℂ) by dsimp [A]; ring,
      norm_div, Complex.norm_natCast, div_le_iff₀ hpos]
    simpa [mul_comm] using H
  let u (n : ℕ) := A n * (z - c)^n
  have hu (n : ℕ) : ‖u n‖ ≤ 70 * r^n := by
    dsimp only [u]
    rw [norm_mul, norm_pow]
    exact mul_le_mul (hA n) (pow_le_pow_left₀ (norm_nonneg _) hz n)
      (by positivity) (by norm_num)
  have hg := hasSum_geometric_of_lt_one hr hr1
  have hs : Summable (fun n => ‖u n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hu (hg.mul_left 70).summable
  have hb : z ∈ ball c 1 := by simpa [mem_ball, dist_eq_norm] using hz.trans_lt hr1
  have hall : ∑' n, u n = f z := Complex.taylorSeries_eq_on_ball' hb hf.differentiableOn
  have hpoly : ∑ i ∈ Finset.range 3, u i =
      f c + deriv f c * (z - c) + deriv (deriv f) c / 2 * (z - c)^2 := by
    norm_num [Finset.sum_range_succ, u, A, iteratedDeriv_succ, Nat.factorial_succ] <;>
      ring <;> simp
  have he := hs.of_norm.sum_add_tsum_nat_add 3
  rw [hpoly, hall] at he
  rw [show f z - (f c + deriv f c * (z - c) + deriv (deriv f) c / 2 * (z - c)^2)
      = ∑' n : ℕ, u (n + 3) by linear_combination -he]
  have hshift (n : ℕ) : ‖u (n + 3)‖ ≤ (70 * r^3) * r^n :=
    (hu (n + 3)).trans_eq (by rw [pow_add]; ring)
  have hgeom := hg.mul_left (70 * r^3)
  have hsn := Summable.of_nonneg_of_le (fun n => norm_nonneg (u (n + 3))) hshift hgeom.summable
  calc
    _ ≤ ∑' n : ℕ, ‖u (n + 3)‖ := norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' n : ℕ, (70 * r^3) * r^n := hsn.tsum_le_tsum hshift hgeom.summable
    _ = _ := by rw [hgeom.tsum_eq, div_eq_mul_inv]

theorem disk_samples_control_derivatives {f : ℂ → ℂ} {c : ℂ}
    (hf : DiffContOnCl ℂ f (ball c 1))
    (hM : ∀ w ∈ sphere c 1, ‖f w‖ ≤ 70)
    (hodd : 7 / 160 ≤ ‖f (c + 1/32) - f (c - 1/32)‖)
    (heven : ‖f (c + 1/32) + f (c - 1/32) - 2 * f c‖ ≤ 2 / 1024) :
    1 / 2 < ‖deriv f c‖ ∧ ‖deriv (deriv f) c‖ ≤ 7 := by
  let R (w : ℂ) := f w -
    (f c + deriv f c * (w - c) + deriv (deriv f) c / 2 * (w - c)^2)
  have herr (w : ℂ) (hw : ‖w - c‖ ≤ 1 / 32) :
      ‖R w‖ ≤ 70 * (1/32 : ℝ)^3 / (1 - 1/32) :=
    unit_disk_quadratic_error hf hM (by norm_num) (by norm_num) hw
  have hp := herr (c + 1/32) (by simp [norm_div])
  have hm := herr (c - 1/32) (by
    rw [show c - 1/32 - c = -(1/32 : ℂ) by ring]; simp [norm_div])
  let ep := R (c + 1/32)
  let em := R (c - 1/32)
  change ‖ep‖ ≤ _ at hp
  change ‖em‖ ≤ _ at hm
  have ho : deriv f c / 16 + (ep - em) = f (c + 1/32) - f (c - 1/32) := by
    dsimp only [ep, em, R]; ring
  have he : deriv (deriv f) c / 1024 + (ep + em) =
      f (c + 1/32) + f (c - 1/32) - 2 * f c := by
    dsimp only [ep, em, R]; ring
  rw [← ho] at hodd
  rw [← he] at heven
  have ht := norm_add_le (deriv f c / 16) (ep - em)
  have hd := norm_sub_le ep em
  have hu := norm_sub_le (deriv (deriv f) c / 1024 + (ep + em)) (ep + em)
  rw [add_sub_cancel_right] at hu
  have hs := norm_add_le ep em
  norm_num [norm_div] at ht hu
  constructor <;> linarith

theorem disk_curvature_from_center {f : ℂ → ℂ} {c : ℂ}
    (hf : ∀ w ∈ ball c 1, AnalyticAt ℂ f w)
    (hM : ∀ w ∈ closedBall c 1, ‖f w‖ ≤ 70)
    (hcenter : ‖deriv (deriv f) c‖ ≤ 7) :
    ∀ z ∈ closedBall c (1/100), ‖deriv (deriv f) z‖ ≤ 20 := by
  have inside (z : ℂ) (hz : z ∈ closedBall c (1/100))
      (w : ℂ) (hw : w ∈ closedBall z (3/4)) : w ∈ ball c 1 := by
    apply mem_ball.mpr
    linarith [dist_triangle w z c, mem_closedBall.mp hz, mem_closedBall.mp hw]
  have h3 (z : ℂ) (hz : z ∈ closedBall c (1/100)) :
      ‖deriv (deriv (deriv f)) z‖ ≤ 1000 := by
    have ha (w : ℂ) (hw : w ∈ closedBall z (3/4)) :=
      (hf w (inside z hz w hw)).differentiableAt
    have hd : DiffContOnCl ℂ f (ball z (3/4)) := by
      refine ⟨fun w hw => (ha w (ball_subset_closedBall hw)).differentiableWithinAt, ?_⟩
      intro w hw
      exact (ha w ((closure_minimal ball_subset_closedBall isClosed_closedBall) hw)).continuousAt.continuousWithinAt
    have est := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 3
      (show (0 : ℝ) < 3/4 by norm_num) hd
      (fun w hw => hM w (ball_subset_closedBall (inside z hz w
        (mem_closedBall.mpr (mem_sphere.mp hw).le))))
    have heq : iteratedDeriv 3 f = deriv (deriv (deriv f)) := calc
      _ = deriv (iteratedDeriv 2 f) := iteratedDeriv_succ
      _ = _ := by rw [show iteratedDeriv 2 f = deriv (iteratedDeriv 1 f) from iteratedDeriv_succ,
        iteratedDeriv_one]
    rw [← heq]
    exact est.trans (by norm_num [Nat.factorial])
  have hd (w : ℂ) (hw : w ∈ closedBall c (1/100)) :
      DifferentiableAt ℂ (deriv (deriv f)) w :=
    (hf w (mem_ball.mpr ((mem_closedBall.mp hw).trans_lt (by norm_num)))).deriv.deriv.differentiableAt
  intro z hz
  have hv := (convex_closedBall c (1/100)).norm_image_sub_le_of_norm_deriv_le hd h3
    (mem_closedBall_self (by norm_num)) hz
  have ht := norm_add_le (deriv (deriv f) z - deriv (deriv f) c) (deriv (deriv f) c)
  rw [sub_add_cancel] at ht
  have hr := mem_closedBall.mp hz
  rw [dist_eq_norm] at hr
  linarith
```

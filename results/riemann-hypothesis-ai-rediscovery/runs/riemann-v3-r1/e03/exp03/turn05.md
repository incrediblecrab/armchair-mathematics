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
    norm_num [Finset.sum_range_succ, u, A, iteratedDeriv_succ, Nat.factorial_succ] <;> ring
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

theorem quadratic_samples_control {a b e₊ e₋ : ℂ}
    (hp : ‖e₊‖ ≤ 70 * (1 / 32 : ℝ)^3 / (1 - 1 / 32))
    (hm : ‖e₋‖ ≤ 70 * (1 / 32 : ℝ)^3 / (1 - 1 / 32))
    (hodd : 7 / 160 ≤ ‖a / 16 + (e₊ - e₋)‖)
    (heven : ‖b / 1024 + (e₊ + e₋)‖ ≤ 2 / 1024) :
    1 / 2 < ‖a‖ ∧ ‖b‖ ≤ 7 := by
  have ho := norm_add_le (a / 16) (e₊ - e₋)
  have hd := norm_sub_le e₊ e₋
  have he := norm_sub_le (b / 1024 + (e₊ + e₋)) (e₊ + e₋)
  rw [add_sub_cancel_right] at he
  have hs := norm_add_le e₊ e₋
  norm_num [norm_div] at ho he
  constructor <;> linarith
```

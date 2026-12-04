```lean
open scoped BigOperators
open NormedSpace

theorem poissonNewton_partial_kernel (u : ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range K, u * (1 - u)^k) = 1 - (1 - u)^K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

theorem poissonNewton_scalar (x u : ℝ) :
    HasSum (fun K : ℕ =>
      (Real.exp (-x) * x^K / (K.factorial : ℝ)) * (1 - (1 - u)^K))
      (1 - Real.exp (-x * u)) := by
  have hex (t : ℝ) :
      HasSum (fun K : ℕ => t^K / (K.factorial : ℝ)) (Real.exp t) := by
    simpa only [Real.exp_eq_exp_ℝ] using expSeries_div_hasSum_exp t
  have he : Real.exp (-x) * (Real.exp x - Real.exp (x * (1 - u))) =
      1 - Real.exp (-x * u) := by
    rw [mul_sub, ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      show -x + x * (1 - u) = -x * u by ring]
  rw [← he]
  convert ((hex x).sub (hex (x * (1 - u)))).mul_left (Real.exp (-x)) using 1
  funext K
  simp only [mul_pow]
  ring

theorem poissonNewton_infinite {ι : Type*} (a u : ι → ℝ)
    (hu : ∀ n, 0 ≤ u n ∧ u n ≤ 1)
    (ha : Summable (fun n => |a n| * u n)) {x : ℝ} (hx : 0 ≤ x) :
    let w := fun K : ℕ => Real.exp (-x) * x^K / (K.factorial : ℝ)
    Summable (fun p : ι × ℕ => a p.1 * (w p.2 * (1 - (1 - u p.1)^p.2))) ∧
    (∑' K : ℕ, w K * (∑ k ∈ Finset.range K, ∑' n, a n * (u n * (1 - u n)^k))) =
      ∑' n, a n * (1 - Real.exp (-x * u n)) := by
  classical
  let w := fun K : ℕ => Real.exp (-x) * x^K / (K.factorial : ℝ)
  let f := fun (n : ι) (K : ℕ) => a n * (w K * (1 - (1 - u n)^K))
  let g := fun (n : ι) (K : ℕ) => |a n| * (w K * (1 - (1 - u n)^K))
  have hw (K : ℕ) : 0 ≤ w K := by dsimp [w]; positivity
  have hp (n : ι) (K : ℕ) : (1 - u n)^K ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr (hu n).2) (by linarith [(hu n).1])
  have ht (n : ι) (K : ℕ) := sub_nonneg.mpr (hp n K)
  have hg (n : ι) : HasSum (g n) (|a n| * (1 - Real.exp (-x * u n))) :=
    (poissonNewton_scalar x (u n)).mul_left _
  have hg0 (n : ι) (K : ℕ) : 0 ≤ g n K :=
    mul_nonneg (abs_nonneg _) (mul_nonneg (hw K) (ht n K))
  have hG : Summable (Function.uncurry g) := by
    apply (summable_prod_of_nonneg (f := Function.uncurry g)
      (fun p => hg0 p.1 p.2)).mpr
    refine ⟨fun n => (hg n).summable, ?_⟩
    change Summable (fun n => ∑' K, g n K)
    apply Summable.of_nonneg_of_le (fun n => tsum_nonneg (hg0 n)) _ (ha.mul_left x)
    intro n
    rw [(hg n).tsum_eq]
    calc
      _ ≤ |a n| * (x * u n) := mul_le_mul_of_nonneg_left
        (by linarith only [Real.add_one_le_exp (-x * u n)]) (abs_nonneg _)
      _ = _ := by ring
  have hf : Summable (Function.uncurry f) := by
    apply hG.of_norm_bounded
    rintro ⟨n, K⟩
    change ‖a n * (w K * (1 - (1 - u n)^K))‖ ≤ |a n| * (w K * (1 - (1 - u n)^K))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (hw K) (ht n K))]
  have hrow (k : ℕ) : Summable (fun n => a n * (u n * (1 - u n)^k)) := by
    apply ha.of_norm_bounded
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg
      (mul_nonneg (hu n).1 (pow_nonneg (sub_nonneg.mpr (hu n).2) k))]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (hu n).1 (hp n k)) (abs_nonneg _)
  have hS (K : ℕ) : HasSum (fun n => a n * (1 - (1 - u n)^K))
      (∑ k ∈ Finset.range K, ∑' n, a n * (u n * (1 - u n)^k)) := by
    have H : HasSum (fun n => ∑ k ∈ Finset.range K, a n * (u n * (1 - u n)^k))
        (∑ k ∈ Finset.range K, ∑' n, a n * (u n * (1 - u n)^k)) :=
      hasSum_sum (fun k _ => (hrow k).hasSum)
    convert H using 1
    funext n
    rw [← Finset.mul_sum, poissonNewton_partial_kernel]
  refine ⟨hf, ?_⟩
  calc
    (∑' K : ℕ, w K * (∑ k ∈ Finset.range K, ∑' n, a n * (u n * (1 - u n)^k))) =
        ∑' K : ℕ, ∑' n, f n K := by
      apply tsum_congr
      intro K
      rw [← (hS K).tsum_eq, ← tsum_mul_left]
      apply tsum_congr
      intro n
      dsimp only [f]
      ring
    _ = ∑' n, ∑' K, f n K := hf.tsum_comm
    _ = _ := tsum_congr (fun n => ((poissonNewton_scalar x (u n)).mul_left (a n)).tsum_eq)

open MeasureTheory Set

#find _ → mellin _ _ = _
#find _ → MellinConvergent _ _
#find _ → LSeries _ _ * riemannZeta _ = _
#find _ → LSeries _ _ = (riemannZeta _)⁻¹
#find |ArithmeticFunction.moebius _| ≤ _
#find Summable (fun n : ℕ => ((n : ℝ) ^ (_ : ℕ))⁻¹) ↔ _
```

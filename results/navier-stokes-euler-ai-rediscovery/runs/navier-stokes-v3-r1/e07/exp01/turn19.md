```lean
open MeasureTheory
open scoped BigOperators

private theorem shell_cube_lip {x y h : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hh : 0 ≤ h) (hd : x - y ≤ h) :
    x^3 ≤ y^3 + (3/2 : ℝ)*h*(x^2 + y^2) := by
  have h₁ := mul_le_mul_of_nonneg_right hd
    (show 0 ≤ x^2 + x*y + y^2 by positivity)
  nlinarith only [h₁, mul_nonneg hh (sq_nonneg (x-y))]

private theorem dyadic_cube_step {a z y B X Y : ℝ}
    (ha : 0 ≤ a) (hz : 0 ≤ z) (hy : 0 ≤ y) (hB : 0 ≤ B)
    (he : z^2 ≤ a^2 + y^2/2)
    (hf : X ≤ Y + (3/2 : ℝ)*B*a*(z^2 + y^2/2)) :
    X + 3*B*z^3 ≤ Y + 3*B*y^3 + 6*B*a^3 := by
  have young (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      3*u*v^2 ≤ u^3 + 2*v^3 := by
    nlinarith only [mul_nonneg (show 0 ≤ u+2*v by linarith) (sq_nonneg (u-v))]
  have h₁ : 3*z^3 ≤ 4*a^3 + 2*y^3 := by
    nlinarith only [mul_le_mul_of_nonneg_left he hz, young z a hz ha, young z y hz hy]
  have h₂ : (3/2 : ℝ)*a*(z^2 + y^2/2) ≤ 2*a^3 + y^3 := by
    nlinarith only [mul_le_mul_of_nonneg_left he ha, young a y ha hy]
  linarith only [hf, mul_le_mul_of_nonneg_left h₁ hB, mul_le_mul_of_nonneg_left h₂ hB]

theorem finite_shell_L3 {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V]
    {μ : Measure α} (n : ℕ) (w : ℕ → α → V) (q a : ℕ → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hq : ∀ i ≤ n, 0 ≤ q i) (ha : ∀ i < n, 0 ≤ a i)
    (hd : ∀ i < n, q (i+1) = 2*q i) (hend : ∀ x, w n x = 0)
    (h₂ : ∀ i ≤ n, Integrable (fun x => ‖w i x‖^2) μ)
    (h₃ : ∀ i ≤ n, Integrable (fun x => ‖w i x‖^3) μ)
    (hbern : ∀ i < n, ∀ᵐ x ∂μ, ‖w i x - w (i+1) x‖ ≤ B*q i*a i)
    (horth : ∀ i < n, q i * (∫ x, ‖w i x‖^2 ∂μ) ≤
      a i^2 + q i * (∫ x, ‖w (i+1) x‖^2 ∂μ)) :
    (∫ x, ‖w 0 x‖^3 ∂μ) ≤ 6*B * ∑ i ∈ Finset.range n, a i^3 := by
  let E (i : ℕ) := ∫ x, ‖w i x‖^2 ∂μ
  let F (i : ℕ) := ∫ x, ‖w i x‖^3 ∂μ
  let z (i : ℕ) := Real.sqrt (q i * E i)
  have hz (i : ℕ) : 0 ≤ z i := Real.sqrt_nonneg _
  have hs (i : ℕ) (hi : i ≤ n) : z i ^ 2 = q i * E i :=
    Real.sq_sqrt (mul_nonneg (hq i hi) (integral_nonneg fun x => sq_nonneg _))
  have step (i : ℕ) (hi : i < n) :
      F i + 3*B*z i^3 ≤ F (i+1) + 3*B*z (i+1)^3 + 6*B*a i^3 := by
    have hj : i+1 ≤ n := hi
    let H := B*q i*a i
    have hH : 0 ≤ H := mul_nonneg (mul_nonneg hB (hq i hi.le)) (ha i hi)
    have hsum : Integrable (fun x => ‖w i x‖^2 + ‖w (i+1) x‖^2) μ :=
      (h₂ i hi.le).add (h₂ (i+1) hj)
    have hscaled : Integrable
        (fun x => ((3/2 : ℝ)*H) * (‖w i x‖^2 + ‖w (i+1) x‖^2)) μ :=
      hsum.const_mul _
    have inc : F i ≤ F (i+1) + ((3/2 : ℝ)*H)*(E i + E (i+1)) := calc
      _ ≤ ∫ x, ‖w (i+1) x‖^3 + ((3/2 : ℝ)*H)*(‖w i x‖^2 + ‖w (i+1) x‖^2) ∂μ := by
        apply integral_mono_ae (h₃ i hi.le) ((h₃ (i+1) hj).add hscaled)
        filter_upwards [hbern i hi] with x hx
        change ‖w i x‖^3 ≤ ‖w (i+1) x‖^3 + (3/2 : ℝ)*H*(‖w i x‖^2 + ‖w (i+1) x‖^2)
        exact shell_cube_lip (norm_nonneg _) (norm_nonneg _) hH
          ((norm_sub_norm_le (w i x) (w (i+1) x)).trans hx)
      _ = _ := by
        rw [integral_add (h₃ (i+1) hj) hscaled, integral_const_mul,
          integral_add (h₂ i hi.le) (h₂ (i+1) hj)]
    apply dyadic_cube_step (ha i hi) (hz i) (hz (i+1)) hB
    · rw [hs i hi.le, hs (i+1) hj, hd i hi]
      have he : q i * E i ≤ a i^2 + q i * E (i+1) := horth i hi
      linarith only [he]
    · rw [hs i hi.le, hs (i+1) hj, hd i hi]
      unfold H at inc
      convert inc using 1 <;> ring
  have partial_bound (k : ℕ) (hk : k ≤ n) :
      F 0 + 3*B*z 0^3 ≤ F k + 3*B*z k^3 + 6*B * ∑ i ∈ Finset.range k, a i^3 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      linarith only [ih (by omega), step k (by omega)]
  have ht := partial_bound n le_rfl
  have hFn : F n = 0 := by simp [F, hend]
  have hzn : z n = 0 := by simp [z, E, hend]
  rw [hFn, hzn] at ht
  change F 0 ≤ _
  linarith only [ht, mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hB)
    (pow_nonneg (hz 0) 3)]

theorem shell_cost_with_cutoff {ι : Type*} (s : Finset ι) (q b : ι → ℝ)
    (R : ℝ) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ i ∈ s, 0 ≤ b i)
    (he : ∑ i ∈ s, b i ^ 2 ≤ M ^ 2) :
    ∑ i ∈ s, (Real.sqrt (q i) * b i)^3 ≤ (Real.sqrt R * M)^3 +
      ∑ i ∈ s, (if R ≤ q i then (Real.sqrt (q i) * b i)^3 else 0) := by
  let a (i : ι) := Real.sqrt (q i) * b i
  let high (i : ι) := if R ≤ q i then a i^3 else 0
  let D := Real.sqrt R ^ 3 * M
  have hD : 0 ≤ D := mul_nonneg (pow_nonneg (Real.sqrt_nonneg R) 3) hM
  have point (i : ι) (hi : i ∈ s) : a i^3 ≤ D*b i^2 + high i := by
    by_cases h : R ≤ q i
    · rw [show high i = a i^3 from if_pos h]
      exact le_add_of_nonneg_left (mul_nonneg hD (sq_nonneg (b i)))
    · rw [show high i = 0 from if_neg h, add_zero]
      have hbi : b i ≤ M := (sq_le_sq₀ (hb i hi) hM).mp
        ((Finset.single_le_sum (f := fun j => b j^2)
          (fun j (_ : j ∈ s) => sq_nonneg (b j)) hi).trans he)
      have hq := pow_le_pow_left₀ (Real.sqrt_nonneg (q i))
        (Real.sqrt_le_sqrt (le_of_lt (lt_of_not_ge h))) 3
      change (Real.sqrt (q i)*b i)^3 ≤ (Real.sqrt R ^ 3 * M)*b i^2
      rw [mul_pow]
      calc
        _ ≤ Real.sqrt R ^ 3 * b i^3 :=
          mul_le_mul_of_nonneg_right hq (pow_nonneg (hb i hi) 3)
        _ ≤ _ := by
          nlinarith only [mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hbi (sq_nonneg (b i)))
            (pow_nonneg (Real.sqrt_nonneg R) 3)]
  change ∑ i ∈ s, a i^3 ≤ (Real.sqrt R*M)^3 + ∑ i ∈ s, high i
  calc
    _ ≤ ∑ i ∈ s, (D*b i^2 + high i) := Finset.sum_le_sum point
    _ = D*(∑ i ∈ s, b i^2) + ∑ i ∈ s, high i := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ D*M^2 + ∑ i ∈ s, high i :=
      add_le_add_left (mul_le_mul_of_nonneg_left he hD) _ |>.trans_eq (add_comm _ _)
    _ = _ := by dsimp [D]; ring
```

```lean
open MeasureTheory

private theorem angular_factorization (u v s r : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let F := Real.sqrt (u * v) * s / r^2
    let G := u * Real.sqrt (u * v) / r
    F * G = u^2 * v * s / r^3 ∧
    F^2 = u * v * s^2 / r^4 ∧
    G^2 = u^3 * v / r^2 := by
  dsimp only
  have h := Real.sq_sqrt (mul_nonneg hu hv)
  simp only [div_eq_mul_inv, ← inv_pow]
  constructor
  · linear_combination u * s * (r⁻¹)^3 * h
  constructor
  · linear_combination s^2 * (r⁻¹)^4 * h
  · linear_combination u^2 * (r⁻¹)^2 * h

private theorem angular_integral_cs {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F G : X → ℝ} (hF : MemLp F 2 μ) (hG : MemLp G 2 μ)
    (hFn : ∀ z, 0 ≤ F z) (hGn : ∀ z, 0 ≤ G z) :
    (∫ z, F z * G z ∂μ)^2 ≤ (∫ z, F z ^ 2 ∂μ) * ∫ z, G z ^ 2 ∂μ := by
  have hpq : (2 : ℝ).HolderConjugate 2 := by
    first | exact Real.HolderConjugate.two_two | exact? 
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Filter.Eventually.of_forall hFn) (Filter.Eventually.of_forall hGn)
    (μ := μ) (by simpa using hF) (by simpa using hG)
  have hs : (∫ z, F z * G z ∂μ) ≤
      Real.sqrt (∫ z, F z ^ 2 ∂μ) * Real.sqrt (∫ z, G z ^ 2 ∂μ) := by
    simpa only [Real.rpow_ofNat, Real.sqrt_eq_rpow] using h
  calc
    _ ≤ (Real.sqrt (∫ z, F z ^ 2 ∂μ) * Real.sqrt (∫ z, G z ^ 2 ∂μ))^2 :=
      pow_le_pow_left₀ (integral_nonneg fun z => mul_nonneg (hFn z) (hGn z)) hs 2
    _ = _ := by
      rw [mul_pow, Real.sq_sqrt (integral_nonneg fun z => sq_nonneg (F z)),
        Real.sq_sqrt (integral_nonneg fun z => sq_nonneg (G z))]

private abbrev AngularSpace := EuclideanSpace ℝ (Fin 3)

theorem vort_stretch_kernel_sq (a : AngularSpace → ℝ) (s : AngularSpace × AngularSpace → ℝ)
    (ha : ∀ x, 0 ≤ a x) (hs : ∀ z, 0 ≤ s z)
    (hF : MemLp (fun z : AngularSpace × AngularSpace =>
      Real.sqrt (a z.1 * a z.2) * s z / ‖z.1 - z.2‖^2) 2)
    (hG : MemLp (fun z : AngularSpace × AngularSpace =>
      a z.1 * Real.sqrt (a z.1 * a z.2) / ‖z.1 - z.2‖) 2) :
    (∫ z : AngularSpace × AngularSpace, a z.1 ^ 2 * a z.2 * s z / ‖z.1 - z.2‖^3)^2 ≤
      (∫ z : AngularSpace × AngularSpace, a z.1 * a z.2 * s z ^ 2 / ‖z.1 - z.2‖^4) *
       ∫ z : AngularSpace × AngularSpace, a z.1 ^ 3 * a z.2 / ‖z.1 - z.2‖^2 := by
  let F (z : AngularSpace × AngularSpace) :=
    Real.sqrt (a z.1 * a z.2) * s z / ‖z.1 - z.2‖^2
  let G (z : AngularSpace × AngularSpace) :=
    a z.1 * Real.sqrt (a z.1 * a z.2) / ‖z.1 - z.2‖
  have h (z : AngularSpace × AngularSpace) :
      F z * G z = a z.1 ^ 2 * a z.2 * s z / ‖z.1 - z.2‖^3 ∧
      F z ^ 2 = a z.1 * a z.2 * s z ^ 2 / ‖z.1 - z.2‖^4 ∧
      G z ^ 2 = a z.1 ^ 3 * a z.2 / ‖z.1 - z.2‖^2 :=
    angular_factorization _ _ _ _ (ha z.1) (ha z.2)
  have hcs := angular_integral_cs (F := F) (G := G) hF hG
    (fun z => div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hs z)) (sq_nonneg _))
    (fun z => div_nonneg (mul_nonneg (ha z.1) (Real.sqrt_nonneg _)) (norm_nonneg _))
  simpa only [fun z => (h z).1, fun z => (h z).2.1, fun z => (h z).2.2] using hcs
```

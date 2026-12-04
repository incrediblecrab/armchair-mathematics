```lean
open MeasureTheory Set
open scoped BigOperators

noncomputable def annMoment {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (n : X → Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  ∫ x, n x i * n x j ∂μ

def annDot (a b : Fin 3 → ℝ) : ℝ := ∑ i, a i * b i

private theorem annDot_sq (a b : Fin 3 → ℝ) :
    annDot a b ^ 2 = ∑ i, ∑ j, (a i * a j) * (b i * b j) := by
  simp only [annDot, Fin.sum_univ_three]
  ring

private theorem annThree {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : Fin 3 → X → ℝ} {c : Fin 3 → ℝ}
    (h : ∀ i, Integrable (F i) μ ∧ (∫ x, F i x ∂μ) = c i) :
    Integrable (fun x => ∑ i, F i x) μ ∧
      (∫ x, ∑ i, F i x ∂μ) = ∑ i, c i := by
  simp only [Fin.sum_univ_three, add_assoc]
  have h12 : Integrable (fun x => F 1 x + F 2 x) μ := (h 1).1.add (h 2).1
  refine ⟨(h 0).1.add h12, ?_⟩
  rw [integral_add (h 0).1 h12, integral_add (h 1).1 (h 2).1,
    (h 0).2, (h 1).2, (h 2).2]

private theorem annContract {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (n : X → Fin 3 → ℝ) (hn : ∀ i j, Integrable (fun x => n x i * n x j) μ)
    (c : Fin 3 → Fin 3 → ℝ) :
    Integrable (fun x => ∑ i, ∑ j, c i j * (n x i * n x j)) μ ∧
      (∫ x, ∑ i, ∑ j, c i j * (n x i * n x j) ∂μ) =
        ∑ i, ∑ j, c i j * annMoment μ n i j := by
  apply annThree
  intro i
  apply annThree
  intro j
  exact ⟨(hn i j).const_mul _, by simp [annMoment, integral_const_mul]⟩

theorem annular_weighted_angle_identity
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (η : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure η]
    (n : X → Fin 3 → ℝ) (m : Y → Fin 3 → ℝ)
    (hn : ∀ i j, Integrable (fun x => n x i * n x j) μ)
    (hm : ∀ i j, Integrable (fun y => m y i * m y j) η) :
    (∫ x, ∫ y, 1 - annDot (n x) (m y) ^ 2 ∂η ∂μ) =
      μ.real univ * η.real univ -
        ∑ i, ∑ j, annMoment μ n i j * annMoment η m i j := by
  have inner_eq (x : X) :
      (∫ y, 1 - annDot (n x) (m y) ^ 2 ∂η) =
        η.real univ - ∑ i, ∑ j, annMoment η m i j * (n x i * n x j) := by
    have hi := annContract η m hm (fun i j => n x i * n x j)
    simp_rw [annDot_sq]
    rw [integral_sub (integrable_const _) hi.1, hi.2]
    simp [Measure.real, integral_const, smul_eq_mul, mul_comm]
  have ho := annContract μ n hn (annMoment η m)
  simp_rw [inner_eq]
  rw [integral_sub (integrable_const _) ho.1, ho.2]
  simp [Measure.real, integral_const, smul_eq_mul, mul_comm]

noncomputable def annPoissonRad (s r : ℝ) : ℝ :=
  s / (Real.pi ^ 2 * (s ^ 2 + r ^ 2) ^ 2)

theorem annular_kernel_domination {l r : ℝ} (hl : 0 < l)
    (hlo : l ≤ r) (hhi : r ≤ 2*l) :
    1 / r^3 ≤ (25 * Real.pi^2 / 2) * annPoissonRad (2*l) r := by
  have hr := hl.trans_le hlo
  have hd : 0 < (2*l)^2 + r^2 := by positivity
  have h24 : 0 ≤ 24*l-r := by linarith
  have hp : 0 ≤ (24*l-r)*r^2 + 16*l^2*r + 16*l^3 := by positivity
  have hpoly : ((2*l)^2+r^2)^2 ≤ 25*l*r^3 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hlo) hp]
  calc
    1 / r^3 ≤ (25*l) / ((2*l)^2+r^2)^2 :=
      (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith only [hpoly])
    _ = _ := by
      unfold annPoissonRad
      field_simp [Real.pi_ne_zero, hd.ne'] <;> ring

#check MeasureTheory.integral_prod
#check MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
#check MeasureTheory.Integrable.mono'
#check Real.le_sqrt_of_sq_le
```

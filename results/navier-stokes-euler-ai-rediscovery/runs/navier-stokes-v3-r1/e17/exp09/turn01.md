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
  refine ⟨(h 0).1.add ((h 1).1.add (h 2).1), ?_⟩
  rw [integral_add (h 0).1 ((h 1).1.add (h 2).1),
    integral_add (h 1).1 (h 2).1, (h 0).2, (h 1).2, (h 2).2]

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

-- Use dμ(x) = P_ℓ(z-x) a(x)^2 dx and dη(y) = P_ℓ(z-y) a(y) dy.
-- For unit directions the integrand is sin² of the angle; the last sum
-- is tr(Q₂ Q₁), since both second-moment matrices are symmetric.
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
```

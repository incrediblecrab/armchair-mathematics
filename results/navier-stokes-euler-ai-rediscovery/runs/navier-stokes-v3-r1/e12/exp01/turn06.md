```lean
open MeasureTheory
open scoped ENNReal

namespace HelicalTransfer

abbrev V := EuclideanSpace ℝ (Fin 3)

def triple (u a b : Fin 3 → ℝ) : ℝ :=
  u 0*a 1*b 2 + u 1*a 2*b 0 + u 2*a 0*b 1 -
  u 0*a 2*b 1 - u 1*a 0*b 2 - u 2*a 1*b 0

theorem independent_shifts (u v a b : Fin 3 → ℝ) (k l : ℝ) :
    triple (u+v) a b =
      triple u (a-k • u) b + triple v a (b-l • v) := by
  simp only [triple, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem abs_triple_le (u a b : V) :
    |triple u a b| ≤ 6*(‖u‖*‖a‖*‖b‖) := by
  have coord (v : V) (i : Fin 3) : |v i| ≤ ‖v‖ := by
    change ‖v i‖ ≤ ‖v‖
    first | apply PiLp.norm_apply_le | exact?
  have entry (i j k : Fin 3) :
      -(‖u‖*‖a‖*‖b‖) ≤ u i*a j*b k ∧ u i*a j*b k ≤ ‖u‖*‖a‖*‖b‖ := by
    apply abs_le.mp
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (coord u i) (coord a j) (abs_nonneg _) (norm_nonneg _))
      (coord b k) (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  obtain ⟨h₁, h₁'⟩ := entry 0 1 2
  obtain ⟨h₂, h₂'⟩ := entry 1 2 0
  obtain ⟨h₃, h₃'⟩ := entry 2 0 1
  obtain ⟨h₄, h₄'⟩ := entry 0 2 1
  obtain ⟨h₅, h₅'⟩ := entry 1 0 2
  obtain ⟨h₆, h₆'⟩ := entry 2 1 0
  unfold triple
  apply abs_le.mpr
  constructor <;> linarith

theorem pointwise_split (u v a b : V) (k l : ℝ) :
    |triple (u+v : V) a b| ≤
      6*(‖u‖*‖a-k • u‖*‖b‖ + ‖v‖*‖a‖*‖b-l • v‖) := by
  have he : triple (u+v : V) a b =
      triple u (a-k • u : V) b + triple v a (b-l • v : V) :=
    independent_shifts u v a b k l
  rw [he, mul_add]
  exact (abs_add_le ..).trans
    (add_le_add (abs_triple_le u (a-k • u) b) (abs_triple_le v a (b-l • v)))

theorem product_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p q r : ℝ≥0∞} [p.HolderTriple q r] (u v : X → ℝ)
    (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ) :
    eLpNorm (fun x => u x*v x) r μ ≤ eLpNorm u p μ * eLpNorm v q μ := by
  simpa using
    (eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm (p := p) (q := q) (r := r)
      (fun a b : ℝ => a*b) 1 continuous_mul hu hv
      (Filter.Eventually.of_forall fun x => by simp))

#check ENNReal.HolderTriple.mk
#check MeasureTheory.enorm_integral_le_lintegral_enorm
#check MeasureTheory.eLpNorm_one_eq_lintegral_enorm
#check MeasureTheory.eLpNorm_mono_ae
#check MeasureTheory.eLpNorm_add_le
#check MeasureTheory.eLpNorm_norm

end HelicalTransfer
```

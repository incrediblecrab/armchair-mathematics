```lean
open Set MeasureTheory
open scoped ENNReal

namespace Shift13Transfer

-- Unfold the count in three dimensions on a strip containing one site per line.
-- F need not be a fundamental parallelepiped adapted to the line direction.
theorem projected_count
    {Ω X Y G H : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [AddGroup G] [AddGroup H] [Countable G] [Countable H]
    [AddAction (G × H) X] [MeasurableConstVAdd (G × H) X]
    [AddAction G Y] {ν : Measure Ω} {μ : Measure X}
    [VAddInvariantMeasure (G × H) X μ]
    {F S : Set X} {B : Set Y} (hF : IsAddFundamentalDomain (G × H) F μ)
    (hS : MeasurableSet S) (hB : MeasurableSet B)
    (q : X → Y) (hm : Measurable q)
    (hq : ∀ (k : G × H) x, q (k +ᵥ x) = k.1 +ᵥ q x)
    (hs : ∀ (g : G) x, ∃! h : H, -(g,h) +ᵥ x ∈ S)
    {shift : Ω → X} (hlaw : MeasurePreserving shift ν (μ.restrict F)) :
    (∫⁻ ω, ∑' g : G, B.indicator (fun _ => (1 : ℝ≥0∞)) (-g +ᵥ q (shift ω)) ∂ν) =
      μ (S ∩ q ⁻¹' B) := by
  classical
  let D := S ∩ q ⁻¹' B
  have hD : MeasurableSet D := hS.inter (hB.preimage hm)
  have he (x : X) :
      (∑' k : G × H, D.indicator (fun _ => (1 : ℝ≥0∞)) (-k +ᵥ x)) =
        ∑' g : G, B.indicator (fun _ => (1 : ℝ≥0∞)) (-g +ᵥ q x) := by
    rw [ENNReal.tsum_prod']
    refine tsum_congr fun g => ?_
    obtain ⟨h, hh, huniq⟩ := hs g x
    rw [tsum_eq_single h]
    · have hp : q (-(g,h) +ᵥ x) = -g +ᵥ q x := hq _ _
      by_cases hb : -g +ᵥ q x ∈ B <;> simp [D, Set.indicator, hh, hp, hb]
    · intro k hk
      have hnot : -(g,k) +ᵥ x ∉ S := fun ht => hk (huniq k ht)
      simp [D, Set.indicator, hnot]
  simpa only [he] using latticeShift_periodized_count hF hD hlaw

theorem unique_strip (t : ℝ) : ∃! k : ℤ, t - (k : ℝ) ∈ Ico (0 : ℝ) 1 := by
  refine ⟨⌊t⌋, ⟨sub_nonneg.mpr (Int.floor_le t), by linarith [Int.lt_floor_add_one t]⟩, ?_⟩
  intro k hk
  apply Eq.symm
  apply Int.floor_eq_iff.mpr
  constructor <;> linarith [hk.1, hk.2]

theorem normalized_strip_mass {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    [SigmaFinite μ] (B : Set Y) :
    (volume.prod μ) (((Ico (0 : ℝ) 1) ×ˢ (univ : Set Y)) ∩
      (Prod.snd : ℝ × Y → Y) ⁻¹' B) = μ B := by
  have he : (((Ico (0 : ℝ) 1) ×ˢ (univ : Set Y)) ∩ (Prod.snd : ℝ × Y → Y) ⁻¹' B) =
      Ico (0 : ℝ) 1 ×ˢ B := by ext x; simp
  rw [he, Measure.prod_prod, Real.volume_Ico]
  simp

end Shift13Transfer

#check IsAddFundamentalDomain.lintegral_eq_tsum'
#check IsAddFundamentalDomain.map
#check ZSpan.isAddFundamentalDomain
#check Measure.euclideanHausdorffMeasure
#check Measure.euclideanHausdorffMeasure_eq_volume
#check Isometry.euclideanHausdorffMeasure_image
#check Real.map_matrix_volume_pi_eq_smul_volume_pi
```

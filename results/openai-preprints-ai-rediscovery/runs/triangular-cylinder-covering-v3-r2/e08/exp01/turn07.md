```lean
open Set MeasureTheory
open scoped ENNReal

namespace Shift13Transfer

theorem unique_strip (t : ℝ) : ∃! k : ℤ, t - (k : ℝ) ∈ Ico (0 : ℝ) 1 := by
  refine ⟨⌊t⌋, ⟨sub_nonneg.mpr (Int.floor_le t), by linarith [Int.lt_floor_add_one t]⟩, ?_⟩
  intro k hk
  apply Eq.symm
  apply Int.floor_eq_iff.mpr
  constructor <;> linarith [hk.1, hk.2]

-- The original fundamental domain is fixed; only the indexing equivalence changes by axis.
theorem projected_count
    {Ω X Y G I : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [AddGroup G] [Countable G] [Countable I]
    [AddAction G X] [MeasurableConstVAdd G X]
    {ν : Measure Ω} {μ : Measure X} [VAddInvariantMeasure G X μ]
    {F : Set X} (hF : IsAddFundamentalDomain G F μ)
    (e : I × ℤ ≃ G) (q : X → Y) (height : X → ℝ)
    (hq : Measurable q) (ht : Measurable height)
    (line : I → X → Y) (offset : I → X → ℝ)
    (hline : ∀ i k x, q (-(e (i,k)) +ᵥ x) = line i x)
    (hheight : ∀ i k x, height (-(e (i,k)) +ᵥ x) = offset i x - k)
    {shift : Ω → X} (hlaw : MeasurePreserving shift ν (μ.restrict F))
    {B : Set Y} (hB : MeasurableSet B) :
    (∫⁻ ω, ∑' i : I, B.indicator (fun _ => (1 : ℝ≥0∞)) (line i (shift ω)) ∂ν) =
      μ ((height ⁻¹' Ico (0 : ℝ) 1) ∩ q ⁻¹' B) := by
  classical
  let D := (height ⁻¹' Ico (0 : ℝ) 1) ∩ q ⁻¹' B
  have hD : MeasurableSet D := (measurableSet_Ico.preimage ht).inter (hB.preimage hq)
  have he (x : X) :
      (∑' g : G, D.indicator (fun _ => (1 : ℝ≥0∞)) (-g +ᵥ x)) =
        ∑' i : I, B.indicator (fun _ => (1 : ℝ≥0∞)) (line i x) := by
    rw [← e.tsum_eq (fun g : G => D.indicator (fun _ => (1 : ℝ≥0∞)) (-g +ᵥ x)),
      tsum_prod']
    refine tsum_congr fun i => ?_
    obtain ⟨k, hk, hu⟩ := unique_strip (offset i x)
    have hmem (j : ℤ) : -(e (i,j)) +ᵥ x ∈ D ↔
        (offset i x - j ∈ Ico (0 : ℝ) 1 ∧ line i x ∈ B) := by
      change (_ ∈ Ico _ _ ∧ _ ∈ B) ↔ _
      rw [hheight, hline]
    rw [tsum_eq_single k]
    · by_cases hb : line i x ∈ B
      · rw [indicator_of_mem ((hmem k).mpr ⟨hk,hb⟩), indicator_of_mem hb]
      · rw [indicator_of_notMem (fun hd => hb ((hmem k).mp hd).2), indicator_of_notMem hb]
    · intro j hj
      exact indicator_of_notMem (fun hd => hj (hu j ((hmem j).mp hd).1)) _
  simpa only [he] using latticeShift_periodized_count hF hD hlaw

theorem normalized_strip_mass {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    [SigmaFinite μ] (B : Set Y) :
    (volume.prod μ) (((Ico (0 : ℝ) 1) ×ˢ (univ : Set Y)) ∩
      (Prod.snd : ℝ × Y → Y) ⁻¹' B) = μ B := by
  have he : (((Ico (0 : ℝ) 1) ×ˢ (univ : Set Y)) ∩ (Prod.snd : ℝ × Y → Y) ⁻¹' B) =
      Ico (0 : ℝ) 1 ×ˢ B := by ext x; simp
  rw [he, Measure.prod_prod, Real.volume_Ico]
  simp

end Shift13Transfer

#find Measure.euclideanHausdorffMeasure _ = volume
#find volume = Measure.euclideanHausdorffMeasure _
#find MeasurePreserving _ (volume : Measure (EuclideanSpace ℝ (Fin 2))) (volume : Measure (Fin 2 → ℝ))
#find MeasurePreserving _ (volume : Measure (Fin 2 → ℝ)) (volume : Measure (EuclideanSpace ℝ (Fin 2)))
#find volume (ZSpan.fundamentalDomain _) = _
#check ZSpan.fundamentalDomain
#check ZSpan.isAddFundamentalDomain
#check Isometry.euclideanHausdorffMeasure_image
```

```lean
namespace MeshCertificate

open scoped ENNReal

theorem pixel_budget {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (s : Finset ι) (tag : ι → κ) (w : ι → ℝ≥0∞)
    (cell : κ → Set Space) (μ : Measure Space) (D : Set Space)
    (hm : ∀ j, MeasurableSet (cell j))
    (hd : ∀ i j, i ≠ j → Disjoint (cell i) (cell j))
    (hcap : ∀ j, (∑ i, if tag i = j then w i else 0) ≤ μ (cell j))
    (hin : ∀ i ∈ s, cell (tag i) ⊆ D) :
    (∑ i ∈ s, w i) ≤ μ D := by
  classical
  let t := s.image tag
  have hdis : (↑t : Set κ).PairwiseDisjoint cell := by
    intro i _ j _ hij
    exact hd i j hij
  have hmeas : ∀ j ∈ t, MeasurableSet (cell j) := fun j _ => hm j
  calc
    (∑ i ∈ s, w i) = ∑ j ∈ t, ∑ i ∈ s, if tag i = j then w i else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      have ht : tag i ∈ t := Finset.mem_image_of_mem tag hi
      simp [ht]
    _ ≤ ∑ j ∈ t, μ (cell j) := by
      apply Finset.sum_le_sum
      intro j _
      refine le_trans ?_ (hcap j)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
        (fun _ _ _ => bot_le)
    _ = μ (⋃ j ∈ t, cell j) := (measure_biUnion_finset hdis hmeas).symm
    _ ≤ μ D := by
      apply measure_mono
      intro p hp
      obtain ⟨j, hj, hjp⟩ := Set.mem_iUnion₂.mp hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      exact hin i hi hjp

theorem weighted_overlap {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (μ : Measure α) (B : Set α) (A : ι → Set α) (hA : ∀ i, MeasurableSet (A i))
    (w : ι → ℝ≥0∞) (H : ℝ≥0∞)
    (h : ∀ p, (∑ i, (A i).indicator (fun _ => w i) p) ≤ H) :
    (∑ i, w i * μ (B ∩ A i)) ≤ H * μ B := by
  classical
  let f (i : ι) := (A i).indicator (fun _ => w i)
  have hf (i : ι) : Measurable (f i) := measurable_const.indicator (hA i)
  have heq (i : ι) : (∫⁻ p, f i p ∂μ.restrict B) = w i * μ (B ∩ A i) := by
    simp [f, lintegral_indicator (hA i), Measure.restrict_apply (hA i), inter_comm]
  calc
    (∑ i, w i * μ (B ∩ A i)) = ∑ i, ∫⁻ p, f i p ∂μ.restrict B := by simp only [heq]
    _ = ∫⁻ p, ∑ i, f i p ∂μ.restrict B := by
      symm
      exact lintegral_finset_sum _ (fun i _ => (hf i).aemeasurable)
    _ ≤ ∫⁻ _, H ∂μ.restrict B := lintegral_mono h
    _ = H * μ B := by simp

theorem smoothing_cover_budget {ι κ α β : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure α) (S : Set α) (hS : 1 ≤ ν S)
    (w : ι → ℝ≥0∞) (Q H : ℝ≥0∞) (E : ι → κ → Set α)
    (μ : Measure β) (B : κ → Set β) (D : κ → ι → Set β)
    (hD : ∀ j i, MeasurableSet (D j i))
    (hcover : ∀ i, S ⊆ ⋃ j, E i j)
    (hkernel : ∀ i j, Q * ν (E i j) ≤ μ (B j ∩ D j i))
    (hoverlap : ∀ j p, (∑ i, (D j i).indicator (fun _ => w i) p) ≤ H) :
    Q * ∑ i, w i ≤ H * ∑ j, μ (B j) := by
  classical
  have hone (i : ι) : 1 ≤ ∑ j, ν (E i j) :=
    hS.trans ((measure_mono (hcover i)).trans (measure_iUnion_fintype_le ν (E i)))
  calc
    Q * ∑ i, w i = ∑ i, w i * (Q * 1) := by simp [Finset.mul_sum, mul_comm]
    _ ≤ ∑ i, w i * (Q * ∑ j, ν (E i j)) := by
      exact Finset.sum_le_sum (fun i _ => by gcongr; exact hone i)
    _ = ∑ j, ∑ i, w i * (Q * ν (E i j)) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ ∑ j, ∑ i, w i * μ (B j ∩ D j i) := by
      gcongr with j hj i hi
      exact hkernel i j
    _ ≤ ∑ j, H * μ (B j) := Finset.sum_le_sum (fun j _ =>
      weighted_overlap μ (B j) (D j) (hD j) w H (hoverlap j))
    _ = H * ∑ j, μ (B j) := (Finset.mul_sum ..).symm

end MeshCertificate
```

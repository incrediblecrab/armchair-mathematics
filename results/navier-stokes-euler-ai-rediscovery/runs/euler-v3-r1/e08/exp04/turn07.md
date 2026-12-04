```lean
namespace HalvingAction

theorem exhaustion_charge {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (H : ℕ → ℕ → Set A) (q : A → ENNReal) {B : ENNReal}
    (hH : ∀ n j, MeasurableSet (H n j)) (hq : Measurable q)
    (inc : ∀ j, Monotone (fun n => H n j))
    (budget : ∀ n, (∑' j, ∫⁻ a in H n j, q a ∂μ) ≤ B) :
    (∑' j, ∫⁻ a in ⋃ n, H n j, q a ∂μ) ≤ B := by
  classical
  have mi (j : ℕ) : Monotone (fun n => (H n j).indicator q) := by
    intro n m hnm a
    by_cases ha : a ∈ H n j
    · simp [ha, inc j hnm ha]
    · simp [ha]
  have point (j : ℕ) (a : A) :
      (⋃ n, H n j).indicator q a = ⨆ n, (H n j).indicator q a := by
    by_cases ha : a ∈ ⋃ n, H n j
    · obtain ⟨n, hn⟩ := mem_iUnion.mp ha
      rw [indicator_of_mem ha]
      apply le_antisymm
      · exact le_iSup_of_le n (by simp [hn])
      · apply iSup_le
        intro m
        by_cases hm : a ∈ H m j <;> simp [hm]
    · have hn (n : ℕ) : a ∉ H n j := fun h => ha (mem_iUnion_of_mem n h)
      simp [ha, hn]
  have row (j : ℕ) : (∫⁻ a in ⋃ n, H n j, q a ∂μ) =
      ⨆ n, ∫⁻ a in H n j, q a ∂μ := by
    rw [← lintegral_indicator (MeasurableSet.iUnion (fun n => hH n j)) q]
    simp_rw [point j]
    rw [lintegral_iSup (fun n => hq.indicator (hH n j)) (mi j)]
    simp_rw [lintegral_indicator (hH _ j) q]
  have mw : Monotone (fun n j => ∫⁻ a in H n j, q a ∂μ) := by
    intro n m hnm j
    exact lintegral_mono_set (inc j hnm)
  have meas (n : ℕ) : Measurable (fun j => ∫⁻ a in H n j, q a ∂μ) :=
    measurable_of_countable _
  calc
    _ = ∑' j, ⨆ n, ∫⁻ a in H n j, q a ∂μ := by simp_rw [row]
    _ = ∫⁻ j : ℕ, (⨆ n, ∫⁻ a in H n j, q a ∂μ) ∂Measure.count := by
      rw [lintegral_count]
    _ = ⨆ n, ∫⁻ j : ℕ, (∫⁻ a in H n j, q a ∂μ) ∂Measure.count :=
      lintegral_iSup meas mw
    _ ≤ B := by
      apply iSup_le
      intro n
      simpa only [lintegral_count] using budget n

def hitDuring {A : Type*} (r : A → ℝ → ℝ) (I : Set ℝ) (j : ℕ) : Set A :=
  {a | ∃ t ∈ I, (2 : ℝ) ^ (j+1) * r a t ≤ r a 0}

theorem preterminal_budget {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (r : A → ℝ → ℝ) (q : A → ENNReal) (hq : Measurable q)
    {τ : ℕ → ℝ} {T E : ℝ} (inc : Monotone τ)
    (hlt : ∀ n, τ n < T) (cofinal : ∀ s < T, ∃ n, s ≤ τ n)
    (hm : ∀ n j, MeasurableSet (hitDuring r (Icc 0 (τ n)) j))
    (budget : ∀ n, (∑' j, ∫⁻ a in hitDuring r (Icc 0 (τ n)) j, q a ∂μ) ≤
      ENNReal.ofReal E * ENNReal.ofReal (τ n)) :
    (∑' j, ∫⁻ a in hitDuring r (Ico 0 T) j, q a ∂μ) ≤
      ENNReal.ofReal E * ENNReal.ofReal T := by
  have mono (j : ℕ) : Monotone (fun n => hitDuring r (Icc 0 (τ n)) j) := by
    rintro n m hnm a ⟨t, ht, hh⟩
    exact ⟨t, ⟨ht.1, ht.2.trans (inc hnm)⟩, hh⟩
  have he (j : ℕ) : hitDuring r (Ico 0 T) j = ⋃ n, hitDuring r (Icc 0 (τ n)) j := by
    ext a
    constructor
    · rintro ⟨t, ht, hh⟩
      obtain ⟨n, hn⟩ := cofinal t ht.2
      exact mem_iUnion.mpr ⟨n, t, ⟨ht.1, hn⟩, hh⟩
    · intro ha
      obtain ⟨n, t, ht, hh⟩ := mem_iUnion.mp ha
      exact ⟨t, ⟨ht.1, ht.2.trans_lt (hlt n)⟩, hh⟩
  simp_rw [he]
  apply exhaustion_charge μ (fun n j => hitDuring r (Icc 0 (τ n)) j) q hm hq mono
  intro n
  exact (budget n).trans (mul_le_mul_left' (ENNReal.ofReal_le_ofReal (hlt n).le) _)

theorem no_common_positive_charge {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (H : ℕ → Set A) (q : A → ENNReal)
    (hfin : (∑' j, ∫⁻ a in H j, q a ∂μ) < ⊤) :
    (∫⁻ a in ⋂ j, H j, q a ∂μ) = 0 := by
  by_contra hn
  have hle (j : ℕ) : (∫⁻ a in ⋂ k, H k, q a ∂μ) ≤ ∫⁻ a in H j, q a ∂μ :=
    lintegral_mono_set (iInter_subset _ j)
  have hs : (∑' _j : ℕ, ∫⁻ a in ⋂ k, H k, q a ∂μ) ≤
      ∑' j, ∫⁻ a in H j, q a ∂μ := ENNReal.tsum_le_tsum hle
  have ht : (∑' _j : ℕ, ∫⁻ a in ⋂ k, H k, q a ∂μ) = ⊤ := by
    first | exact ENNReal.tsum_const_eq_top_of_ne_zero hn | solve_by_elim | exact?
  rw [ht] at hs
  exact (not_le_of_gt hfin) hs

end HalvingAction
```

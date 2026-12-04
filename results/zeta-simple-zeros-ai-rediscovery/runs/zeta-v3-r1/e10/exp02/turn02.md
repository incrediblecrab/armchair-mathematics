```lean
namespace BandPlancherel

open MeasureTheory Set
open scoped FourierTransform

theorem packet_energy {ι : Type*} (s : Finset ι) (v : ι → ℝ)
    (a : ι → ℂ) {h : ℝ} (hh : 0 ≤ h)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      Disjoint (Ico (v i) (v i + h)) (Ico (v j) (v j + h))) :
    (∫ x : ℝ, ‖∑ i ∈ s, (Ico (v i) (v i + h)).indicator (fun _ => a i) x‖ ^ 2) =
      h * ∑ i ∈ s, ‖a i‖ ^ 2 := by
  classical
  let B (i : ι) := Ico (v i) (v i + h)
  have diag (x : ℝ) :
      ‖∑ i ∈ s, (B i).indicator (fun _ => a i) x‖ ^ 2 =
        ∑ i ∈ s, (B i).indicator (fun _ => ‖a i‖ ^ 2) x := by
    by_cases hex : ∃ j ∈ s, x ∈ B j
    · obtain ⟨j, hj, hxj⟩ := hex
      have single {M : Type} [AddCommMonoid M] (b : ι → M) :
          (∑ i ∈ s, (B i).indicator (fun _ => b i) x) = b j := by
        rw [Finset.sum_eq_single j]
        · simp [Set.indicator, hxj]
        · intro i hi hij
          have hout : x ∉ B i := fun hx => disjoint_left.mp (hsep i hi j hj hij) hx hxj
          simp [Set.indicator, hout]
        · exact fun hn => (hn hj).elim
      rw [single a, single (fun i => ‖a i‖ ^ 2)]
    · have zeroSum {M : Type} [AddCommMonoid M] (b : ι → M) :
          (∑ i ∈ s, (B i).indicator (fun _ => b i) x) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have hout : x ∉ B i := fun hx => hex ⟨i, hi, hx⟩
        simp [Set.indicator, hout]
      rw [zeroSum a, zeroSum (fun i => ‖a i‖ ^ 2)]
      simp
  have hint (i : ι) : Integrable ((B i).indicator (fun _ => ‖a i‖ ^ 2)) := by
    apply (integrable_indicator_iff measurableSet_Ico).2
    exact integrableOn_const (by simp [B, Real.volume_Ico])
  change (∫ x : ℝ, ‖∑ i ∈ s, (B i).indicator (fun _ => a i) x‖ ^ 2) = _
  simp_rw [diag]
  rw [integral_finsetSum _ (fun i _ => hint i), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_indicator measurableSet_Ico, setIntegral_const]
  change (volume (Ico (v i) (v i + h))).toReal * ‖a i‖ ^ 2 = _
  simp [Real.volume_Ico, ENNReal.toReal_ofReal hh]

#find (𝓕 (_ : ℝ → ℂ)) _ = _
#find (𝓕 (_ : ℝ → ℂ)) =ᵐ[volume] _
#find ⇑(𝓕 (_ : Lp ℂ 2 (volume : Measure ℝ))) =ᵐ[volume] _
#find ‖𝓕 (_ : Lp ℂ 2 (volume : Measure ℝ))‖ = _
#find (∫ x : ℝ, ‖(𝓕 (_ : ℝ → ℂ)) x‖ ^ 2) = _
#find MemLp (( _ : Set ℝ).indicator (fun _ => (_ : ℂ))) _ volume

end BandPlancherel
```

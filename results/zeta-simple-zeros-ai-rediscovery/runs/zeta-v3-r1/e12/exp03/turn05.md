```lean
namespace TwoSampleCount

open Filter Topology

noncomputable section

def weight : ℂ → ℕ :=
  {ρ : ℂ | IsNontrivialZero ρ ∧ 0 < ρ.im}.indicator zetaZeroOrder

def sample (a T : ℝ) (ρ : ℂ) : ℝ :=
  (weight ρ : ℝ) * (a / (a^2 + (ρ.im / T)^2))

private theorem diff_eq (T : ℝ) (ρ : ℂ) :
    (10/3) * (sample 1 T ρ - (1/2) * sample 2 T ρ) =
      (weight ρ : ℝ) * (10 / ((1 + (ρ.im/T)^2) * (4 + (ρ.im/T)^2))) := by
  unfold sample
  generalize ρ.im / T = u
  have h₁ : 0 < 1 + u^2 := by positivity
  have h₄ : 0 < 4 + u^2 := by positivity
  norm_num <;> field_simp [h₁.ne', h₄.ne'] <;> ring

private theorem finsum_nat_le_of_hasSum {ι : Type*} (f : ι → ℕ) {g : ι → ℝ}
    {a : ℝ} (hg : HasSum g a) (hle : ∀ i, (f i : ℝ) ≤ g i) :
    ((finsum f : ℕ) : ℝ) ≤ a := by
  classical
  have hn (i : ι) : 0 ≤ g i := (Nat.cast_nonneg (f i)).trans (hle i)
  by_cases hf : (Function.support f).Finite
  · rw [finsum_eq_sum_of_support_subset f (s := hf.toFinset) (by simp), Nat.cast_sum,
      ← hg.tsum_eq]
    exact (Finset.sum_le_sum (fun i _ => hle i)).trans
      (hg.summable.sum_le_tsum _ (fun i _ => hn i))
  · rw [finsum_of_not_hasFiniteSupport hf, Nat.cast_zero, ← hg.tsum_eq]
    exact tsum_nonneg hn

theorem count_le {T A B : ℝ} (hT : 0 < T)
    (h₁ : HasSum (sample 1 T) A) (h₂ : HasSum (sample 2 T) B) :
    (zeroCount T : ℝ) ≤ (10/3) * (A - (1/2) * B) := by
  classical
  have hs : HasSum (fun ρ => (10/3) * (sample 1 T ρ - (1/2) * sample 2 T ρ))
      ((10/3) * (A - (1/2) * B)) := (h₁.sub (h₂.mul_left _)).mul_left _
  rw [zeroCount, finsum_mem_def]
  apply finsum_nat_le_of_hasSum ((nontrivialZerosUpTo T).indicator zetaZeroOrder) hs
  intro ρ
  rw [diff_eq]
  by_cases hz : ρ ∈ nontrivialZerosUpTo T
  · have hm : ρ ∈ {z : ℂ | IsNontrivialZero z ∧ 0 < z.im} := ⟨hz.1, hz.2.1⟩
    have hw : weight ρ = zetaZeroOrder ρ := Set.indicator_of_mem hm _
    rw [Set.indicator_of_mem hz, hw]
    have hu : 0 ≤ ρ.im / T := div_nonneg hz.2.1.le hT.le
    have hv : ρ.im / T ≤ 1 := (div_le_one hT).mpr hz.2.2
    have hsq : (ρ.im / T)^2 ≤ 1 := by
      nlinarith only [hv, mul_nonneg hu (sub_nonneg.mpr hv)]
    have hb := mul_le_mul
      (show 1 + (ρ.im/T)^2 ≤ 2 by linarith)
      (show 4 + (ρ.im/T)^2 ≤ 5 by linarith) (by positivity) (by norm_num)
    apply le_mul_of_one_le_right (Nat.cast_nonneg _)
    apply (le_div_iff₀ (by positivity : 0 < (1 + (ρ.im/T)^2) * (4 + (ρ.im/T)^2))).mpr
    linarith only [hb]
  · have hn : 0 ≤ (weight ρ : ℝ) * (10 / ((1 + (ρ.im/T)^2) * (4 + (ρ.im/T)^2))) := by
      positivity
    simpa [Set.indicator, hz] using hn

theorem denominator_of_sample_limits (A B : ℝ → ℝ)
    (h₁ : ∀ᶠ T in atTop, HasSum (sample 1 T) (A T))
    (h₂ : ∀ᶠ T in atTop, HasSum (sample 2 T) (B T))
    (hA : Tendsto (fun T => A T / (T * Real.log T)) atTop (𝓝 (1/4)))
    (hB : Tendsto (fun T => B T / (T * Real.log T)) atTop (𝓝 (1/4)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, (zeroCount T : ℝ) ≤ (5/12 + ε) * (T * Real.log T) := by
  have hlim : Tendsto
      (fun T => (10/3) * (A T / (T * Real.log T) - (1/2) * (B T / (T * Real.log T))))
      atTop (𝓝 ((10/3) * (1/4 - (1/2) * (1/4)) : ℝ)) :=
    (hA.sub (hB.const_mul _)).const_mul _
  have hev := hlim.eventually (gt_mem_nhds
    (show (10/3 : ℝ) * (1/4 - (1/2) * (1/4)) < 5/12 + ε by linarith))
  filter_upwards [h₁, h₂, hev, eventually_gt_atTop (1 : ℝ)] with T ha hb he hT
  have ht : 0 < T := by linarith
  have hq : 0 < T * Real.log T := mul_pos ht (Real.log_pos hT)
  change (10/3) * (A T / (T * Real.log T) - (1/2) * (B T / (T * Real.log T))) <
    5/12 + ε at he
  have hdiv : ((10/3) * (A T - (1/2) * B T)) / (T * Real.log T) < 5/12 + ε := by
    calc
      _ = _ := by ring
      _ < _ := he
  exact (count_le ht ha hb).trans ((div_lt_iff₀ hq).mp hdiv).le

theorem sum_displacement {ι : Type*} {p q : ι → ℝ} {P c : ℝ}
    (hp : HasSum p P) (hq : ∀ i, 0 ≤ q i) (hc : c ≤ 1/2)
    (hd : ∀ i, |p i - q i| ≤ c * q i) :
    ∃ Q : ℝ, HasSum q Q ∧ |P - Q| ≤ c * Q := by
  classical
  have hdom (i : ι) : q i ≤ 2 * p i := by
    linarith only [(abs_le.mp (hd i)).1, mul_le_mul_of_nonneg_right hc (hq i)]
  have hmaj : Summable (fun i => 2 * p i) := (hp.mul_left (2 : ℝ)).summable
  have hs : Summable q := by
    first
    | exact Summable.of_nonneg_of_le hq hdom hmaj
    | exact summable_of_nonneg_of_le hq hdom hmaj
  let Q : ℝ := ∑' i, q i
  have hQ : HasSum q Q := hs.hasSum
  have he : HasSum (fun i => p i - q i) (P - Q) := hp.sub hQ
  have hu : HasSum (fun i => c * q i) (c * Q) := hQ.mul_left c
  have hl : HasSum (fun i => -(c * q i)) (-(c * Q)) := hu.neg
  have mono {f g : ι → ℝ} {x y : ℝ} (hf : HasSum f x) (hg : HasSum g y)
      (hle : ∀ i, f i ≤ g i) : x ≤ y := by
    first
    | exact hasSum_le hle hf hg
    | exact le_of_tendsto_of_tendsto' hf hg (fun s => Finset.sum_le_sum (fun i _ => hle i))
  exact ⟨Q, hQ, abs_le.mpr ⟨mono hl he (fun i => (abs_le.mp (hd i)).1),
    mono he hu (fun i => (abs_le.mp (hd i)).2)⟩⟩

theorem answer (κ : ℝ) (hκ : κ = 0) : SimpleCriticalLowerDensityAtLeast κ := by
  intro ε hε
  apply Filter.Eventually.of_forall
  intro T
  exact (mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ((le_of_eq hκ).trans hε.le)) (Nat.cast_nonneg (zeroCount T))).trans
      (Nat.cast_nonneg (simpleCriticalZeroCount T))

end
end TwoSampleCount

namespace RealGammaSample

noncomputable section

def L (x : ℝ) := Real.log (Real.Gamma x)

private theorem step {x : ℝ} (hx : 0 < x) : L (x+1) - L x = Real.log x := by
  rw [L, Real.Gamma_add_one hx.ne', Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne', L]
  ring

set_option maxHeartbeats 800000 in
theorem digamma_bounds {x : ℝ} (hx : 1 < x) :
    Real.log (x-1) ≤ deriv L x ∧ deriv L x ≤ Real.log x := by
  have hc : ConvexOn ℝ (Ioi 0) L := by
    unfold L
    first | exact Real.convexOn_log_Gamma | exact?
  have hx₀ : 0 < x := by linarith
  have hnot (n : ℕ) : x ≠ -(n : ℝ) := by
    have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    linarith
  have hG : DifferentiableAt ℝ Real.Gamma x := by
    first | exact Real.differentiableAt_Gamma hnot | exact?
  have hd : DifferentiableAt ℝ L x := hG.log (Real.Gamma_pos_of_pos hx₀).ne'
  have h₀ : x ∈ Ioi (0 : ℝ) := hx₀
  have h₁ : x-1 ∈ Ioi (0 : ℝ) := show 0 < x-1 by linarith
  have h₂ : x+1 ∈ Ioi (0 : ℝ) := show 0 < x+1 by linarith
  have h₃ : x-1 < x := by linarith
  have h₄ : x < x+1 := by linarith
  have hlo : (L x - L (x-1)) / (x-(x-1)) ≤ deriv L x :=
    hc.slope_le_deriv h₁ h₀ h₃ hd
  have hhi : deriv L x ≤ (L (x+1) - L x) / ((x+1)-x) := by
    first | exact hc.deriv_le_slope h₀ h₂ h₄ hd | exact?
  have hl := step (x := x-1) h₁
  rw [show x-1+1 = x by ring] at hl
  rw [hl, show x-(x-1) = 1 by ring, div_one] at hlo
  rw [step hx₀, show x+1-x = 1 by ring, div_one] at hhi
  exact ⟨hlo, hhi⟩

theorem digamma_error {x : ℝ} (hx : 1 < x) :
    0 ≤ Real.log x - deriv L x ∧ Real.log x - deriv L x ≤ 1/(x-1) := by
  obtain ⟨hl, hu⟩ := digamma_bounds hx
  have hp : 0 < x-1 := sub_pos.mpr hx
  have hx₀ : 0 < x := by linarith
  refine ⟨sub_nonneg.mpr hu, ?_⟩
  calc
    _ ≤ Real.log x - Real.log (x-1) := sub_le_sub_left hl _
    _ = Real.log (x/(x-1)) := (Real.log_div hx₀.ne' hp.ne').symm
    _ ≤ x/(x-1) - 1 := Real.log_le_sub_one_of_pos (div_pos hx₀ hp)
    _ = _ := by field_simp [hp.ne'] <;> ring

end
end RealGammaSample
```

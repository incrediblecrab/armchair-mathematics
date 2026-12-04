```lean
namespace LittlewoodRectangle

open Complex Set Filter Metric
open scoped Topology ComplexConjugate

noncomputable section

private theorem analytic_reflection {F : ℂ → ℂ} {z : ℂ}
    (h : AnalyticAt ℂ F (conj z)) :
    AnalyticAt ℂ (fun w : ℂ => conj (F (conj w))) z := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  have he := (Complex.continuous_conj.tendsto z).eventually
    (Complex.analyticAt_iff_eventually_differentiableAt.mp h)
  filter_upwards [he] with w hw
  change DifferentiableAt ℂ F (conj w) at hw
  change DifferentiableAt ℂ (conj ∘ F ∘ conj) w
  have hd : DifferentiableAt ℂ (conj ∘ F ∘ conj) (conj (conj w)) := hw.conj_conj
  rwa [show conj (conj w) = w by simp] at hd

private theorem real_part_root_budget {F : ℂ → ℂ} {M : ℝ}
    (hF : AnalyticOnNhd ℂ F (closedBall 0 (7/4)))
    (h₀ : F 0 = 1) (hM : ∀ z ∈ sphere (0 : ℂ) (7/4), ‖F z‖ ≤ M)
    (S : Finset ℂ)
    (hS : ∀ z ∈ S, z ∈ closedBall (0 : ℂ) (3/2) ∧ conj z = z ∧ (F z).re = 0) :
    (S.card : ℝ) * Real.log (7/6) ≤ Real.log (16 * (|M| + 4)) := by
  let G := fun z : ℂ => F z + conj (F (conj z))
  have hd (z : ℂ) : dist (conj z) 0 = dist z 0 := by simp
  have hG₀ : G 0 = 2 := by simp [G, h₀] <;> ring
  apply EtaCrossings.disk_crossing_bound (f := G) (c := 0) M ?_ ?_ ?_ S ?_
  · intro z hz
    have hz' : conj z ∈ closedBall (0 : ℂ) (7/4) :=
      mem_closedBall.mpr ((hd z).trans_le (mem_closedBall.mp hz))
    exact (hF z hz).add (analytic_reflection (hF _ hz'))
  · rw [hG₀]
    norm_num
  · intro z hz
    have hz' : conj z ∈ sphere (0 : ℂ) (7/4) :=
      mem_sphere.mpr ((hd z).trans (mem_sphere.mp hz))
    calc
      ‖G z‖ ≤ ‖F z‖ + ‖conj (F (conj z))‖ := norm_add_le _ _
      _ ≤ M + M := add_le_add (hM z hz) (by simpa using hM _ hz')
      _ ≤ _ := by linarith [le_abs_self M, abs_nonneg M]
  · intro z hz
    obtain ⟨hb, hr, he⟩ := hS z hz
    refine ⟨hb, ?_⟩
    apply Complex.ext <;> simp [G, hr, he, Complex.add_re, Complex.add_im]

/-- On a translated and rescaled horizontal edge, normalize the holomorphic
function by its value at the right endpoint. A polynomial upper bound on its
outer-circle norm then costs only logarithmically in the phase, uniformly
along the edge. -/
theorem horizontal_phase_bound {F : ℂ → ℂ} {a M : ℝ}
    (ha : -(3/2 : ℝ) ≤ a)
    (hF : AnalyticOnNhd ℂ F (closedBall 0 (7/4)))
    (h₀ : F 0 = 1) (hM : ∀ z ∈ sphere (0 : ℂ) (7/4), ‖F z‖ ≤ M)
    (θ : ℝ → ℝ) (hθ : ContinuousOn θ (Icc a 0)) (hθ₀ : θ 0 = 0)
    (hphase : ∀ x ∈ Icc a 0, (F (x : ℂ)).re = ‖F (x : ℂ)‖ * Real.cos (θ x)) :
    ∀ u ∈ Icc a 0, |θ u| < Real.pi * (1 + Real.log (16 * (|M| + 4)) / Real.log (7/6)) := by
  classical
  intro u hu
  let ψ := fun x => |θ x|
  let q := |θ u| / Real.pi
  let n := ⌊q⌋₊
  have hq : 0 ≤ q := div_nonneg (abs_nonneg _) Real.pi_pos.le
  have hn : (n : ℝ) ≤ q := Nat.floor_le hq
  have hlt : q < (n : ℝ) + 1 := Nat.lt_floor_add_one q
  have hsub : Icc u (0 : ℝ) ⊆ Icc a 0 := fun _ hx => ⟨hu.1.trans hx.1, hx.2⟩
  have hcont : ContinuousOn ψ (Icc u 0) := (hθ.mono hsub).abs
  have hit (i : Fin n) :
      ∃ x ∈ Icc a 0, ψ x = (i.val : ℝ) * Real.pi + Real.pi/2 := by
    have hi : (i.val : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast (show i.val + 1 ≤ n from i.isLt)
    have hlast : (n : ℝ) * Real.pi ≤ |θ u| := (le_div_iff₀ Real.pi_pos).mp hn
    have hm : (i.val : ℝ) * Real.pi + Real.pi/2 ∈ Icc (ψ 0) (ψ u) := by
      constructor
      · simp only [ψ, hθ₀, abs_zero]
        positivity
      · change _ ≤ |θ u|
        linarith only [mul_le_mul_of_nonneg_right hi Real.pi_pos.le, hlast, Real.pi_pos]
    obtain ⟨x, hx, he⟩ := intermediate_value_Icc' hu.2 hcont hm
    exact ⟨x, hsub hx, he⟩
  choose x hx he using hit
  let w (i : Fin n) : ℂ := (x i : ℂ)
  have hw : Function.Injective w := by
    intro i j hij
    have hij' : x i = x j := by simpa [w] using congrArg Complex.re hij
    have hd := (he i).symm.trans ((congrArg ψ hij').trans (he j))
    have hv : (i.val : ℝ) = (j.val : ℝ) :=
      mul_right_cancel₀ Real.pi_pos.ne' (add_right_cancel hd)
    apply Fin.ext
    exact_mod_cast hv
  let S := Finset.univ.image w
  have hcard : S.card = n := by
    change (Finset.univ.image w).card = n
    rw [Finset.card_image_of_injective _ hw, Finset.card_univ, Fintype.card_fin]
  have hS (z : ℂ) (hz : z ∈ S) :
      z ∈ closedBall (0 : ℂ) (3/2) ∧ conj z = z ∧ (F z).re = 0 := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    have hy := hx i
    have hnorm : |x i| ≤ (3/2 : ℝ) := abs_le.mpr ⟨ha.trans hy.1, by linarith [hy.2]⟩
    refine ⟨mem_closedBall.mpr ?_, ?_, ?_⟩
    · simpa [w, Real.norm_eq_abs] using hnorm
    · simp [w]
    · change (F (x i : ℂ)).re = 0
      have hc : Real.cos (ψ (x i)) = 0 := by
        rw [he i, Real.cos_add]
        simp
      have hc' : Real.cos (θ (x i)) = 0 := by
        rcases le_or_gt 0 (θ (x i)) with hp | hn'
        · simpa [ψ, abs_of_nonneg hp] using hc
        · simpa [ψ, abs_of_neg hn'] using hc
      rw [hphase _ hy, hc', mul_zero]
  have hbudget := real_part_root_budget hF h₀ hM S hS
  rw [hcard] at hbudget
  have hlog : 0 < Real.log (7/6) := Real.log_pos (by norm_num)
  have hb := (le_div_iff₀ hlog).mpr hbudget
  calc
    |θ u| < ((n : ℝ) + 1) * Real.pi := (div_lt_iff₀ Real.pi_pos).mp hlt
    _ ≤ (Real.log (16 * (|M| + 4)) / Real.log (7/6) + 1) * Real.pi :=
      mul_le_mul_of_nonneg_right (add_le_add_right hb 1) Real.pi_pos.le
    _ = _ := by ring

end

end LittlewoodRectangle
```

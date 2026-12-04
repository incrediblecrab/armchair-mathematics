```lean
open Set

/-- On a meridian of the Gaussian swirl `U(y) = A exp(-|y|²) (-y₂,y₁,0)`,
the centripetal acceleration is `(-A² x exp(-2(x²+z²)), 0)`. This four-point
identity tests its cancellation by an arbitrary pressure. At least one of the
four pressure defects has magnitude at least `A² (1-exp(-2))² / 16`.
Unlike a tangential test, it needs no dilation rate or amplitude derivative:
for pure swirl about a fixed axis those terms have no meridional component. -/
theorem gaussian_swirl_meridional_pressure_certificate
    (A : ℝ) (p : ℝ → ℝ → ℝ)
    (hx : ∀ x z, DifferentiableAt ℝ (fun s => p s z) x)
    (hz : ∀ x z, DifferentiableAt ℝ (p x) z) :
    let H := fun x z : ℝ =>
      deriv (fun s => p s z) x - A ^ 2 * x * Real.exp (-2 * (x ^ 2 + z ^ 2))
    let V := fun x z : ℝ => deriv (p x) z
    ∃ x₀ ∈ Ioo (0 : ℝ) 1, ∃ x₁ ∈ Ioo (0 : ℝ) 1,
      ∃ z₀ ∈ Ioo (0 : ℝ) 1, ∃ z₁ ∈ Ioo (0 : ℝ) 1,
        H x₁ 1 - H x₀ 0 + (V 0 z₀ - V 1 z₁) =
          A ^ 2 / 4 * (1 - Real.exp (-2)) ^ 2 := by
  let W (x z : ℝ) := Real.exp (-2 * (x ^ 2 + z ^ 2))
  let G (x z : ℝ) := p x z + A ^ 2 / 4 * W x z
  let H (x z : ℝ) := deriv (fun s => p s z) x - A ^ 2 * x * W x z
  have hG (x z : ℝ) : HasDerivAt (fun s => G s z) (H x z) x := by
    have hu : HasDerivAt (fun s : ℝ => -2 * (s ^ 2 + z ^ 2)) (-4 * x) x := by
      convert ((((hasDerivAt_id x).pow 2).add
        (hasDerivAt_const x (z ^ 2))).const_mul (-2)) using 1 <;>
        first | rfl | (norm_num <;> ring)
    have hw : HasDerivAt (fun s => W s z) (W x z * (-4 * x)) x := by
      convert (Real.hasDerivAt_exp _).comp x hu using 1 <;>
        first | rfl | (simp [W, Function.comp_def, smul_eq_mul] <;> ring)
    convert (hx x z).hasDerivAt.add (hw.const_mul (A ^ 2 / 4)) using 1 <;>
      first | rfl | (simp only [H, G, smul_eq_mul] <;> ring)
  have edge {g d : ℝ → ℝ} (hg : ∀ s, HasDerivAt g (d s) s) :
      ∃ s ∈ Ioo (0 : ℝ) 1, d s = g 1 - g 0 := by
    let L : ℝ → ℝ := fun s => g s - (g 1 - g 0) * s
    have hL (s : ℝ) : HasDerivAt L (d s - (g 1 - g 0)) s := by
      simpa only [L, id_eq, mul_one] using
        (hg s).sub ((hasDerivAt_id s).const_mul (g 1 - g 0))
    have hc : ContinuousOn L (Icc (0 : ℝ) 1) :=
      fun s _ => (hL s).continuousAt.continuousWithinAt
    have he : L 0 = L 1 := by dsimp only [L]; ring
    obtain ⟨s, hs, h⟩ : ∃ s ∈ Ioo (0 : ℝ) 1, deriv L s = 0 :=
      exists_deriv_eq_zero (by norm_num) hc he
    exact ⟨s, hs, sub_eq_zero.mp ((hL s).deriv.symm.trans h)⟩
  obtain ⟨x₀, hx₀, e₀⟩ := edge (g := fun s => G s 0) (d := fun s => H s 0)
    (fun s => hG s 0)
  obtain ⟨x₁, hx₁, e₁⟩ := edge (g := fun s => G s 1) (d := fun s => H s 1)
    (fun s => hG s 1)
  obtain ⟨z₀, hz₀, v₀⟩ := edge (g := p 0) (d := deriv (p 0))
    (fun s => (hz 0 s).hasDerivAt)
  obtain ⟨z₁, hz₁, v₁⟩ := edge (g := p 1) (d := deriv (p 1))
    (fun s => (hz 1 s).hasDerivAt)
  have w₀₀ : W 0 0 = 1 := by norm_num [W]
  have w₀₁ : W 0 1 = Real.exp (-2) := by norm_num [W]
  have w₁₀ : W 1 0 = Real.exp (-2) := by norm_num [W]
  have w₁₁ : W 1 1 = Real.exp (-2) ^ 2 := by
    change Real.exp ((-2 : ℝ) * (1 ^ 2 + 1 ^ 2)) = _
    rw [show (-2 : ℝ) * (1 ^ 2 + 1 ^ 2) = -2 + -2 by norm_num,
      Real.exp_add, pow_two]
  refine ⟨x₀, hx₀, x₁, hx₁, z₀, hz₀, z₁, hz₁, ?_⟩
  change H x₁ 1 - H x₀ 0 + (deriv (p 0) z₀ - deriv (p 1) z₁) = _
  rw [e₁, e₀, v₀, v₁]
  simp only [G, w₀₀, w₀₁, w₁₀, w₁₁]
  ring
```

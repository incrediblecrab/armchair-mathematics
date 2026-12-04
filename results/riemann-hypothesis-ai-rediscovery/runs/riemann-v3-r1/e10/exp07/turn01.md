```lean
open scoped ComplexConjugate

noncomputable def localContourKernel (a b z : ℂ) : ℂ :=
  1 / ((a - z) * (conj b - 1 + z))

theorem localContourKernel_shift (a b z : ℂ) (T : ℝ) :
    localContourKernel (a + (T : ℂ) * Complex.I) (b + (T : ℂ) * Complex.I)
      (z + (T : ℂ) * Complex.I) = localContourKernel a b z := by
  have h : conj (b + (T : ℂ) * Complex.I) - 1 + (z + (T : ℂ) * Complex.I) =
      conj b - 1 + z := by
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  unfold localContourKernel
  rw [h, show a + (T : ℂ) * Complex.I - (z + (T : ℂ) * Complex.I) = a - z by ring]

noncomputable def localContourPair (ρ τ a b : ℂ) : ℂ :=
  localContourKernel a b ρ + localContourKernel a b τ

noncomputable def localContourDet2 (M : ℂ → ℂ → ℂ) (a b : ℂ) : ℂ :=
  M a a * M b b - M a b * M b a

noncomputable def localContourQuad2 (M : ℂ → ℂ → ℂ) (a b u v : ℂ) : ℂ :=
  conj u * (M a a * u + M a b * v) + conj v * (M b a * u + M b b * v)

set_option maxHeartbeats 2000000 in
theorem localContour_toy_certificate (T : ℝ) :
    let shift := fun z : ℂ => z + (T : ℂ) * Complex.I
    let M := localContourPair (shift (3 / 4)) (shift (1 / 4))
    let a := shift 2
    let b := shift (2 + Complex.I)
    localContourDet2 M a b = -(16384 / 3264625 : ℂ) ∧
      localContourQuad2 M a b 3 (-3 + 2 * Complex.I) = -(6528 / 93275 : ℂ) := by
  dsimp only
  simp only [localContourDet2, localContourQuad2, localContourPair, localContourKernel_shift]
  constructor <;> apply Complex.ext <;>
    norm_num [localContourKernel, Complex.div_re, Complex.div_im, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
```

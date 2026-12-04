```lean
theorem fourier_no_flat_four :
    ¬ ∃ U : Matrix (Fin 4) (Fin 4) ℂ,
      (∀ i j, Complex.normSq (U i j) = 1 / 4) ∧
      (∀ i i' j j', i ≠ i' → j ≠ j' →
        Complex.normSq (U i j * U i' j' - U i j' * U i' j) = 1 / 6) := by
  rintro ⟨U, hu, hm⟩
  let r (j : Fin 4) : ℂ :=
    ⟨(U 0 j).re * (U 1 j).re + (U 0 j).im * (U 1 j).im,
     (U 0 j).re * (U 1 j).im - (U 0 j).im * (U 1 j).re⟩
  let d (j k : Fin 4) : ℝ := (r j).re * (r k).re + (r j).im * (r k).im
  have pair (j k : Fin 4) :
      2 * d j k = Complex.normSq (U 0 j) * Complex.normSq (U 1 k) +
        Complex.normSq (U 0 k) * Complex.normSq (U 1 j) -
        Complex.normSq (U 0 j * U 1 k - U 0 k * U 1 j) := by
    simp only [d, r, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im]
    ring
  have diag (j : Fin 4) : d j j = 1 / 16 := by
    have h := pair j j
    simp [hu] at h
    linarith
  have off (j k : Fin 4) (hjk : j ≠ k) : d j k = -(1 / 48) := by
    have h := pair j k
    rw [hm 0 1 j k (by decide) hjk] at h
    simp only [hu] at h
    linarith
  have gram : d 0 0 * d 1 1 * d 2 2 + 2 * d 0 1 * d 0 2 * d 1 2 -
      d 0 0 * d 1 2 ^ 2 - d 1 1 * d 0 2 ^ 2 - d 2 2 * d 0 1 ^ 2 = 0 := by
    dsimp only [d]
    ring
  simp only [diag, off 0 1 (by decide), off 0 2 (by decide),
    off 1 2 (by decide)] at gram
  norm_num at gram
```

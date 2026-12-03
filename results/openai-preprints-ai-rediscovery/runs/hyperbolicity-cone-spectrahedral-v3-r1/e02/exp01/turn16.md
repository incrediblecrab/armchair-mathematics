```lean
def splitStable {ι : Type} (p : MvPolynomial ι ℝ) : Prop :=
  ∀ v : ι → ℂ, (∀ j, 0 < (v j).im) → MvPolynomial.eval₂Hom Complex.ofRealHom v p ≠ 0

noncomputable def splitRescale {ι : Type} (a : ι → ℝ) :
    MvPolynomial ι ℝ →+* MvPolynomial ι ℝ :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun j => MvPolynomial.C (a j) * MvPolynomial.X j)

theorem splitRescale_eval {ι : Type} (a : ι → ℝ) (p : MvPolynomial ι ℝ) (v : ι → ℂ) :
    MvPolynomial.eval₂Hom Complex.ofRealHom v (splitRescale a p) =
      MvPolynomial.eval₂Hom Complex.ofRealHom (fun j => (a j : ℂ) * v j) p := by
  induction p using MvPolynomial.induction_on
  · simp [splitRescale]
  · rename_i p q hp hq
    simp only [map_add, hp, hq]
  · rename_i p j hp
    have hX : MvPolynomial.eval₂Hom Complex.ofRealHom v (splitRescale a (MvPolynomial.X j)) =
        MvPolynomial.eval₂Hom Complex.ofRealHom (fun k => (a k : ℂ) * v k) (MvPolynomial.X j) := by
      simp [splitRescale]
    simp only [map_mul, hp, hX]

theorem splitRescale_stable {ι : Type} (a : ι → ℝ) (ha : ∀ i, 0 < a i)
    {p : MvPolynomial ι ℝ} (hs : splitStable p) : splitStable (splitRescale a p) := by
  intro v hv
  rw [splitRescale_eval]
  apply hs
  intro i
  simpa [Complex.mul_im] using mul_pos (ha i) (hv i)

theorem splitRescale_homogeneous {ι : Type} (a : ι → ℝ) {p : MvPolynomial ι ℝ}
    {D : ℕ} (hh : p.IsHomogeneous D) : (splitRescale a p).IsHomogeneous D := by
  have hc (r : ℝ) : (MvPolynomial.C r : MvPolynomial ι ℝ).IsHomogeneous 0 := by
    apply MvPolynomial.isHomogeneous_C
  simpa only [one_mul] using
    (hh.eval₂_smul (S := ℝ) (RingHom.id ℝ) 1 (fun _ => 1)) <;> skip
```


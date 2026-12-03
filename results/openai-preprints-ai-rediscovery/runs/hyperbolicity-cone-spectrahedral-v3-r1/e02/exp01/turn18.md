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
  have hx (j : ι) :
      (MvPolynomial.C (a j) * MvPolynomial.X j : MvPolynomial ι ℝ).IsHomogeneous 1 := by
    simpa using (hc (a j)).mul (MvPolynomial.isHomogeneous_X ℝ j)
  change (MvPolynomial.eval₂ MvPolynomial.C
    (fun j => MvPolynomial.C (a j) * MvPolynomial.X j) p).IsHomogeneous D
  simpa only [one_mul] using
    hh.eval₂ MvPolynomial.C (fun j => MvPolynomial.C (a j) * MvPolynomial.X j) hc hx

theorem splitRescale_line {ι : Type} (a : ι → ℝ) (p : MvPolynomial ι ℝ) (u x : ι → ℝ) :
    linePolynomial (splitRescale a p) u x =
      linePolynomial p (fun i => a i * u i) (fun i => a i * x i) := by
  induction p using MvPolynomial.induction_on
  · simp [splitRescale, linePolynomial]
  · rename_i p q hp hq
    simpa only [linePolynomial, map_add, MvPolynomial.eval₂_add] using congrArg₂ (· + ·) hp hq
  · rename_i p j hp
    have hx : linePolynomial (splitRescale a (MvPolynomial.X j)) u x =
        linePolynomial (MvPolynomial.X j) (fun i => a i * u i) (fun i => a i * x i) := by
      simp [splitRescale, linePolynomial] <;> ring
    simpa only [linePolynomial, map_mul, MvPolynomial.eval₂_mul] using congrArg₂ (· * ·) hp hx

theorem splitRescale_pullback {ι : Type} [Fintype ι] (p : MvPolynomial ι ℝ) (e : ι → ℝ)
    (he : ∀ i, e i ≠ 0) (h : IsSpectrahedral (hyperbolicityCone (splitRescale e p) 1)) :
    IsSpectrahedral (hyperbolicityCone p e) := by
  classical
  obtain ⟨N, hN, B, hB, hK⟩ := h
  refine ⟨N, hN, fun i => (e i)⁻¹ • B i, ?_, ?_⟩
  · intro i
    change ((e i)⁻¹ • B i).transpose = (e i)⁻¹ • B i
    apply Matrix.ext
    intro j k
    exact congrArg (fun r : ℝ => (e i)⁻¹ • r) (congrFun (congrFun (hB i) j) k)
  apply Set.ext
  intro x
  let y := fun i => x i * (e i)⁻¹
  have hy : (fun i => e i * y i) = x := by
    funext i
    dsimp [y]
    rw [mul_left_comm, mul_inv_cancel₀ (he i), mul_one]
  have hl : linePolynomial (splitRescale e p) 1 y = linePolynomial p e x := by
    rw [splitRescale_line, hy]
    simp
  calc
    x ∈ hyperbolicityCone p e ↔ y ∈ hyperbolicityCone (splitRescale e p) 1 := by
      simp only [hyperbolicityCone, Set.mem_ofPred_eq, hl]
    _ ↔ (∑ i, y i • B i).PosSemidef := by rw [hK]; rfl
    _ ↔ _ := by simp only [Set.mem_ofPred_eq, smul_smul, y]

def splitPositiveP : Prop :=
  ∀ (ι : Type) [Fintype ι] (p : MvPolynomial ι ℝ) (D : ℕ) (e : ι → ℝ),
    splitStable p → p.IsHomogeneous D → (∀ i, 0 < e i) →
      IsSpectrahedral (hyperbolicityCone p e)

def splitMultiaffineOneP : Prop :=
  ∀ (J : Type) [Fintype J] (Q : MvPolynomial J ℝ) (D : ℕ),
    splitStable Q → Q.IsHomogeneous D → (∀ j, Q.degreeOf j ≤ 1) →
      IsSpectrahedral (hyperbolicityCone Q 1)

theorem splitPositiveP_iff_of_lift
    (liftPoly : ∀ {ι : Type} [Fintype ι] (p : MvPolynomial ι ℝ) (D : ℕ),
      splitStable p → p.IsHomogeneous D →
      ∃ (J : Type) (_ : Fintype J) (f : J → ι) (Q : MvPolynomial J ℝ),
        MvPolynomial.rename f Q = p ∧ splitStable Q ∧ Q.IsHomogeneous D ∧
        ∀ j, Q.degreeOf j ≤ 1) :
    splitPositiveP ↔ splitMultiaffineOneP := by
  constructor
  · intro H J _ Q D hS hH _
    exact H J Q D 1 hS hH (by simp)
  · intro H ι _ p D e hs hh he
    apply splitRescale_pullback p e (fun i => (he i).ne')
    obtain ⟨J, instJ, f, Q, hQ, hS, hH, hD⟩ :=
      liftPoly (splitRescale e p) D (splitRescale_stable e he hs) (splitRescale_homogeneous e hh)
    letI : Fintype J := instJ
    rw [← hQ]
    exact isSpectrahedral_rename f Q 1 (H J Q D hS hH hD)
```

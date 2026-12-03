```lean
open scoped BigOperators

noncomputable def hpEntry {ι J : Type} (L : (J → ℝ) →ₗ[ℝ] (ι → ℝ)) (i : ι) (j : J) : ℝ := by
  classical
  exact L (Pi.single j 1) i

theorem hpEntry_sum {ι J : Type} [Fintype J] (L : (J → ℝ) →ₗ[ℝ] (ι → ℝ))
    (y : J → ℝ) (i : ι) :
    ∑ j, hpEntry L i j * y j = L y i := by
  classical
  have hj (j : J) : Pi.single j (y j) = y j • Pi.single j (1 : ℝ) := by
    ext k
    by_cases h : k = j <;> simp [h]
  have hh := congrArg (fun w => L w i) (LinearMap.sum_single_apply (fun _ : J => ℝ) y)
  simpa [map_sum, Finset.sum_apply, hj, Pi.smul_apply, smul_eq_mul, hpEntry, mul_comm] using hh

noncomputable def hpRow {ι J : Type} [Fintype J] (L : (J → ℝ) →ₗ[ℝ] (ι → ℝ)) (i : ι) :
    MvPolynomial J ℝ :=
  ∑ j, MvPolynomial.C (hpEntry L i j) * MvPolynomial.X j

noncomputable def hpPull {ι J : Type} [Fintype J] (L : (J → ℝ) →ₗ[ℝ] (ι → ℝ))
    (p : MvPolynomial ι ℝ) : MvPolynomial J ℝ :=
  MvPolynomial.eval₂ MvPolynomial.C (hpRow L) p

theorem hpPull_eval {ι J S : Type} [Fintype J] [CommSemiring S] (f : ℝ →+* S)
    (z : J → S) (L : (J → ℝ) →ₗ[ℝ] (ι → ℝ)) (p : MvPolynomial ι ℝ) :
    MvPolynomial.eval₂ f z (hpPull L p) =
      MvPolynomial.eval₂ f (fun i => ∑ j, f (hpEntry L i j) * z j) p := by
  have hrow (i : ι) :
      MvPolynomial.eval₂ f z (hpRow L i) = ∑ j, f (hpEntry L i j) * z j := by
    change MvPolynomial.eval₂Hom f z (∑ j, _) = _
    simp
  induction p using MvPolynomial.induction_on with
  | C r => simp [hpPull]
  | add p q hp hq => simpa only [hpPull, MvPolynomial.eval₂_add] using congrArg₂ (· + ·) hp hq
  | mul_X p i hp =>
    simpa only [hpPull, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X] using
      congrArg₂ (· * ·) hp (hrow i)

theorem hpPull_homogeneous {ι J : Type} [Fintype J] (L : (J → ℝ) →ₗ[ℝ] (ι → ℝ))
    {p : MvPolynomial ι ℝ} {d : ℕ} (h : p.IsHomogeneous d) :
    (hpPull L p).IsHomogeneous d := by
  have hr (i : ι) : (hpRow L i).IsHomogeneous 1 := by
    apply MvPolynomial.IsHomogeneous.sum
    intro j _
    exact (MvPolynomial.isHomogeneous_C J _).mul (MvPolynomial.isHomogeneous_X ℝ j)
  simpa only [hpPull, one_mul] using h.eval₂ MvPolynomial.C (hpRow L)
    (MvPolynomial.isHomogeneous_C J) hr

theorem hpPull_line {ι J : Type} [Fintype J] (L : (J → ℝ) →ₗ[ℝ] (ι → ℝ))
    (p : MvPolynomial ι ℝ) (e x : J → ℝ) :
    linePolynomial (hpPull L p) e x = linePolynomial p (L e) (L x) := by
  unfold linePolynomial
  rw [hpPull_eval]
  apply congrArg (fun y => MvPolynomial.eval₂ Polynomial.C y p)
  funext i
  simp only [mul_sub, ← mul_assoc, ← Polynomial.C_mul, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← map_sum, hpEntry_sum]

theorem hpPull_cone {ι J : Type} [Fintype J] (L : (J → ℝ) →ₗ[ℝ] (ι → ℝ))
    (p : MvPolynomial ι ℝ) (e : J → ℝ) :
    hyperbolicityCone (hpPull L p) e = L ⁻¹' hyperbolicityCone p (L e) := by
  ext x
  simp only [hyperbolicityCone, Set.mem_preimage, Set.mem_setOf_eq, hpPull_line]

def hpStable {ι : Type} (p : MvPolynomial ι ℝ) : Prop :=
  ∀ z : ι → ℂ, (∀ i, 0 < (z i).im) → MvPolynomial.eval₂ Complex.ofRealHom z p ≠ 0

theorem hpPull_stable_of_tube {ι J : Type} [Fintype ι] [Fintype J]
    (p : MvPolynomial ι ℝ) {d : ℕ} (hd : p.IsHomogeneous d) (e : ι → ℝ) (r : ℝ)
    (htube : ∀ f : ι → ℝ, ‖f - e‖ < r → ∀ x : ι → ℝ,
      MvPolynomial.eval₂ Complex.ofRealHom (fun i => (x i : ℂ) + Complex.I * (f i : ℂ)) p ≠ 0)
    (L : (J → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hL : ∀ y : J → ℝ, (∀ i, 0 < y i) → ∃ t : ℝ, 0 < t ∧ ‖t • L y - e‖ < r) :
    hpStable (hpPull L p) := by
  intro z hz hzero
  let y (j : J) := (z j).im
  let x (j : J) := (z j).re
  let w (i : ι) := ∑ j, (hpEntry L i j : ℂ) * z j
  have hw (i : ι) : (w i).re = L x i ∧ (w i).im = L y i := by
    simp [w, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
      ← hpEntry_sum L x i, ← hpEntry_sum L y i, x, y]
  obtain ⟨t, _, ht⟩ := hL y hz
  have h0 : MvPolynomial.eval₂ Complex.ofRealHom w p = 0 := by
    simpa only [hpPull_eval] using hzero
  have he := hd.eval₂_smul Complex.ofRealHom t w
  rw [h0, mul_zero] at he
  apply htube (t • L y) ht (t • L x)
  convert he using 2
  funext i
  apply Complex.ext <;> simp [Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im,
    (hw i).1, (hw i).2]

theorem hpSpectra_preimage {ι J : Type} [Fintype ι] [Fintype J]
    (L : (J → ℝ) →ₗ[ℝ] (ι → ℝ)) (K : Set (ι → ℝ))
    (hK : IsSpectrahedral K) : IsSpectrahedral (L ⁻¹' K) := by
  classical
  obtain ⟨N,hN,A,hA,hK⟩ := hK
  let B (j : J) := ∑ i, hpEntry L i j • A i
  refine ⟨N,hN,B,?_,?_⟩
  · intro j
    apply Matrix.ext
    intro a b
    change B j b a = B j a b
    simp only [B, Matrix.sum_apply, Matrix.smul_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [show A i b a = A i a b from congrFun (congrFun (hA i) a) b]
  · have hs (x : J → ℝ) : ∑ j, x j • B j = ∑ i, L x i • A i := by
      simp only [B, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      simp only [mul_comm (x _) (hpEntry _ _ _), ← Finset.sum_smul, hpEntry_sum]
    rw [hK]
    ext x
    change (∑ i, L x i • A i).PosSemidef ↔ (∑ j, x j • B j).PosSemidef
    rw [hs]

theorem hpSpectra_of_equiv_pull {ι : Type} [Fintype ι]
    (L : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (p : MvPolynomial ι ℝ) (e : ι → ℝ)
    (he : L 1 = e) (h : IsSpectrahedral (hyperbolicityCone (hpPull L.toLinearMap p) 1)) :
    IsSpectrahedral (hyperbolicityCone p e) := by
  have hh := hpSpectra_preimage L.symm.toLinearMap _ h
  rw [hpPull_cone] at hh
  simpa [he, Set.preimage_preimage, Function.comp_def] using hh
```

```lean
open scoped BigOperators

def hpStable {ι : Type} (p : MvPolynomial ι ℝ) : Prop :=
  ∀ z : ι → ℂ, (∀ i, 0 < (z i).im) → MvPolynomial.eval₂ Complex.ofRealHom z p ≠ 0

def hpTube {ι : Type} (p : MvPolynomial ι ℝ) (e : ι → ℝ) : Prop :=
  ∀ x : ι → ℝ, MvPolynomial.eval₂ Complex.ofRealHom
    (fun i => (x i : ℂ) + Complex.I * (e i : ℂ)) p ≠ 0

theorem hp_line_eval {ι : Type} (p : MvPolynomial ι ℝ) (e x : ι → ℝ) (z : ℂ) :
    Polynomial.aeval z (linePolynomial p e x) =
      MvPolynomial.eval₂ Complex.ofRealHom (fun i => (e i : ℂ) * z - (x i : ℂ)) p := by
  classical
  unfold linePolynomial
  rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq]
  simp

theorem hp_eval_real {ι : Type} (p : MvPolynomial ι ℝ) (a : ι → ℝ) :
    MvPolynomial.eval₂ Complex.ofRealHom (fun i => (a i : ℂ)) p =
      (MvPolynomial.eval a p : ℂ) := by
  classical
  change _ = Complex.ofRealHom (MvPolynomial.eval₂ (RingHom.id _) a p)
  rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq]
  simp

theorem hp_eval_complex_smul {ι : Type} {p : MvPolynomial ι ℝ} {d : ℕ}
    (hd : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval₂ Complex.ofRealHom (c • z) p =
      c ^ d * MvPolynomial.eval₂ Complex.ofRealHom z p := by
  classical
  rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hpow (s : Finset ι) : (∏ i ∈ s, c ^ m i) = c ^ (∑ i ∈ s, m i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => simp [hi, ih, pow_add]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, hpow,
    ← hd.degree_eq_sum_deg_support hm]
  ring

theorem hp_hyperbolic_iff_tube {ι : Type} {p : MvPolynomial ι ℝ} {d : ℕ}
    (hd : p.IsHomogeneous d) (e : ι → ℝ) : IsHyperbolic p e ↔ hpTube p e := by
  constructor
  · intro hh x hz
    have hroot : Polynomial.aeval Complex.I (linePolynomial p e (fun i => -x i)) = 0 := by
      simpa [hp_line_eval, mul_comm, add_comm] using hz
    have hi := hh.2.2 _ _ hroot
    norm_num at hi
  · intro ht
    refine ⟨⟨d, hd⟩, ?_, ?_⟩
    · intro he
      have hh := hp_eval_complex_smul hd Complex.I (fun i => (e i : ℂ))
      rw [hp_eval_real, he, Complex.ofReal_zero, mul_zero] at hh
      have hw : Complex.I • (fun i => (e i : ℂ)) =
          (fun i => ((0 : ι → ℝ) i : ℂ) + Complex.I * (e i : ℂ)) := by
        funext i
        simp [Pi.smul_apply, smul_eq_mul]
      rw [hw] at hh
      exact ht 0 hh
    · intro x z hroot
      by_contra hn
      let v (i : ι) := (e i : ℂ) * z - (x i : ℂ)
      have hv : MvPolynomial.eval₂ Complex.ofRealHom v p = 0 :=
        (hp_line_eval p e x z).symm.trans hroot
      have h := hd.eval₂_smul Complex.ofRealHom z.im⁻¹ v
      rw [hv, mul_zero] at h
      apply ht (fun i => z.im⁻¹ * (e i * z.re - x i))
      convert h using 2
      funext i
      apply Complex.ext <;>
        simp [Pi.smul_apply, smul_eq_mul, v, Complex.mul_re, Complex.mul_im] <;>
        field_simp [hn] <;> ring

theorem hpStable_hyperbolic {ι : Type} {p : MvPolynomial ι ℝ} {d : ℕ}
    (hd : p.IsHomogeneous d) (h : hpStable p) (e : ι → ℝ) (he : ∀ i, 0 < e i) :
    IsHyperbolic p e := by
  apply (hp_hyperbolic_iff_tube hd e).mpr
  intro x
  apply h
  intro i
  simpa [Complex.mul_im] using he i

theorem hpSpectra_zero_direction {ι : Type} [Fintype ι] (p : MvPolynomial ι ℝ)
    (hh : IsHyperbolic p 0) : IsSpectrahedral (hyperbolicityCone p 0) := by
  classical
  refine ⟨1, by decide, fun _ => 0, fun _ => rfl, ?_⟩
  ext x
  constructor
  · intro _
    change (∑ i, x i • (0 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef
    simp [Matrix.PosSemidef.zero]
  · intro _ z hz
    have hI : Polynomial.aeval Complex.I (linePolynomial p 0 x) = 0 := by
      simpa [hp_line_eval] using hz
    have h := hh.2.2 x Complex.I hI
    norm_num at h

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
  simp only [hyperbolicityCone, Set.mem_preimage, Set.mem_ofPred_eq, hpPull_line]

theorem hpPull_stable_of_tube {ι J : Type} [Fintype ι] [Fintype J]
    (p : MvPolynomial ι ℝ) {d : ℕ} (hd : p.IsHomogeneous d) (e : ι → ℝ) (r : ℝ)
    (htube : ∀ f : ι → ℝ, ‖f - e‖ < r → hpTube p f)
    (L : (J → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hL : ∀ y : J → ℝ, (∀ i, 0 < y i) → ∃ t : ℝ, 0 < t ∧ ‖t • L y - e‖ < r) :
    hpStable (hpPull L p) := by
  intro z hz hzero
  let y (j : J) := (z j).im
  let x (j : J) := (z j).re
  let w (i : ι) := ∑ j, Complex.ofRealHom (hpEntry L i j) * z j
  have hw (i : ι) : (w i).re = L x i ∧ (w i).im = L y i := by
    simp [w, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
      ← hpEntry_sum L x i, ← hpEntry_sum L y i, x, y]
  obtain ⟨t, _, ht⟩ := hL y hz
  have h0 : MvPolynomial.eval₂ Complex.ofRealHom w p = 0 := by
    simpa only [hpPull_eval, w] using hzero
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

def hpStableP : Prop :=
  ∀ (ι : Type) [Fintype ι] (p : MvPolynomial ι ℝ) (d : ℕ),
    p.IsHomogeneous d → hpStable p → IsSpectrahedral (hyperbolicityCone p 1)

def hpStableMultiP : Prop :=
  ∀ (ι : Type) [Fintype ι] (p : MvPolynomial ι ℝ) (d : ℕ),
    p.IsHomogeneous d → hpStable p → (∀ i, p.degreeOf i ≤ 1) →
      IsSpectrahedral (hyperbolicityCone p 1)

theorem hp_P_iff_stable_from_geometry
    (tube : ∀ {ι : Type} [Fintype ι] (p : MvPolynomial ι ℝ) (e : ι → ℝ),
      IsHyperbolic p e → ∃ r : ℝ, 0 < r ∧ ∀ f : ι → ℝ, ‖f - e‖ < r → hpTube p f)
    (basis : ∀ {ι : Type} [Fintype ι] (e : ι → ℝ), e ≠ 0 → ∀ r : ℝ, 0 < r →
      ∃ L : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ), L 1 = e ∧
        ∀ y : ι → ℝ, (∀ i, 0 < y i) → ∃ t : ℝ, 0 < t ∧ ‖t • L y - e‖ < r) :
    P ↔ hpStableP := by
  constructor
  · intro h ι _ p d hd hs
    exact h ι p 1 (hpStable_hyperbolic hd hs 1 (fun _ => zero_lt_one))
  · intro h ι _ p e hh
    by_cases he : e = 0
    · subst e
      exact hpSpectra_zero_direction p hh
    obtain ⟨d, hd⟩ := hh.1
    obtain ⟨r, hr, ht⟩ := tube p e hh
    obtain ⟨L, h1, hL⟩ := basis e he r hr
    apply hpSpectra_of_equiv_pull L p e h1
    exact h ι _ d (hpPull_homogeneous L.toLinearMap hd)
      (hpPull_stable_of_tube p hd e r ht L.toLinearMap hL)

theorem hpStableP_iff_multi_of_lift
    (lift : ∀ (ι : Type) [Fintype ι] (p : MvPolynomial ι ℝ) (d : ℕ),
      p.IsHomogeneous d → hpStable p →
        ∃ (J : Type) (_ : Fintype J) (f : J → ι) (Q : MvPolynomial J ℝ),
          Q.IsHomogeneous d ∧ hpStable Q ∧ (∀ j, Q.degreeOf j ≤ 1) ∧
            MvPolynomial.rename f Q = p) :
    hpStableP ↔ hpStableMultiP := by
  constructor
  · intro h ι _ p d hd hs _
    exact h ι p d hd hs
  · intro h ι _ p d hd hs
    obtain ⟨J, hJ, f, Q, hD, hS, hM, hQ⟩ := lift ι p d hd hs
    letI : Fintype J := hJ
    rw [← hQ]
    apply isSpectrahedral_rename
    exact h J Q d hD hS hM
```

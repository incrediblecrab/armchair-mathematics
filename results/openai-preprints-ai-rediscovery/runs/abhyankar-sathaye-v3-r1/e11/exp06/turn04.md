```lean
open MvPolynomial

private abbrev FaceR := MvPolynomial (Fin 3) ℂ
private abbrev FaceA := MvPolynomial (Fin 2) ℂ

noncomputable def faceJac (F u v : FaceR) : FaceR :=
  Problem.repairJac (pderiv 0) (pderiv 1) (pderiv 2) F u v

theorem face_section_jacobian (F : FaceR) (ρ : FaceR →ₐ[ℂ] FaceA)
    (b : FaceA →ₐ[ℂ] FaceR) (hs : ∀ s, ρ (b s) = s)
    (hker : RingHom.ker ρ = Ideal.span {F}) :
    ∃ c : ℂ, c ≠ 0 ∧ ρ (faceJac F (b (X 0)) (b (X 1))) = C c := by
  classical
  let h (i : Fin 3) := ρ (X i)
  have hF : ρ F = 0 := by
    change F ∈ RingHom.ker ρ
    rw [hker]
    exact Ideal.subset_span (Set.mem_singleton F)
  have lift (i : Fin 3) : F ∣ X i - b (h i) := by
    apply Ideal.mem_span_singleton.mp
    rw [← hker]
    change ρ (X i - b (h i)) = 0
    rw [map_sub, hs, sub_self]
  choose k hk using lift
  have coeff_id (i j : Fin 3) :
      ρ (pderiv j (X i)) =
        pderiv 0 (h i) * ρ (pderiv j (b (X 0))) +
        pderiv 1 (h i) * ρ (pderiv j (b (X 1))) +
        ρ (k i) * ρ (pderiv j F) := by
    have e : X i = b (h i) + F * k i := by linear_combination hk i
    calc
      _ = ρ (pderiv j (b (h i) + F * k i)) :=
        congrArg (fun s : FaceR => ρ (pderiv j s)) e
      _ = _ := by
        rw [map_add (pderiv j), Problem.repair_plane_chain (pderiv j) b (h i),
          Derivation.leibniz]
        simp only [smul_eq_mul, map_add, map_mul, hs, hF, zero_mul, zero_add]
  let J : Matrix (Fin 3) (Fin 3) FaceR :=
    fun i j => pderiv j (![F, b (X 0), b (X 1)] i)
  let L : Matrix (Fin 3) (Fin 3) FaceA :=
    fun i => ![ρ (k i), pderiv 0 (h i), pderiv 1 (h i)]
  have hid : L * ρ.toRingHom.mapMatrix J = 1 := by
    apply Matrix.ext
    intro i j
    change (∑ t : Fin 3, L i t * ρ (J t j)) = (1 : Matrix (Fin 3) (Fin 3) FaceA) i j
    rw [Fin.sum_univ_three]
    calc
      _ = pderiv 0 (h i) * ρ (pderiv j (b (X 0))) +
          pderiv 1 (h i) * ρ (pderiv j (b (X 1))) +
          ρ (k i) * ρ (pderiv j F) := by
            change ρ (k i) * ρ (pderiv j F) +
              pderiv 0 (h i) * ρ (pderiv j (b (X 0))) +
              pderiv 1 (h i) * ρ (pderiv j (b (X 1))) = _
            ring
      _ = ρ (pderiv j (X i)) := (coeff_id i j).symm
      _ = (1 : Matrix (Fin 3) (Fin 3) FaceA) i j := by
        by_cases e : i = j
        · subst j
          simp [Matrix.one_apply, MvPolynomial.pderiv_X]
        · simp [Matrix.one_apply, MvPolynomial.pderiv_X, e, Ne.symm e]
  have hdet : J.det = faceJac F (b (X 0)) (b (X 1)) := by
    rw [Matrix.det_fin_three]
    dsimp [J, faceJac, Problem.repairJac]
    ring
  have he := congrArg Matrix.det hid
  rw [Matrix.det_mul, Matrix.det_one, ← RingHom.map_det, hdet] at he
  have hu : IsUnit (ρ (faceJac F (b (X 0)) (b (X 1)))) :=
    isUnit_of_mul_isUnit_right (he.symm ▸ isUnit_one)
  obtain ⟨hc, hd⟩ := isUnit_iff_totalDegree_of_isReduced.mp hu
  exact ⟨_, isUnit_iff_ne_zero.mp hc, totalDegree_eq_zero_iff_eq_C.mp hd⟩

theorem face_antiderivative {ι : Type*} (i : ι) (H : MvPolynomial ι ℂ) :
    ∃ U : MvPolynomial ι ℂ, pderiv i U = H := by
  classical
  have term (d : ι →₀ ℕ) (a : ℂ) :
      pderiv i (monomial (d + Finsupp.single i 1) (a / ((d i : ℂ) + 1))) =
        monomial d a := by
    ext v
    have hn : (d i : ℂ) + 1 ≠ 0 := by
      exact_mod_cast (show d i + 1 ≠ 0 by omega)
    rw [MvPolynomial.coeff_pderiv]
    by_cases e : d = v
    · subst v
      simp [MvPolynomial.coeff_monomial, hn]
    · simp [MvPolynomial.coeff_monomial, e]
  refine ⟨∑ d ∈ H.support, monomial (d + Finsupp.single i 1)
    (H.coeff d / ((d i : ℂ) + 1)), ?_⟩
  rw [map_sum]
  simpa only [term] using (show (∑ d ∈ H.support, monomial d (H.coeff d)) = H from H.as_sum.symm)

theorem face_quotient_jacobian_remainder (F H : FaceR)
    (hF : QuotientIsPolynomialRing 3 F) :
    ∃ U V W : FaceR, H = faceJac F U V + F * W := by
  classical
  obtain ⟨e⟩ := hF
  let I := Ideal.span {F}
  let ρ : FaceR →ₐ[ℂ] FaceA := e.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ I)
  have hker : RingHom.ker ρ = I := by
    ext1 t
    change e (Ideal.Quotient.mk I t) = 0 ↔ t ∈ I
    rw [← map_zero e, e.injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem]
  have hsur : Function.Surjective ρ :=
    e.surjective.comp (Ideal.Quotient.mkₐ_surjective ℂ I)
  choose g hg using fun i : Fin 2 => hsur (X i)
  let b : FaceA →ₐ[ℂ] FaceR := aeval g
  have hb : ρ.comp b = AlgHom.id ℂ FaceA := by
    apply MvPolynomial.algHom_ext
    intro i
    change ρ (b (X i)) = X i
    exact (congrArg ρ (show b (X i) = g i from aeval_X _ _)).trans (hg i)
  have hs (s : FaceA) : ρ (b s) = s := DFunLike.congr_fun hb s
  obtain ⟨c, hc, hJ⟩ := face_section_jacobian F ρ b hs hker
  obtain ⟨p, hp⟩ := face_antiderivative (0 : Fin 2) (ρ H * C c⁻¹)
  have hm : Problem.repairMinor p (X 1) = pderiv 0 p := by
    simp [Problem.repairMinor, MvPolynomial.pderiv_X]
  have he : ρ (faceJac F (b p) (b (X 1))) = ρ H := by
    unfold faceJac
    rw [Problem.repairJac_change (pderiv 0) (pderiv 1) (pderiv 2) F b p (X 1)]
    change ρ (b (Problem.repairMinor p (X 1)) * faceJac F (b (X 0)) (b (X 1))) = _
    rw [map_mul, hs, hJ, hm, hp, mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, mul_one]
  have hd : F ∣ H - faceJac F (b p) (b (X 1)) := by
    apply Ideal.mem_span_singleton.mp
    rw [← show RingHom.ker ρ = Ideal.span {F} from hker]
    change ρ (H - faceJac F (b p) (b (X 1))) = 0
    rw [map_sub, he, sub_self]
  obtain ⟨W, hW⟩ := hd
  exact ⟨b p, b (X 1), W, by linear_combination hW⟩

theorem face_quotient_simple_pole (F H : FaceR) (hF : QuotientIsPolynomialRing 3 F) :
    ∃ G : Fin 3 → FaceR, H * F =
      ∑ i, (F * pderiv i (G i) - G i * pderiv i F) := by
  obtain ⟨U, V, W, h⟩ := face_quotient_jacobian_remainder F H hF
  obtain ⟨B, hB⟩ := face_antiderivative (0 : Fin 3) W
  let t (j k : Fin 3) := U * (pderiv j V * pderiv k F - pderiv k V * pderiv j F)
  refine ⟨![t 1 2 + F * B, t 2 0, t 0 1], ?_⟩
  rw [Fin.sum_univ_three, h, ← hB]
  change (faceJac F U V + F * pderiv 0 B) * F =
    (F * pderiv 0 (t 1 2 + F * B) - (t 1 2 + F * B) * pderiv 0 F) +
    (F * pderiv 1 (t 2 0) - t 2 0 * pderiv 1 F) +
    (F * pderiv 2 (t 0 1) - t 0 1 * pderiv 2 F)
  simp only [faceJac, Problem.repairJac, t, map_add, map_sub, Derivation.leibniz,
    smul_eq_mul, MvPolynomial.pderiv_comm (1 : Fin 3) 0,
    MvPolynomial.pderiv_comm (2 : Fin 3) 0, MvPolynomial.pderiv_comm (2 : Fin 3) 1]
  ring
```

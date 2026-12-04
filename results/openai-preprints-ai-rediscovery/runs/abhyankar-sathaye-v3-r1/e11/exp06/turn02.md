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
        simp only [map_add, Problem.repair_plane_chain (pderiv j) b, Derivation.leibniz,
          smul_eq_mul, map_mul, hs, hF, zero_mul, zero_add]
  let J : Matrix (Fin 3) (Fin 3) FaceR :=
    fun i j => pderiv j (![F, b (X 0), b (X 1)] i)
  let L : Matrix (Fin 3) (Fin 3) FaceA :=
    fun i => ![ρ (k i), pderiv 0 (h i), pderiv 1 (h i)]
  have hid : L * ρ.toRingHom.mapMatrix J = 1 := by
    ext i j
    calc
      _ = pderiv 0 (h i) * ρ (pderiv j (b (X 0))) +
          pderiv 1 (h i) * ρ (pderiv j (b (X 1))) +
          ρ (k i) * ρ (pderiv j F) := by
            simp [Matrix.mul_apply, Fin.sum_univ_succ, L, J, RingHom.mapMatrix_apply] <;> ring
      _ = ρ (pderiv j (X i)) := (coeff_id i j).symm
      _ = _ := by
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
      simp [MvPolynomial.coeff_monomial, add_comm (Finsupp.single i 1) d, hn]
    · simp [MvPolynomial.coeff_monomial, add_comm (Finsupp.single i 1) v, e]
  refine ⟨∑ d ∈ H.support, monomial (d + Finsupp.single i 1)
    (H.coeff d / ((d i : ℂ) + 1)), ?_⟩
  rw [map_sum]
  simpa only [term] using (show (∑ d ∈ H.support, monomial d (H.coeff d)) = H from H.as_sum.symm)

#check MvPolynomial.pderiv_comm
#check MvPolynomial.coeff_pderiv
#check Matrix.det_fin_three
```

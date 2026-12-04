```lean
open MvPolynomial
open _root_.Problem.Problem
open scoped Polynomial

theorem hessian_row_root_form (a b β : ℂ[X])
    (hF : QuotientIsPolynomialRing 3
      (planeCoeffHom β + planeCoeffHom a * X 1 + planeCoeffHom b * X 2))
    (c : ℂ) (ha : a.eval c = 0) (hb : b.eval c = 0) :
    ∃ d : ℂ, d ≠ 0 ∧
      planeCoeffHom β + planeCoeffHom a * X 1 + planeCoeffHom b * X 2 - C (β.eval c) =
        (X 0 - C c) * C d := by
  let R := MvPolynomial (Fin 3) ℂ
  let x : R := X 0
  let y : R := X 1
  let z : R := X 2
  let F := planeCoeffHom β + planeCoeffHom a * y + planeCoeffHom b * z
  have hir : Irreducible (F - C (β.eval c)) :=
    allFibers_irreducible (n := 3) (by decide) hF _
  have cx : planeCoeffHom Polynomial.X = x := Polynomial.aeval_X _
  have cc (v : ℂ) : planeCoeffHom (Polynomial.C v) = C v :=
    (Polynomial.aeval x).commutes v
  have div (p : ℂ[X]) (hp : p.eval c = 0) : x - C c ∣ planeCoeffHom p := by
    have hd : Polynomial.X - Polynomial.C c ∣ p := Polynomial.dvd_iff_isRoot.mpr hp
    simpa only [map_sub, cx, cc] using map_dvd planeCoeffHom hd
  have hβ := div (β - Polynomial.C (β.eval c)) (by simp)
  rw [map_sub, cc] at hβ
  have hd : x - C c ∣ F - C (β.eval c) := by
    have e : F - C (β.eval c) =
        (planeCoeffHom β - C (β.eval c)) + planeCoeffHom a * y + planeCoeffHom b * z := by
      dsimp only [F]
      ring
    rw [e]
    exact dvd_add (dvd_add hβ (dvd_mul_of_dvd_left (div a ha) _))
      (dvd_mul_of_dvd_left (div b hb) _)
  obtain ⟨q, hq⟩ := hd
  have hnu : ¬ IsUnit (x - C c) := by
    intro hu
    let ev := MvPolynomial.eval (fun _ : Fin 3 => c)
    have ex : ev x = c := MvPolynomial.eval_X 0
    have ec : ev (C c) = c := MvPolynomial.eval_C
    have h := hu.map ev
    rw [map_sub, ex, ec, sub_self] at h
    exact not_isUnit_zero h
  have hu := (hir.isUnit_or_isUnit hq).resolve_left hnu
  obtain ⟨hunit, hdeg⟩ := isUnit_iff_totalDegree_of_isReduced.mp hu
  obtain ⟨d, hd, he⟩ : ∃ d : ℂ, d ≠ 0 ∧ q = C d :=
    ⟨_, isUnit_iff_ne_zero.mp hunit, totalDegree_eq_zero_iff_eq_C.mp hdeg⟩
  exact ⟨d, hd, hq.trans (congrArg (fun r : R => (x - C c) * r) he)⟩

theorem hessian_common_root_row_zero (a b β : ℂ[X])
    (hF : QuotientIsPolynomialRing 3
      (planeCoeffHom β + planeCoeffHom a * X 1 + planeCoeffHom b * X 2))
    (c : ℂ) (ha : a.eval c = 0) (hb : b.eval c = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨d, _, he⟩ := hessian_row_root_form a b β hF c ha hb
  let R := MvPolynomial (Fin 3) ℂ
  let E (v w : ℂ[X]) : R →ₐ[ℂ] ℂ[X] := aeval ![Polynomial.X, v, w]
  have ex (v w) : E v w (X 0) = Polynomial.X := aeval_X _ _
  have ey (v w) : E v w (X 1) = v := aeval_X _ _
  have ez (v w) : E v w (X 2) = w := aeval_X _ _
  have ec (v w) (r : ℂ) : E v w (C r) = Polynomial.C r := (E v w).commutes r
  have ep (v w) (p : ℂ[X]) : E v w (planeCoeffHom p) = p := by
    have h : (E v w).comp (Polynomial.aeval (X 0 : R)) = AlgHom.id ℂ ℂ[X] :=
      Polynomial.algHom_ext (by simpa using ex v w)
    exact DFunLike.congr_fun h p
  have H (v w : ℂ[X]) : β + a * v + b * w - Polynomial.C (β.eval c) =
      (Polynomial.X - Polynomial.C c) * Polynomial.C d := by
    simpa only [map_add, map_sub, map_mul, ex, ey, ez, ep, ec] using congrArg (E v w) he
  constructor
  · linear_combination H 1 0 - H 0 0
  · linear_combination H 0 1 - H 0 0

theorem hessian_row_coprime (a b β : ℂ[X])
    (hF : QuotientIsPolynomialRing 3
      (planeCoeffHom β + planeCoeffHom a * X 1 + planeCoeffHom b * X 2))
    (hne : a ≠ 0 ∨ b ≠ 0) : IsCoprime a b := by
  let g := EuclideanDomain.gcd a b
  have hga : g ∣ a := EuclideanDomain.gcd_dvd_left _ _
  have hgb : g ∣ b := EuclideanDomain.gcd_dvd_right _ _
  have noroot (c : ℂ) (hc : g.IsRoot c) : False := by
    have root (p : ℂ[X]) (hp : g ∣ p) : p.eval c = 0 := by
      obtain ⟨v, rfl⟩ := hp
      rw [Polynomial.eval_mul, show g.eval c = 0 from hc, zero_mul]
    obtain ⟨ha, hb⟩ := hessian_common_root_row_zero a b β hF c (root _ hga) (root _ hgb)
    exact hne.elim (fun h => h ha) (fun h => h hb)
  have hd : g.natDegree = 0 := by
    by_contra hn
    have hnz : g ≠ 0 := fun h => hn (by simp [h])
    have hdeg : g.degree ≠ 0 := by
      intro h
      rw [Polynomial.degree_eq_natDegree hnz] at h
      exact hn (by exact_mod_cast h)
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root g hdeg
    exact noroot c hc
  obtain ⟨d, he⟩ : ∃ d : ℂ, g = Polynomial.C d :=
    ⟨_, Polynomial.eq_C_of_natDegree_eq_zero hd⟩
  have hdn : d ≠ 0 := by
    intro h
    exact noroot 0 (by simp [he, h, Polynomial.IsRoot.def])
  have hg : IsUnit g := he.symm ▸ (isUnit_iff_ne_zero.mpr hdn).map Polynomial.C
  obtain ⟨k, hk⟩ : g ∣ 1 := hg.dvd
  have hbez : g = a * EuclideanDomain.gcdA a b + b * EuclideanDomain.gcdB a b :=
    EuclideanDomain.gcd_eq_gcd_ab a b
  refine ⟨k * EuclideanDomain.gcdA a b, k * EuclideanDomain.gcdB a b, ?_⟩
  rw [hk, hbez]
  ring

theorem hessian_zero_row_coordinate (β : ℂ[X])
    (hF : QuotientIsPolynomialRing 3 (planeCoeffHom β)) :
    IsCoordinate 3 (planeCoeffHom β) := by
  obtain ⟨d, hd, he⟩ := hessian_row_root_form 0 0 β (by simpa using hF) 0 (by simp) (by simp)
  let c := β.eval 0
  have he' : planeCoeffHom β - C c = X 0 * C d := by simpa [c] using he
  obtain ⟨φ, hφ⟩ := axis_affine_equiv (n := 2) d hd (C (-(c / d)))
  have hdc : d * (c / d) = c := by field_simp [hd]
  have hc : (C d : MvPolynomial (Fin 3) ℂ) * C (c / d) = C c := by rw [← map_mul, hdc]
  refine ⟨φ, 0, ?_⟩
  rw [hφ, rename_C, map_neg, sub_neg_eq_add, mul_add, hc]
  linear_combination -he'
```

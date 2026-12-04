```lean
open scoped Polynomial
open MvPolynomial

noncomputable def mateControl {K : Type*} [CommRing K] : MvPolynomial (Fin 3) K :=
  X 0 - (X 1 - (X 0)^2) * (X 2 - (X 0)^3)

theorem mate_zero_coordinate_quotient {n : ℕ}
    (F : MvPolynomial (Fin (n+1)) ℂ)
    (e : MvPolynomial (Fin (n+1)) ℂ ≃ₐ[ℂ] MvPolynomial (Fin (n+1)) ℂ)
    (he : e (X 0) = F) : QuotientIsPolynomialRing (n+1) F := by
  let R := MvPolynomial (Fin (n+1)) ℂ
  let S := MvPolynomial (Fin n) ℂ
  let k : R →ₐ[ℂ] S := aeval (Fin.cases 0 (fun j => X j))
  have k0 : k (X 0) = 0 := aeval_X _ _
  have ks (i : Fin n) : k (X i.succ) = X i := aeval_X _ _
  let ρ := k.comp e.symm.toAlgHom
  have re (v : R) : ρ (e v) = k v := by
    change k (e.symm (e v)) = k v
    rw [AlgEquiv.symm_apply_apply]
  have rf : ρ F = 0 := by rw [← he, re, k0]
  let I := Ideal.span {F}
  let π := Ideal.Quotient.mkₐ ℂ I
  have pf : π F = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton F))
  have hk (v : R) (hv : v ∈ I) : ρ v = 0 := by
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hv
    rw [hg, map_mul, rf, zero_mul]
  let l := Ideal.Quotient.liftₐ I ρ hk
  have lp (v : R) : l (π v) = ρ v :=
    DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp I ρ hk) v
  let b : S →ₐ[ℂ] R ⧸ I := aeval (fun i => π (e (X i.succ)))
  have bx (i : Fin n) : b (X i) = π (e (X i.succ)) := aeval_X _ _
  have lb : l.comp b = AlgHom.id ℂ S := by
    apply MvPolynomial.algHom_ext
    intro i
    change l (b (X i)) = X i
    rw [bx, lp, re, ks]
  have bk : b.comp k = π.comp e.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change b (k (X 0)) = π (e (X 0))
      rw [k0, map_zero, he, pf]
    · change b (k (X j.succ)) = π (e (X j.succ))
      rw [ks, bx]
  have bl : b.comp l = AlgHom.id ℂ _ := by
    apply AlgHom.ext
    intro y
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ I y
    change b (l (π v)) = π v
    rw [lp]
    exact (DFunLike.congr_fun bk (e.symm v)).trans (congrArg π (e.apply_symm_apply v))
  exact ⟨AlgEquiv.ofAlgHom l b lb bl⟩

theorem mate_control_coordinate_and_quotient :
    IsCoordinate 3 (mateControl (K := ℂ)) ∧ QuotientIsPolynomialRing 3 mateControl := by
  let R := MvPolynomial (Fin 3) ℂ
  let z : R := X 0
  let x : R := X 1
  let y : R := X 2
  let A : R →ₐ[ℂ] R := aeval ![z, x-z^2, y-z^3]
  let B : R →ₐ[ℂ] R := aeval ![z, x+z^2, y+z^3]
  have az : A z = z := aeval_X _ _
  have ax : A x = x-z^2 := aeval_X _ _
  have ay : A y = y-z^3 := aeval_X _ _
  have bz : B z = z := aeval_X _ _
  have bx : B x = x+z^2 := aeval_X _ _
  have by' : B y = y+z^3 := aeval_X _ _
  have ab : A.comp B = AlgHom.id ℂ R := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · exact (congrArg A bz).trans az
    · change A (B x) = x
      rw [bx, map_add, map_pow, az, ax, sub_add_cancel]
    · change A (B y) = y
      rw [by', map_add, map_pow, az, ay, sub_add_cancel]
  have ba : B.comp A = AlgHom.id ℂ R := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · exact (congrArg B az).trans bz
    · change B (A x) = x
      rw [ax, map_sub, map_pow, bz, bx, add_sub_cancel_right]
    · change B (A y) = y
      rw [ay, map_sub, map_pow, bz, by', add_sub_cancel_right]
  obtain ⟨T, hT⟩ := Problem.axis_affine_equiv (n := 2) (1 : ℂ) one_ne_zero (X 0 * X 1)
  have ht : T z = z - x*y := by
    change T (X 0) = X 0 - X (1 : Fin 3) * X (2 : Fin 3)
    have h1 : (0 : Fin 2).succ = (1 : Fin 3) := by decide
    have h2 : (1 : Fin 2).succ = (2 : Fin 3) := by decide
    simpa only [map_one, one_mul, map_mul, rename_X, h1, h2] using hT
  let e := T.trans (AlgEquiv.ofAlgHom A B ab ba)
  have he : e (X 0) = mateControl := by
    change A (T z) = z - (x-z^2)*(y-z^3)
    rw [ht, map_sub, map_mul, az, ax, ay]
  exact ⟨⟨e, 0, he⟩, mate_zero_coordinate_quotient (n := 2) _ e he⟩

theorem mate_axis_degree_obstruction {K : Type*} [Field K]
    (a b c d : K) (hd : d ≠ 0) (U V : K[X])
    (h : Polynomial.C a * (U + (U * V)^2) +
         Polynomial.C b * (V + (U * V)^3) + Polynomial.C c * (U * V) =
         Polynomial.C d) :
    U.natDegree = 0 ∧ V.natDegree = 0 := by
  have flat (t : K) (Z : K[X]) (e : Polynomial.C t * Z = Polynomial.C d) :
      Z.natDegree = 0 := by
    have hz : Z ∣ Polynomial.C d := e ▸ dvd_mul_left Z (Polynomial.C t)
    simpa only [Polynomial.natDegree_C, Nat.le_zero] using
      Polynomial.natDegree_le_of_dvd hz (Polynomial.C_ne_zero.mpr hd)
  by_cases hU : U = 0
  · subst U
    exact ⟨by simp, flat b V (by simpa using h)⟩
  by_cases hV : V = 0
  · subst V
    exact ⟨flat a U (by simpa using h), by simp⟩
  let W := U * V
  have hw : W ≠ 0 := mul_ne_zero hU hV
  have dw : W.natDegree = U.natDegree + V.natDegree := Polynomial.natDegree_mul hU hV
  have sc (t : K) (Z : K[X]) : (Polynomial.C t * Z).natDegree ≤ Z.natDegree := calc
    _ ≤ (Polynomial.C t).natDegree + Z.natDegree := Polynomial.natDegree_mul_le
    _ = _ := by simp
  have pw (t : K) (ht : t ≠ 0) (n : ℕ) :
      (Polynomial.C t * W^n).natDegree = n * W.natDegree := by
    rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr ht) (pow_ne_zero _ hw),
      Polynomial.natDegree_C, zero_add, Polynomial.natDegree_pow]
  let S := Polynomial.C d -
    (Polynomial.C a * U + Polynomial.C b * V + Polynomial.C c * W)
  have ds : S.natDegree ≤ W.natDegree := by
    apply (Polynomial.natDegree_sub_le _ _).trans
    apply max_le
    · simp
    · apply (Polynomial.natDegree_add_le _ _).trans
      apply max_le
      · apply (Polynomial.natDegree_add_le _ _).trans
        exact max_le ((sc a U).trans (by omega)) ((sc b V).trans (by omega))
      · exact sc c W
  change Polynomial.C a * (U + W^2) + Polynomial.C b * (V + W^3) +
    Polynomial.C c * W = Polynomial.C d at h
  have eqn : Polynomial.C b * W^3 = S - Polynomial.C a * W^2 := by
    dsimp only [S]
    linear_combination h
  suffices z : W.natDegree = 0 by omega
  by_cases hb : b = 0
  · have eq₂ : S = Polynomial.C a * W^2 :=
      sub_eq_zero.mp (by simpa only [hb, map_zero, zero_mul] using eqn.symm)
    by_cases ha : a = 0
    · exact flat c W (by simpa only [ha, hb, map_zero, zero_mul, zero_add] using h)
    · rw [eq₂, pw a ha 2] at ds
      omega
  · have bound := Polynomial.natDegree_sub_le S (Polynomial.C a * W^2)
    rw [← eqn, pw b hb 3] at bound
    have small := sc a (W^2)
    rw [Polynomial.natDegree_pow] at small
    omega

theorem mate_control_slice_maps_constant {K : Type*} [Field K]
    (a b c d : K) (hd : d ≠ 0) (ρ : MvPolynomial (Fin 3) K →ₐ[K] K[X])
    (hf : ρ mateControl = 0)
    (hl : ρ (C a * X 1 + C b * X 2 + C c * X 0 - C d) = 0) :
    ∀ p, ∃ t : K, ρ p = Polynomial.C t := by
  let R := MvPolynomial (Fin 3) K
  let z : R := X 0
  let x : R := X 1
  let y : R := X 2
  have hc (t : K) : ρ (C t) = Polynomial.C t := ρ.commutes t
  let U := ρ x - (ρ z)^2
  let V := ρ y - (ρ z)^3
  have hz : ρ z = U*V := by
    change ρ (z - (x-z^2)*(y-z^3)) = 0 at hf
    simpa only [map_sub, map_mul, map_pow, sub_eq_zero] using hf
  have hx : ρ x = U + (U*V)^2 := by rw [← hz]; exact (sub_add_cancel _ _).symm
  have hy : ρ y = V + (U*V)^3 := by rw [← hz]; exact (sub_add_cancel _ _).symm
  change ρ (C a * x + C b * y + C c * z - C d) = 0 at hl
  simp only [map_sub, map_mul, map_add, hc, sub_eq_zero] at hl
  rw [hx, hy, hz] at hl
  obtain ⟨du, dv⟩ := mate_axis_degree_obstruction a b c d hd U V hl
  obtain ⟨u, hu⟩ : ∃ u : K, U = Polynomial.C u :=
    ⟨_, Polynomial.eq_C_of_natDegree_eq_zero du⟩
  obtain ⟨v, hv⟩ : ∃ v : K, V = Polynomial.C v :=
    ⟨_, Polynomial.eq_C_of_natDegree_eq_zero dv⟩
  intro p
  induction p using MvPolynomial.induction_on with
  | C t => exact ⟨t, hc t⟩
  | add f g hf hg =>
    obtain ⟨s, hs⟩ := hf
    obtain ⟨t, ht⟩ := hg
    exact ⟨s+t, by rw [map_add, hs, ht, map_add]⟩
  | mul_X f i ih =>
    have hvar : ∃ t : K, ρ (X i) = Polynomial.C t := by
      fin_cases i
      · exact ⟨u*v, by change ρ z = _; rw [hz, hu, hv, map_mul]⟩
      · exact ⟨u + (u*v)^2, by change ρ x = _; rw [hx, hu, hv, map_add, map_pow, map_mul]⟩
      · exact ⟨v + (u*v)^3, by change ρ y = _; rw [hy, hu, hv, map_add, map_pow, map_mul]⟩
    obtain ⟨s, hs⟩ := ih
    obtain ⟨t, ht⟩ := hvar
    exact ⟨s*t, by rw [map_mul, hs, ht, map_mul]⟩

theorem mate_control_linear_slice_not_line {K : Type*} [Field K]
    (a b c d : K) (hd : d ≠ 0) :
    ¬ Nonempty ((MvPolynomial (Fin 3) K ⧸ Ideal.span
        {mateControl, C a * X 1 + C b * X 2 + C c * X 0 - C d}) ≃ₐ[K] K[X]) := by
  let L : MvPolynomial (Fin 3) K := C a * X 1 + C b * X 2 + C c * X 0 - C d
  let I := Ideal.span {mateControl, L}
  rintro ⟨e⟩
  let q := Ideal.Quotient.mkₐ K I
  let ρ := e.toAlgHom.comp q
  have kills (r : MvPolynomial (Fin 3) K) (hr : r ∈ I) : ρ r = 0 := by
    change e (q r) = 0
    rw [show q r = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]
  have flat := mate_control_slice_maps_constant a b c d hd ρ
    (kills mateControl (Ideal.subset_span (by simp)))
    (kills L (Ideal.subset_span (by simp)))
  obtain ⟨p, hp⟩ := (e.surjective.comp (Ideal.Quotient.mkₐ_surjective K I)) Polynomial.X
  change ρ p = Polynomial.X at hp
  obtain ⟨s, hs⟩ := flat p
  rw [hp] at hs
  exact Nat.one_ne_zero (by simpa only [Polynomial.natDegree_X, Polynomial.natDegree_C] using
    congrArg Polynomial.natDegree hs)
```

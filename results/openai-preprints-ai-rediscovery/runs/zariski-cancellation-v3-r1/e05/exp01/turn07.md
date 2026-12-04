```lean
namespace SliceLift

open MvPolynomial

private theorem ev_dvd {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (p : Polynomial R) (u v : S) :
    u - v ∣ Polynomial.aeval u p - Polynomial.aeval v p := by
  simpa only [Polynomial.eval_map, Polynomial.aeval_def] using
    Polynomial.sub_dvd_eval_sub u v (p.map (algebraMap R S))

private theorem companion {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (b z y : S) (p q : Polynomial R)
    (h : b ∣ z - Polynomial.aeval (Polynomial.aeval z p) q) :
    ∃ t, z = Polynomial.aeval (Polynomial.aeval z p + b * y) q + b * t := by
  let s := Polynomial.aeval z p + b * y
  have hb : b ∣ s - Polynomial.aeval z p := ⟨y, by dsimp [s]; ring⟩
  have hh := dvd_sub h (hb.trans (ev_dvd q s (Polynomial.aeval z p)))
  have ht : b ∣ z - Polynomial.aeval s q := by
    convert hh using 1
    ring
  obtain ⟨t, ht⟩ := ht
  exact ⟨t, by change z = Polynomial.aeval s q + b * t; linear_combination ht⟩

theorem rectify_of_mod_inverse {R : Type} [CommRing R] [IsDomain R]
    (k : R) (hk : k ≠ 0) (p q : Polynomial R)
    (hpq : (C k : MvPolynomial Bool R) ∣
      X false - Polynomial.aeval (Polynomial.aeval (X false : MvPolynomial Bool R) p) q)
    (hqp : (C k : MvPolynomial Bool R) ∣
      X false - Polynomial.aeval (Polynomial.aeval (X false : MvPolynomial Bool R) q) p) :
    ∃ E : MvPolynomial Bool R ≃ₐ[R] MvPolynomial Bool R,
      E (X false) = Polynomial.aeval (X false) p + C k * X true := by
  let S := MvPolynomial Bool R
  let z : S := X false
  let y : S := X true
  let b : S := C k
  let s := Polynomial.aeval z p + b * y
  let t := Polynomial.aeval z q + b * y
  obtain ⟨u, hu⟩ := companion b z y p q hpq
  obtain ⟨v, hv⟩ := companion b z y q p hqp
  change z = Polynomial.aeval s q + b * u at hu
  change z = Polynomial.aeval t p + b * v at hv
  let F : S →ₐ[R] S := aeval fun i : Bool => if i = false then s else u
  let G : S →ₐ[R] S := aeval fun i : Bool => if i = false then t else v
  have fz : F z = s := by simp [F, z]
  have fy : F y = u := by simp [F, y]
  have gz : G z = t := by simp [G, z]
  have gy : G y = v := by simp [G, y]
  have mapShape (H : S →ₐ[R] S) (a c : S) (r : Polynomial R) :
      H (Polynomial.aeval a r + b * c) = Polynomial.aeval (H a) r + b * H c := by
    rw [map_add, map_mul, ← Polynomial.aeval_algHom_apply H a r,
      show H b = b from H.commutes k]
  have ft : F t = z := by
    dsimp only [t]
    rw [mapShape, fz, fy]
    exact hu.symm
  have gs : G s = z := by
    dsimp only [s]
    rw [mapShape, gz, gy]
    exact hv.symm
  have hb : b ≠ 0 := C_ne_zero.mpr hk
  have fv : F v = y := by
    have hc := congrArg F hv
    rw [fz, mapShape, ft] at hc
    change Polynomial.aeval z p + b * y = Polynomial.aeval z p + b * F v at hc
    exact (mul_left_cancel₀ hb (add_left_cancel hc)).symm
  have gu : G u = y := by
    have hc := congrArg G hu
    rw [gz, mapShape, gs] at hc
    change Polynomial.aeval z q + b * y = Polynomial.aeval z q + b * G u at hc
    exact (mul_left_cancel₀ hb (add_left_cancel hc)).symm
  have hFG : F.comp G = AlgHom.id R S := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i with
    | false => change F (G z) = z; rw [gz, ft]
    | true => change F (G y) = y; rw [gy, fv]
  have hGF : G.comp F = AlgHom.id R S := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i with
    | false => change G (F z) = z; rw [fz, gs]
    | true => change G (F y) = y; rw [fy, gu]
  exact ⟨AlgEquiv.ofAlgHom F G hFG hGF, fz⟩

end SliceLift
```

```lean
open MvPolynomial

noncomputable abbrev quadInvariantChart :
    MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
  aeval (![X 2, X 2 * X 0 + X 1 ^ 2] : Fin 2 → MvPolynomial (Fin 3) ℂ)

theorem quad_ambient_shear (p : MvPolynomial (Fin 2) ℂ) :
    ∃ e : MvPolynomial (Fin 3) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 3) ℂ,
      e (X 0) = X 0 + 2 * X 1 * quadInvariantChart p - X 2 * (quadInvariantChart p)^2 ∧
      e (X 1) = X 1 - X 2 * quadInvariantChart p ∧ e (X 2) = X 2 ∧
      ∀ q, e (quadInvariantChart q) = quadInvariantChart q := by
  let R := MvPolynomial (Fin 3) ℂ
  let S (v : R) : R →ₐ[ℂ] R :=
    aeval ![X 0 + 2 * X 1 * v - X 2 * v^2, X 1 - X 2 * v, X 2]
  have sx (v : R) : S v (X 0) = X 0 + 2 * X 1 * v - X 2 * v^2 := aeval_X _ _
  have sy (v : R) : S v (X 1) = X 1 - X 2 * v := aeval_X _ _
  have sz (v : R) : S v (X 2) = X 2 := aeval_X _ _
  have s2 (v : R) : S v 2 = 2 := by
    simpa only [one_add_one_eq_two, map_one] using map_add (S v) (1 : R) 1
  have bz : quadInvariantChart (X 0) = X 2 := aeval_X _ _
  have bd : quadInvariantChart (X 1) = X 2 * X 0 + X 1^2 := aeval_X _ _
  have fixChart (v : R) : (S v).comp quadInvariantChart = quadInvariantChart := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change S v (quadInvariantChart (X 0)) = quadInvariantChart (X 0)
      rw [bz, sz]
    · change S v (quadInvariantChart (X 1)) = quadInvariantChart (X 1)
      rw [bd, map_add, map_mul, map_pow, sz, sx, sy]
      ring
  have cancel (v : R) (hv : S v v = v) :
      (S v).comp (S (-v)) = AlgHom.id ℂ R := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change S v (S (-v) (X 0)) = X 0
      simp only [sx, sy, sz, s2, map_sub, map_add, map_mul, map_pow, map_neg, hv]
      ring
    · change S v (S (-v) (X 1)) = X 1
      simp only [sy, sz, map_sub, map_mul, map_neg, hv]
      ring
    · exact (congrArg (S v) (sz (-v))).trans (sz v)
  let h := quadInvariantChart p
  have fixed (v : R) : S v h = h := DFunLike.congr_fun (fixChart v) p
  have hn : S (-h) (-h) = -h := by rw [map_neg, fixed]
  let e := AlgEquiv.ofAlgHom (S h) (S (-h)) (cancel h (fixed h))
    (by simpa only [neg_neg] using cancel (-h) hn)
  exact ⟨e, sx h, sy h, sz h, fun q => DFunLike.congr_fun (fixChart h) q⟩

theorem quad_shear_strict_drop {ι : Type*} (x y z h : MvPolynomial ι ℂ)
    (hd : (z*x + y^2).totalDegree < 2 * y.totalDegree)
    (hy : (y - z*h).totalDegree < y.totalDegree) :
    (x + 2*y*h - z*h^2).totalDegree < x.totalDegree := by
  let d := z*x + y^2
  let u := x + 2*y*h - z*h^2
  let v := y - z*h
  change d.totalDegree < 2 * y.totalDegree at hd
  change u.totalDegree < x.totalDegree
  have yn : y ≠ 0 := by intro e; simp [e] at hy
  have zn : z ≠ 0 := by intro e; simp [e] at hy
  have hn : h ≠ 0 := by intro e; simp [e] at hy
  have hyy : (y^2).totalDegree = 2 * y.totalDegree := by
    rw [pow_two, totalDegree_mul_of_isDomain yn yn]
    omega
  have xn : x ≠ 0 := by
    intro e
    have he : d = y^2 := by simp [d, e]
    rw [he, hyy] at hd
    omega
  have lower := totalDegree_sub d (z*x)
  have he : d - z*x = y^2 := by dsimp only [d]; ring
  rw [he, hyy, totalDegree_mul_of_isDomain zn xn] at lower
  have zbound := totalDegree_sub y (y - z*h)
  rw [sub_sub_cancel, totalDegree_mul_of_isDomain zn hn] at zbound
  change z.totalDegree + h.totalDegree ≤ max y.totalDegree v.totalDegree at zbound
  change v.totalDegree < y.totalDegree at hy
  have hyv : (v^2).totalDegree < 2 * y.totalDegree := by
    by_cases e : v = 0
    · simpa [e] using (show 0 < 2 * y.totalDegree by omega)
    · rw [pow_two, totalDegree_mul_of_isDomain e e]
      omega
  by_cases un : u = 0
  · rw [un, totalDegree_zero]
    omega
  · have upper := totalDegree_sub d (v^2)
    have inv : d - v^2 = z*u := by dsimp only [d, v, u]; ring
    rw [inv, totalDegree_mul_of_isDomain zn un] at upper
    omega

theorem quad_shear_pilot {A : Type*} [CommRing A] (s t : A) :
    let x := -2*t^3 - s*t^4
    let y := t + s*t^2
    let d := s*x + y^2
    d = t^2 ∧ x + 2*y*d - s*d^2 = 0 ∧ y - s*d = t := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem quad_shear_second_chart {A : Type*} [CommRing A] (s t : A) :
    let a := s*t + t^2
    let x := s^3 + t - 2*t*a - s*a^2
    let y := t + s*a
    let d := s*x + y^2
    let h := d - s^4
    h = a ∧ x + 2*y*h - s*h^2 = s^3 + t ∧ y - s*h = t := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> ring
```


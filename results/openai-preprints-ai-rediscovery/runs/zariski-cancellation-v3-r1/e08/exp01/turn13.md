```lean
namespace PlaneSliceLift

noncomputable section

abbrev Pair (R : Type) [CommRing R] := MvPolynomial Bool R
abbrev Tower (R : Type) [CommRing R] := Polynomial (Polynomial R)
abbrev Plane := MvPolynomial (Fin 2) ℂ
abbrev K := Polynomial ℂ
abbrev Base := Polynomial K

section Approximation

variable {R B T : Type} [CommRing R] [CommRing B] [Algebra R B]
  [CommRing T] [Algebra R T]

private theorem evalDvd (r : Polynomial R) {a u v : B} (h : a ∣ u - v) :
    a ∣ Polynomial.aeval u r - Polynomial.aeval v r := by
  have step (p : Polynomial R)
      (hp : a ∣ Polynomial.aeval u p - Polynomial.aeval v p) :
      a ∣ Polynomial.aeval u (p * Polynomial.X) -
        Polynomial.aeval v (p * Polynomial.X) := by
    obtain ⟨m, hm⟩ := hp
    obtain ⟨l, hl⟩ := h
    refine ⟨m * v + Polynomial.aeval u p * l, ?_⟩
    simp only [map_mul, Polynomial.aeval_X]
    linear_combination v * hm + (Polynomial.aeval u p) * hl
  induction r using Polynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    obtain ⟨m, hm⟩ := hp
    obtain ⟨l, hl⟩ := hq
    refine ⟨m + l, ?_⟩
    simp only [map_add]
    linear_combination hm + hl
  | monomial n c ih =>
    simpa only [pow_succ, ← mul_assoc] using step _ ih

private def approx (r : Polynomial R) (a s : B) : ℕ → B
  | 0 => 0
  | n + 1 => s - a * Polynomial.aeval (approx r a s n) r

private theorem approxMap (r : Polynomial R) (f : B →ₐ[R] T) (a s : B) (d : ℕ) :
    f (approx r a s d) = approx r (f a) (f s) d := by
  induction d with
  | zero => simp [approx]
  | succ d ih =>
    change f (s - a * Polynomial.aeval (approx r a s d) r) =
      f s - f a * Polynomial.aeval (approx r (f a) (f s) d) r
    rw [map_sub, map_mul, ← Polynomial.aeval_algHom_apply f, ih]

private theorem approxStep (r : Polynomial R) (a s : B) (d : ℕ) :
    a ^ d ∣ approx r a s (d + 1) - approx r a s d := by
  induction d with
  | zero => simp
  | succ d ih =>
    obtain ⟨m, hm⟩ := evalDvd r ih
    refine ⟨-m, ?_⟩
    change (s - a * Polynomial.aeval (approx r a s (d + 1)) r) -
      (s - a * Polynomial.aeval (approx r a s d) r) = a ^ (d + 1) * (-m)
    rw [pow_succ]
    linear_combination -a * hm

private theorem approxResidual (r : Polynomial R) (a s : B) (d : ℕ) :
    a ^ d ∣ s - (approx r a s d + a * Polynomial.aeval (approx r a s d) r) := by
  obtain ⟨m, hm⟩ := approxStep r a s d
  refine ⟨m, ?_⟩
  change (s - a * Polynomial.aeval (approx r a s d) r) - approx r a s d = _ at hm
  linear_combination hm

private theorem approxLeft (r : Polynomial R) (a s t : B) (d : ℕ)
    (hs : a ^ d ∣ s - (t + a * Polynomial.aeval t r)) :
    a ^ d ∣ t - approx r a s d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hpow : a ^ d ∣ a ^ (d + 1) := ⟨a, pow_succ a d⟩
    obtain ⟨m, hm⟩ := evalDvd r (ih (hpow.trans hs))
    obtain ⟨j, hj⟩ := hs
    refine ⟨-j - m, ?_⟩
    change t - (s - a * Polynomial.aeval (approx r a s d) r) = _
    rw [pow_succ] at hj ⊢
    linear_combination -hj - a * hm

theorem composition_inverse_mod_power (x : R) (d : ℕ) (p : Polynomial R)
    (hp : Polynomial.C x ∣ p - Polynomial.X) :
    ∃ q : Polynomial R,
      (Polynomial.C x ^ d ∣ Polynomial.X - Polynomial.aeval q p) ∧
      (Polynomial.C x ^ d ∣ Polynomial.X - Polynomial.aeval p q) := by
  obtain ⟨r, hr⟩ := hp
  have hp' : p = Polynomial.X + Polynomial.C x * r := by linear_combination hr
  let a := Polynomial.C x
  let q := approx r a Polynomial.X d
  refine ⟨q, ?_, ?_⟩
  · rw [hp', map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
    exact approxResidual r a Polynomial.X d
  · change a ^ d ∣ Polynomial.X - Polynomial.aeval p (approx r a Polynomial.X d)
    have ha : Polynomial.aeval p a = a := (Polynomial.aeval p).commutes x
    rw [approxMap, ha, Polynomial.aeval_X]
    apply approxLeft
    have hX : Polynomial.aeval (Polynomial.X : Polynomial R) r = r := by simp
    rw [hX, ← hp', sub_self]
    exact dvd_zero _

theorem modular_slice_plane [IsDomain R] (x : R) (hx : x ≠ 0) (d : ℕ)
    (p : Polynomial R) (hp : Polynomial.C x ∣ p - Polynomial.X) :
    ∃ e : Pair R ≃ₐ[R] Pair R,
      e (MvPolynomial.X false) =
        Polynomial.aeval (MvPolynomial.X false : Pair R) p +
          MvPolynomial.C x ^ d * MvPolynomial.X true := by
  classical
  obtain ⟨r, hr⟩ := hp
  have hp' : p = Polynomial.X + Polynomial.C x * r := by linear_combination hr
  rw [hp', map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
  let S := Pair R
  let a : S := MvPolynomial.C x
  let z : S := MvPolynomial.X false
  let y : S := MvPolynomial.X true
  let Pval : S → S := fun b => b + a * Polynomial.aeval b r
  let s := Pval z + a ^ d * y
  change ∃ e : S ≃ₐ[R] S, e z = s
  have hs : s - Pval z = a ^ d * y := by dsimp only [s]; ring
  obtain ⟨u, hu⟩ := approxLeft r a s z d ⟨y, hs⟩
  let t := approx r a z d + a ^ d * y
  have ht : t - approx r a z d = a ^ d * y := by dsimp only [t]; ring
  obtain ⟨m, hm⟩ := evalDvd r (show a ^ d ∣ t - approx r a z d from ⟨y, ht⟩)
  obtain ⟨k, hk⟩ := approxResidual r a z d
  let v := k - y - a * m
  have hv : z - Pval t = a ^ d * v := by
    dsimp only [Pval, v]
    linear_combination hk - ht - a * hm
  let F : S →ₐ[R] S := MvPolynomial.aeval (fun i : Bool => cond i u s)
  let G : S →ₐ[R] S := MvPolynomial.aeval (fun i : Bool => cond i v t)
  have fz : F z = s := MvPolynomial.aeval_X _ _
  have fy : F y = u := MvPolynomial.aeval_X _ _
  have gz : G z = t := MvPolynomial.aeval_X _ _
  have gy : G y = v := MvPolynomial.aeval_X _ _
  have fa : F a = a := F.commutes x
  have ga : G a = a := G.commutes x
  have pmap (E : S →ₐ[R] S) (b : S) : E (Pval b) = Pval (E b) := by
    have ea : E a = a := E.commutes x
    simp only [Pval, map_add, map_mul, ea, ← Polynomial.aeval_algHom_apply E]
  have ft : F t = z := by
    change F (approx r a z d + a ^ d * y) = z
    rw [map_add, map_mul, map_pow, approxMap, fa, fz, fy]
    linear_combination -hu
  have gs : G s = z := by
    change G (Pval z + a ^ d * y) = z
    rw [map_add, map_mul, map_pow, pmap, ga, gz, gy]
    linear_combination -hv
  have ha0 : a ≠ 0 := by
    intro he
    exact hx (by simpa [a] using congrArg (MvPolynomial.eval (fun _ : Bool => (0 : R))) he)
  have fv : F v = y := by
    have h := congrArg F hv
    rw [map_sub, fz, pmap, ft, map_mul, map_pow, fa] at h
    exact mul_left_cancel₀ (pow_ne_zero d ha0) (h.symm.trans hs)
  have gu : G u = y := by
    have h := congrArg G hu
    rw [map_sub, gz, approxMap, ga, gs, map_mul, map_pow, ga] at h
    exact mul_left_cancel₀ (pow_ne_zero d ha0) (h.symm.trans ht)
  have hFG : F.comp G = AlgHom.id R S := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i
    · change F (G z) = z
      rw [gz, ft]
    · change F (G y) = y
      rw [gy, fv]
  have hGF : G.comp F = AlgHom.id R S := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i
    · change G (F z) = z
      rw [fz, gs]
    · change G (F y) = y
      rw [fy, gu]
  exact ⟨AlgEquiv.ofAlgHom F G hFG hGF, fz⟩

end Approximation

private def toTower (R : Type) [CommRing R] : Pair R →ₐ[R] Tower R :=
  MvPolynomial.aeval (fun i : Bool => cond i Polynomial.X (Polynomial.C Polynomial.X))

private def fromTower (R : Type) [CommRing R] : Tower R →ₐ[R] Pair R :=
  Polynomial.eval₂AlgHom (Polynomial.aeval (MvPolynomial.X false))
    (MvPolynomial.X true) (fun _ => Commute.all _ _)

private theorem to_false (R : Type) [CommRing R] :
    toTower R (MvPolynomial.X false) = Polynomial.C Polynomial.X :=
  MvPolynomial.aeval_X _ _

private theorem to_true (R : Type) [CommRing R] :
    toTower R (MvPolynomial.X true) = Polynomial.X :=
  MvPolynomial.aeval_X _ _

private theorem from_C (R : Type) [CommRing R] (p : Polynomial R) :
    fromTower R (Polynomial.C p) = Polynomial.aeval (MvPolynomial.X false) p := by
  simp [fromTower, Polynomial.eval₂AlgHom_apply]

private theorem from_X (R : Type) [CommRing R] :
    fromTower R Polynomial.X = MvPolynomial.X true := by
  simp [fromTower, Polynomial.eval₂AlgHom_apply]

private def bt (R : Type) [CommRing R] : Pair R ≃ₐ[R] Tower R := by
  refine AlgEquiv.ofAlgHom (toTower R) (fromTower R) ?_ ?_
  · apply Polynomial.algHom_ext'
    · apply Polynomial.algHom_ext'
      · apply AlgHom.ext
        intro c
        exact ((toTower R).comp (fromTower R)).commutes c
      · change toTower R (fromTower R (Polynomial.C Polynomial.X)) = Polynomial.C Polynomial.X
        rw [from_C, Polynomial.aeval_X, to_false]
    · change toTower R (fromTower R Polynomial.X) = Polynomial.X
      rw [from_X, to_true]
  · apply MvPolynomial.algHom_ext
    intro i
    cases i
    · change fromTower R (toTower R (MvPolynomial.X false)) = MvPolynomial.X false
      rw [to_false, from_C, Polynomial.aeval_X]
    · change fromTower R (toTower R (MvPolynomial.X true)) = MvPolynomial.X true
      rw [to_true, from_X]

@[simp] private theorem bt_false (R : Type) [CommRing R] :
    bt R (MvPolynomial.X false) = Polynomial.C Polynomial.X := to_false R

@[simp] private theorem bt_true (R : Type) [CommRing R] :
    bt R (MvPolynomial.X true) = Polynomial.X := to_true R

private def swap (R : Type) [CommRing R] : Tower R ≃ₐ[R] Tower R :=
  (bt R).symm.trans ((MvPolynomial.renameEquiv R (Equiv.swap false true)).trans (bt R))

private theorem swap_X (R : Type) [CommRing R] :
    swap R Polynomial.X = Polynomial.C Polynomial.X := by
  change bt R ((MvPolynomial.renameEquiv R (Equiv.swap false true))
    ((bt R).symm Polynomial.X)) = Polynomial.C Polynomial.X
  rw [(bt R).symm_apply_eq.mpr (bt_true R).symm]
  simp

private theorem swap_CX (R : Type) [CommRing R] :
    swap R (Polynomial.C Polynomial.X) = Polynomial.X := by
  change bt R ((MvPolynomial.renameEquiv R (Equiv.swap false true))
    ((bt R).symm (Polynomial.C Polynomial.X))) = Polynomial.X
  rw [(bt R).symm_apply_eq.mpr (bt_false R).symm]
  simp

private theorem eval_CX (R : Type) [CommRing R] (p : Polynomial R) :
    Polynomial.aeval (Polynomial.C Polynomial.X : Tower R) p = Polynomial.C p := by
  let f : Polynomial R →ₐ[R] Tower R := Polynomial.CAlgHom
  have h : Polynomial.aeval (Polynomial.C Polynomial.X : Tower R) = f := by
    apply Polynomial.algHom_ext'
    · apply AlgHom.ext
      intro c
      exact ((Polynomial.aeval (Polynomial.C Polynomial.X : Tower R)).commutes c).trans
        (f.commutes c).symm
    · exact Polynomial.aeval_X _
  exact DFunLike.congr_fun h p

private theorem tower_modular (R : Type) [CommRing R] [IsDomain R]
    (x : R) (hx : x ≠ 0) (d : ℕ) (p : Polynomial R)
    (hp : Polynomial.C x ∣ p - Polynomial.X) :
    ∃ α : Tower R ≃ₐ[R] Tower R, α (Polynomial.C Polynomial.X) =
      Polynomial.C p + Polynomial.C (Polynomial.C x) ^ d * Polynomial.X := by
  obtain ⟨e, he⟩ := modular_slice_plane x hx d p hp
  refine ⟨(bt R).symm.trans (e.trans (bt R)), ?_⟩
  change bt R (e ((bt R).symm (Polynomial.C Polynomial.X))) = _
  have hx' : bt R (MvPolynomial.C x) = Polynomial.C (Polynomial.C x) :=
    (bt R).commutes x
  rw [(bt R).symm_apply_eq.mpr (bt_false R).symm, he, map_add, map_mul, map_pow,
    ← Polynomial.aeval_algHom_apply (bt R), bt_false, bt_true, hx', eval_CX]

private theorem mapE_C {A B : Type} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] (E : A ≃ₐ[ℂ] B) (a : A) :
    Polynomial.mapAlgEquiv E (Polynomial.C a) = Polynomial.C (E a) :=
  Polynomial.map_C _

private theorem mapE_X {A B : Type} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] (E : A ≃ₐ[ℂ] B) :
    Polynomial.mapAlgEquiv E Polynomial.X = Polynomial.X :=
  Polynomial.map_X _

private theorem map_shape {A B : Type} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] (E : A ≃ₐ[ℂ] B) (f x : A) (d : ℕ) :
    Polynomial.mapAlgEquiv E
        (Polynomial.C f + Polynomial.C x ^ d * Polynomial.X) =
      Polynomial.C (E f) + Polynomial.C (E x) ^ d * Polynomial.X := by
  rw [map_add, map_mul, map_pow, mapE_C E f, mapE_C E x, mapE_X E]

private def standard3 : MvPolynomial (Fin 3) ℂ ≃ₐ[ℂ] Polynomial Base :=
  (MvPolynomial.finSuccEquiv ℂ 2).trans (Polynomial.mapAlgEquiv
    ((MvPolynomial.finSuccEquiv ℂ 1).trans
      (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cancellation_of_plane_coordinate
    (A : Type) [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] Tower Plane) (d : ℕ) (F : Polynomial Plane)
    (hs : e Polynomial.X = Polynomial.C F +
      Polynomial.C Polynomial.X ^ d * Polynomial.X)
    (E : Plane ≃ₐ[ℂ] Polynomial K) (hg : E (F.coeff 0) = Polynomial.X) :
    Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin 3) ℂ) := by
  let L : Polynomial Plane ≃ₐ[ℂ] Polynomial Base :=
    (Polynomial.mapAlgEquiv E).trans ((swap K).restrictScalars ℂ)
  have Lx : L Polynomial.X = Polynomial.C Polynomial.X := by
    change swap K (Polynomial.mapAlgEquiv E Polynomial.X) = _
    rw [mapE_X, swap_X]
  have Lg : L (Polynomial.C (F.coeff 0)) = Polynomial.X := by
    change swap K (Polynomial.mapAlgEquiv E (Polynomial.C (F.coeff 0))) = _
    rw [mapE_C, hg, swap_CX]
  obtain ⟨r, hr⟩ := Polynomial.X_dvd_sub_C (p := F)
  have hmod : Polynomial.C (Polynomial.X : Base) ∣ L F - Polynomial.X := by
    refine ⟨L r, ?_⟩
    simpa only [map_sub, map_mul, Lg, Lx] using congrArg L hr
  obtain ⟨α, hα⟩ := tower_modular Base Polynomial.X Polynomial.X_ne_zero d (L F) hmod
  have H := (congrArg (fun p : Tower Plane => Polynomial.mapAlgEquiv L p) hs).trans
    (map_shape L F (Polynomial.X : Polynomial Plane) d)
  rw [Lx] at H
  have H' : Polynomial.mapAlgEquiv L (e Polynomial.X) = α (Polynomial.C Polynomial.X) :=
    H.trans hα.symm
  let e' := (e.trans (Polynomial.mapAlgEquiv L)).trans
    ((α.symm.trans (swap Base)).restrictScalars ℂ)
  have he' : e' Polynomial.X = Polynomial.X := by
    change swap Base (α.symm (Polynomial.mapAlgEquiv L (e Polynomial.X))) = _
    exact (congrArg (fun p : Tower Base => swap Base (α.symm p)) H').trans
      ((congrArg (swap Base) (α.symm_apply_apply (Polynomial.C Polynomial.X))).trans
        (swap_CX Base))
  obtain ⟨b⟩ := qc_descend e' he'
  exact ⟨b.trans standard3.symm⟩

end
end PlaneSliceLift
```

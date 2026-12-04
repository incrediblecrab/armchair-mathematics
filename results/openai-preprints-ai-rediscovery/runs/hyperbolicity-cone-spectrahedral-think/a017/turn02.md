```lean
def vamosTripleTerm {R : Type*} [CommRing R] (x : Fin 7 → R) : R :=
  x 0 * x 1 * ((x 2 + x 3) + (x 4 + x 5)) +
  x 2 * x 3 * ((x 0 + x 1) + (x 4 + x 5)) +
  x 4 * x 5 * ((x 0 + x 1) + (x 2 + x 3)) +
  (x 0 + x 1) * (x 2 + x 3) * (x 4 + x 5)

def vamosSlopeTerm {R : Type*} [CommRing R] (x : Fin 7 → R) : R :=
  vamosTripleTerm x +
  x 6 * (x 4 * x 5 + (x 0 + x 1) * (x 2 + x 3) +
    (x 0 + x 1) * (x 4 + x 5) + (x 2 + x 3) * (x 4 + x 5))

def vamosInterceptTerm {R : Type*} [CommRing R] (x : Fin 7 → R) : R :=
  x 0 * x 1 * (x 2 + x 3) * (x 4 + x 5) +
  x 2 * x 3 * (x 0 + x 1) * (x 4 + x 5) +
  x 4 * x 5 * (x 0 + x 1) * (x 2 + x 3) +
  x 6 * vamosTripleTerm x

noncomputable def vamosContraction : MvPolynomial (Fin 7) ℝ :=
  vamosSlopeTerm MvPolynomial.X

noncomputable def vamosDeletion : MvPolynomial (Fin 7) ℝ :=
  vamosInterceptTerm MvPolynomial.X

private theorem vamosSlope_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : Fin 7 → R) :
    f (vamosSlopeTerm x) = vamosSlopeTerm (fun i => f (x i)) := by
  simp [vamosSlopeTerm, vamosTripleTerm]

private theorem vamosIntercept_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : Fin 7 → R) :
    f (vamosInterceptTerm x) = vamosInterceptTerm (fun i => f (x i)) := by
  simp [vamosInterceptTerm, vamosTripleTerm]

/-- With the last element of pair D marked, the Vámos basis polynomial
is `a * z + b`. Its contraction `a` and deletion `b` have no common
nonunit factor, without any assumption about a representing pencil. -/
set_option maxHeartbeats 4000000 in
theorem vamos_contraction_deletion_relPrime :
    IsRelPrime vamosContraction vamosDeletion := by
  let S := MvPolynomial (Fin 7) ℝ
  let Z : Fin 7 → Polynomial S := fun i =>
    Polynomial.X + Polynomial.C (MvPolynomial.X i)
  let lift : S →+* Polynomial S :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp (MvPolynomial.C : ℝ →+* S)) Z
  let back : Polynomial S →+* S := Polynomial.evalRingHom 0
  have hX (i : Fin 7) : lift (MvPolynomial.X i) = Z i := by simp [lift]
  have hback (r : S) : back (lift r) = r := by
    change MvPolynomial (Fin 7) ℝ at r
    induction r using MvPolynomial.induction_on
    · simp [back, lift]
    · rename_i p q hp hq
      simp only [map_add, hp, hq]
    · rename_i p i hp
      rw [map_mul, map_mul, hp, hX]
      simp [back, Z]
  have hal : lift vamosContraction = vamosSlopeTerm Z := by
    simpa only [vamosContraction, hX] using
      vamosSlope_map lift (MvPolynomial.X : Fin 7 → S)
  have hbl : lift vamosDeletion = vamosInterceptTerm Z := by
    simpa only [vamosDeletion, hX] using
      vamosIntercept_map lift (MvPolynomial.X : Fin 7 → S)
  let off : Fin 7 → ℝ := fun i => if i.val < 4 then 0 else 1
  let f : S →+* ℝ := MvPolynomial.eval off
  apply graph_coprime_of_one_slice lift back hback f
  · rw [hal]
    have hle : (vamosSlopeTerm Z).natDegree ≤ 3 := by
      unfold vamosSlopeTerm vamosTripleTerm
      dsimp only [Z]
      compute_degree!
    have hc : (vamosSlopeTerm Z).coeff 3 = 33 := by
      unfold vamosSlopeTerm vamosTripleTerm
      dsimp only [Z]
      compute_degree!
    have hn : (vamosSlopeTerm Z).coeff 3 ≠ 0 := by
      rw [hc]
      exact Nat.cast_ne_zero.mpr (by decide : 33 ≠ 0)
    have hd := le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hn)
    change IsUnit ((vamosSlopeTerm Z).coeff (vamosSlopeTerm Z).natDegree)
    rw [hd, hc]
    simpa using (isUnit_iff_ne_zero.mpr (by norm_num : (33 : ℝ) ≠ 0)).map
      (MvPolynomial.C : ℝ →+* S)
  · let T := (Polynomial.X : Polynomial ℝ)
    let A := 33*T^3 + 43*T^2 + 15*T + 1
    let B := 4*T*(T+1)*(4*T+1)*(2*T+1)
    have hZ (i : Fin 7) : (Polynomial.mapRingHom f) (Z i) =
        T + Polynomial.C (off i) := by simp [Z, T, f]
    have hA : (lift vamosContraction).map f = A := by
      rw [hal]
      change (Polynomial.mapRingHom f) (vamosSlopeTerm Z) = A
      rw [vamosSlope_map]
      simp only [hZ]
      norm_num [vamosSlopeTerm, vamosTripleTerm, off, A] <;> ring
    have hB : (lift vamosDeletion).map f = B := by
      rw [hbl]
      change (Polynomial.mapRingHom f) (vamosInterceptTerm Z) = B
      rw [vamosIntercept_map]
      simp only [hZ]
      norm_num [vamosInterceptTerm, vamosTripleTerm, off, B] <;> ring
    rw [hA, hB]
    intro d hda hdb
    let U := 148 + 8515*T + 34018*T^2 + 25688*T^3
    let V := 10735 + 92962*T + 105963*T^2
    have he : (4*U)*A - V*B = 592 := by dsimp [A, B, U, V]; ring
    have hdiv : d ∣ (592 : Polynomial ℝ) := he ▸
      dvd_sub (dvd_mul_of_dvd_right hda (4*U)) (dvd_mul_of_dvd_right hdb V)
    have hu : IsUnit (592 : Polynomial ℝ) := by
      simpa using (isUnit_iff_ne_zero.mpr (by norm_num : (592 : ℝ) ≠ 0)).map
        (Polynomial.C : ℝ →+* Polynomial ℝ)
    exact isUnit_iff_dvd_one.mpr (hdiv.trans (isUnit_iff_dvd_one.mp hu))
```

```lean
theorem graph_coprime_of_one_slice
    {R S K : Type*} [CommRing R] [CommRing S] [IsDomain S] [Field K]
    (lift : R →+* Polynomial S) (back : Polynomial S →+* R)
    (hback : ∀ r, back (lift r) = r) (f : S →+* K) (a b : R)
    (ha : IsUnit (lift a).leadingCoeff)
    (hslice : IsRelPrime ((lift a).map f) ((lift b).map f)) :
    IsRelPrime a b := by
  intro d hda hdb
  have h₁ := map_dvd lift hda
  have h₂ := map_dvd lift hdb
  have hm : IsUnit ((lift d).map f) :=
    hslice (map_dvd (Polynomial.mapRingHom f) h₁)
      (map_dvd (Polynomial.mapRingHom f) h₂)
  obtain ⟨q, hq⟩ := h₁
  rw [hq, Polynomial.leadingCoeff_mul] at ha
  have hu : IsUnit (lift d).leadingCoeff := isUnit_of_mul_isUnit_left ha
  have hn : f (lift d).leadingCoeff ≠ 0 := (hu.map f).ne_zero
  have hdeg := Polynomial.natDegree_map_of_leadingCoeff_ne_zero f hn
  have hdvd : ((lift d).map f) ∣ (1 : Polynomial K) := isUnit_iff_dvd_one.mp hm
  have hle := Polynomial.natDegree_le_of_dvd hdvd (one_ne_zero : (1 : Polynomial K) ≠ 0)
  rw [Polynomial.natDegree_one, hdeg] at hle
  have hzero : (lift d).natDegree = 0 := Nat.le_zero.mp hle
  have hconst : lift d = Polynomial.C (lift d).leadingCoeff := by
    change lift d = Polynomial.C ((lift d).coeff (lift d).natDegree)
    rw [hzero]
    exact Polynomial.eq_C_of_natDegree_eq_zero hzero
  have hunit : IsUnit (lift d) := by
    rw [hconst]
    exact hu.map (Polynomial.C : S →+* Polynomial S)
  simpa only [hback] using hunit.map back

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

set_option maxHeartbeats 4000000 in
theorem vamos_contraction_deletion_relPrime :
    IsRelPrime vamosContraction vamosDeletion := by
  let S := MvPolynomial (Fin 7) ℝ
  let Z : Fin 7 → Polynomial S := fun i =>
    Polynomial.X + Polynomial.C (MvPolynomial.X i)
  let lift : S →+* Polynomial S :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp (MvPolynomial.C : ℝ →+* S)) Z
  let back : Polynomial S →+* S := Polynomial.evalRingHom 0
  have hX (i : Fin 7) : lift (MvPolynomial.X i) = Z i := by
    change MvPolynomial.eval₂ (Polynomial.C.comp (MvPolynomial.C : ℝ →+* S)) Z
      (MvPolynomial.X i) = Z i
    rw [MvPolynomial.eval₂_X]
  have hC (c : ℝ) : lift (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
    change MvPolynomial.eval₂ (Polynomial.C.comp (MvPolynomial.C : ℝ →+* S)) Z
      (MvPolynomial.C c) = _
    simp only [MvPolynomial.eval₂_C, RingHom.comp_apply]
  have hback (r : S) : back (lift r) = r := by
    change MvPolynomial (Fin 7) ℝ at r
    induction r using MvPolynomial.induction_on
    · rename_i c
      rw [hC] <;> simp [back]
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
  refine graph_coprime_of_one_slice lift back hback f vamosContraction vamosDeletion ?_ ?_
  · rw [hal]
    have hle : (vamosSlopeTerm Z).natDegree ≤ 3 := by
      unfold vamosSlopeTerm vamosTripleTerm
      dsimp only [Z]
      compute_degree!
    have hc : (vamosSlopeTerm Z).coeff 3 = 33 := by
      unfold vamosSlopeTerm vamosTripleTerm
      dsimp only [Z]
      compute_degree! <;> norm_num <;> ring
    have hn : (vamosSlopeTerm Z).coeff 3 ≠ 0 := by
      rw [hc]
      exact Nat.cast_ne_zero.mpr (by decide : 33 ≠ 0)
    have hd := le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hn)
    change IsUnit ((vamosSlopeTerm Z).coeff (vamosSlopeTerm Z).natDegree)
    rw [hd, hc]
    have h33 : (MvPolynomial.C : ℝ →+* S) (33 : ℝ) = (33 : S) :=
      map_natCast (MvPolynomial.C : ℝ →+* S) 33
    rw [← h33]
    exact (isUnit_iff_ne_zero.mpr (by norm_num : (33 : ℝ) ≠ 0)).map
      (MvPolynomial.C : ℝ →+* S)
  · let T := (Polynomial.X : Polynomial ℝ)
    let A := 33*T^3 + 43*T^2 + 15*T + 1
    let B := 4*T*(T+1)*(4*T+1)*(2*T+1)
    have hfX (i : Fin 7) : f (MvPolynomial.X i) = off i := by
      change MvPolynomial.eval₂ (RingHom.id ℝ) off (MvPolynomial.X i) = off i
      rw [MvPolynomial.eval₂_X]
    have hZ (i : Fin 7) : (Polynomial.mapRingHom f) (Z i) =
        T + Polynomial.C (off i) := by
      change (Polynomial.X + Polynomial.C (MvPolynomial.X i : S)).map f =
        Polynomial.X + Polynomial.C (off i)
      simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
      exact congrArg (fun r : ℝ => Polynomial.X + Polynomial.C r) (hfX i)
    have o₀ : off 0 = 0 := rfl
    have o₁ : off 1 = 0 := rfl
    have o₂ : off 2 = 0 := rfl
    have o₃ : off 3 = 0 := rfl
    have o₄ : off 4 = 1 := rfl
    have o₅ : off 5 = 1 := rfl
    have o₆ : off 6 = 1 := rfl
    have hA : (lift vamosContraction).map f = A := by
      rw [hal]
      change (Polynomial.mapRingHom f) (vamosSlopeTerm Z) = A
      rw [vamosSlope_map]
      simp only [hZ, vamosSlopeTerm, vamosTripleTerm, o₀, o₁, o₂, o₃, o₄, o₅, o₆,
        Polynomial.C_0, Polynomial.C_1, add_zero, A] <;> ring
    have hB : (lift vamosDeletion).map f = B := by
      rw [hbl]
      change (Polynomial.mapRingHom f) (vamosInterceptTerm Z) = B
      rw [vamosIntercept_map]
      simp only [hZ, vamosInterceptTerm, vamosTripleTerm, o₀, o₁, o₂, o₃, o₄, o₅, o₆,
        Polynomial.C_0, Polynomial.C_1, add_zero, B] <;> ring
    rw [hA, hB]
    intro d hda hdb
    let U := 148 + 8515*T + 34018*T^2 + 25688*T^3
    let V := 10735 + 92962*T + 105963*T^2
    have he : (4*U)*A - V*B = 592 := by dsimp [A, B, U, V]; ring
    have hdiv : d ∣ (592 : Polynomial ℝ) := by
      rw [← he]
      exact dvd_sub (dvd_mul_of_dvd_right hda (4*U)) (dvd_mul_of_dvd_right hdb V)
    have h592 : (Polynomial.C : ℝ →+* Polynomial ℝ) (592 : ℝ) = (592 : Polynomial ℝ) :=
      map_natCast (Polynomial.C : ℝ →+* Polynomial ℝ) 592
    have hu : IsUnit (592 : Polynomial ℝ) := by
      rw [← h592]
      exact (isUnit_iff_ne_zero.mpr (by norm_num : (592 : ℝ) ≠ 0)).map
        (Polynomial.C : ℝ →+* Polynomial ℝ)
    exact isUnit_iff_dvd_one.mpr (hdiv.trans (isUnit_iff_dvd_one.mp hu))

/-- If finitely many block determinants cover a positive product patch of
the marked Vámos graph by their zero sets, one block contains the entire
Vámos factor. The quotient is not constrained by this conclusion. -/
theorem vamos_graph_one_block_dvd {β : Type} [Fintype β]
    (s : Fin 7 → Set ℝ) (hs : ∀ i, (s i).Infinite)
    (hpos : ∀ i, s i ⊆ Set.Ioi 0)
    (D : β → Polynomial (MvPolynomial (Fin 7) ℝ))
    (hcover : ∀ x ∈ Set.univ.pi s, ∃ j,
      (D j).eval₂ (MvPolynomial.eval x)
        (-(MvPolynomial.eval x vamosDeletion) / MvPolynomial.eval x vamosContraction) = 0) :
    ∃ j, Polynomial.C vamosContraction * Polynomial.X + Polynomial.C vamosDeletion ∣ D j := by
  have ha : ∀ x ∈ Set.univ.pi s, MvPolynomial.eval x vamosContraction ≠ 0 := by
    intro x hx
    have hx' (i : Fin 7) : 0 < x i := hpos i (hx i (Set.mem_univ i))
    have he : MvPolynomial.eval x vamosContraction = vamosSlopeTerm x := by
      simpa only [vamosContraction, MvPolynomial.eval_X] using
        vamosSlope_map (MvPolynomial.eval x)
          (MvPolynomial.X : Fin 7 → MvPolynomial (Fin 7) ℝ)
    rw [he]
    apply ne_of_gt
    unfold vamosSlopeTerm vamosTripleTerm
    repeat' first | apply add_pos | apply mul_pos | exact hx' _
  obtain ⟨j, hj⟩ := faceGraph_singleBlock s hs vamosContraction vamosDeletion D ha hcover
  exact ⟨j, rational_graph_dvd s hs vamosContraction vamosDeletion (D j)
    vamos_contraction_deletion_relPrime ha (fun x hx => hj ℝ (MvPolynomial.eval x) (ha x hx))⟩
```

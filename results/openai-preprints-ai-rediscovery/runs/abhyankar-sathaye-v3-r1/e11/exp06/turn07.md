```lean
open MvPolynomial

private theorem face_finite_coeff_model {ι α : Type*} [Fintype α]
    (p : α → MvPolynomial ι ℂ) :
    ∃ (s : Finset ℂ) (P : α → MvPolynomial ι (Algebra.adjoin ℤ (s : Set ℂ))),
      ∀ j, MvPolynomial.map (Algebra.adjoin ℤ (s : Set ℂ)).val.toRingHom (P j) = p j := by
  classical
  let s : Finset ℂ := Finset.univ.biUnion fun j : α => (p j).support.image (p j).coeff
  let S := Algebra.adjoin ℤ (s : Set ℂ)
  have hc (j : α) (e) (he : e ∈ (p j).support) : (p j).coeff e ∈ S :=
    Algebra.subset_adjoin (show (p j).coeff e ∈ s from
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_image.mpr ⟨e, he, rfl⟩⟩)
  let c (j : α) (e : ι →₀ ℕ) : S :=
    if h : (p j).coeff e ∈ S then ⟨(p j).coeff e, h⟩ else 0
  let P (j : α) : MvPolynomial ι S := ∑ e ∈ (p j).support, monomial e (c j e)
  refine ⟨s, P, fun j => ?_⟩
  change MvPolynomial.map S.val.toRingHom (∑ e ∈ (p j).support, monomial e (c j e)) = p j
  rw [map_sum]
  apply Eq.trans _ (p j).as_sum.symm
  apply Finset.sum_congr rfl
  intro e he
  rw [MvPolynomial.map_monomial]
  change monomial e ((c j e : S) : ℂ) = monomial e ((p j).coeff e)
  simp only [c, dif_pos (hc j e he)]

private theorem face_model_map_pderiv {ι R K : Type*} [CommRing R] [CommRing K]
    (f : R →+* K) (i : ι) (V : MvPolynomial ι R) :
    MvPolynomial.map f (pderiv i V) = pderiv i (MvPolynomial.map f V) := by
  ext d
  simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_pderiv, map_mul, map_add,
    map_natCast, map_one]

private theorem face_model_map_int {ι R K : Type*} [CommRing R] [CommRing K]
    (f : R →+* K) (A : MvPolynomial ι ℤ) :
    MvPolynomial.map f (MvPolynomial.map (Int.castRingHom R) A) =
      MvPolynomial.map (Int.castRingHom K) A := by
  induction A using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a i ha => simp only [map_mul, MvPolynomial.map_X, ha]

private theorem face_model_mem_support {ι R : Type*} [CommRing R]
    (V : MvPolynomial ι R) (e : ι →₀ ℕ) : e ∈ V.support ↔ V.coeff e ≠ 0 := by
  classical
  first | exact MvPolynomial.mem_support_iff | exact Finsupp.mem_support_iff | simp

private theorem face_model_prime_divergence {ι K : Type*} [Fintype ι] [Field K]
    (l : ℕ) [CharP K (l+2)] (T H : MvPolynomial ι K) (Z : ι → MvPolynomial ι K)
    (h : H*T = ∑ i, (T*pderiv i (Z i) - Z i*pderiv i T)) :
    ∃ Q : ι → MvPolynomial ι K, H*T^(l+1) = ∑ i, pderiv i (Q i) := by
  have hn : ((l+1 : ℕ) : MvPolynomial ι K) = -1 := by
    have e := CharP.cast_eq_zero (MvPolynomial ι K) (l+2)
    rw [show l+2 = (l+1)+1 by omega, Nat.cast_add, Nat.cast_one] at e
    linear_combination e
  have hp (i : ι) (j : ℕ) : pderiv i (T^(j+1)) =
      ((j+1 : ℕ) : MvPolynomial ι K) * T^j * pderiv i T := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ T (j+1), Derivation.leibniz, ih]
      simp only [smul_eq_mul, Nat.cast_succ, pow_succ]
      ring
  refine ⟨fun i => Z i*T^(l+1), ?_⟩
  calc
    _ = (H*T)*T^l := by rw [pow_succ']; ring
    _ = _ := by
      rw [h, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Derivation.leibniz, hp i l, hn]
      simp only [smul_eq_mul, pow_succ]
      ring

theorem face_spread_certificate {ι : Type*} [Fintype ι]
    (A : MvPolynomial ι ℤ) (V : MvPolynomial ι ℂ) (m : ι →₀ ℕ)
    (Z : ι → MvPolynomial ι ℂ)
    (he : let T := MvPolynomial.map (Int.castRingHom ℂ) A + V
          monomial m 1 * T = ∑ i, (T * pderiv i (Z i) - Z i * pderiv i T)) :
    ∃ (s : Finset ℂ) (v : MvPolynomial ι (Algebra.adjoin ℤ (s : Set ℂ))),
      MvPolynomial.map (Algebra.adjoin ℤ (s : Set ℂ)).val.toRingHom v = V ∧
      ∀ (K : Type) [Field K] (l : ℕ) [CharP K (l+2)]
        (f : Algebra.adjoin ℤ (s : Set ℂ) →+* K),
        (MvPolynomial.map f v).support ⊆ V.support ∧
        ∃ Q : ι → MvPolynomial ι K,
          monomial m 1 * (MvPolynomial.map (Int.castRingHom K) A + MvPolynomial.map f v)^(l+1) =
            ∑ i, pderiv i (Q i) := by
  classical
  let p : Option ι → MvPolynomial ι ℂ
    | none => V
    | some i => Z i
  obtain ⟨s, P, hP⟩ := face_finite_coeff_model p
  let S := Algebra.adjoin ℤ (s : Set ℂ)
  let j : S →+* ℂ := S.val.toRingHom
  let T := MvPolynomial.map (Int.castRingHom S) A + P none
  let H : MvPolynomial ι S := monomial m 1
  have hv : MvPolynomial.map j (P none) = V := hP none
  have hz (i : ι) : MvPolynomial.map j (P (some i)) = Z i := hP (some i)
  have ht : MvPolynomial.map j T = MvPolynomial.map (Int.castRingHom ℂ) A + V := by
    rw [show T = _ + P none from rfl, map_add, face_model_map_int, hv]
  have hh : MvPolynomial.map j H = monomial m 1 := by simp [H]
  have hinj : Function.Injective (MvPolynomial.map (σ := ι) j) := by
    intro a b hab
    apply MvPolynomial.ext
    intro d
    apply Subtype.ext
    exact (by simpa only [MvPolynomial.coeff_map] using
      congrArg (fun W : MvPolynomial ι ℂ => W.coeff d) hab :
      j (a.coeff d) = j (b.coeff d))
  have hS : H*T = ∑ i, (T*pderiv i (P (some i)) - P (some i)*pderiv i T) := by
    apply hinj
    simpa only [map_mul, map_sum, map_sub, face_model_map_pderiv, hh, ht, hz] using he
  refine ⟨s, P none, hv, ?_⟩
  intro K _ l _ f
  constructor
  · intro d hd
    apply (face_model_mem_support V d).mpr
    intro hzero
    have eq := congrArg (fun W : MvPolynomial ι ℂ => W.coeff d) hv
    change (MvPolynomial.map j (P none)).coeff d = V.coeff d at eq
    rw [MvPolynomial.coeff_map, hzero] at eq
    have eq' : (P none).coeff d = 0 := Subtype.ext eq
    apply (face_model_mem_support _ _).mp hd
    rw [MvPolynomial.coeff_map, eq', map_zero]
  · have hk := congrArg (MvPolynomial.map f) hS
    simp only [map_mul, map_sub, map_sum, face_model_map_pderiv] at hk
    obtain ⟨Q, hQ⟩ := face_model_prime_divergence l _ _ _ hk
    exact ⟨Q, by simpa only [H, T, MvPolynomial.map_monomial, map_one,
      map_add, face_model_map_int] using hQ⟩
```

```lean
open MvPolynomial

namespace Ramification

section Cover
variable {R : Type*} [CommRing R] {F : R}

abbrev Cover (F : R) := QuadraticAlgebra R F 0

def base (F h : R) : Cover F := ⟨h, 0⟩

def norm (u : Cover F) : R := u.re ^ 2 - F * u.im ^ 2

theorem norm_mul (u v : Cover F) : norm (u * v) = norm u * norm v := by
  simp [norm] <;> ring

theorem unit_of_norm (u : Cover F) (hu : IsUnit (norm u)) : IsUnit u := by
  obtain ⟨t, ht⟩ := isUnit_iff_exists_inv.mp hu
  refine isUnit_iff_exists_inv.mpr ⟨⟨u.re * t, -(u.im * t)⟩, ?_⟩
  apply QuadraticAlgebra.ext
  · change (u * (⟨u.re * t, -(u.im * t)⟩ : Cover F)).re = 1
    simp [norm] at * <;> linear_combination ht
  · change (u * (⟨u.re * t, -(u.im * t)⟩ : Cover F)).im = 0
    simp <;> ring

theorem base_dvd_components {h : R} {u : Cover F} (hd : base F h ∣ u) :
    h ∣ u.re ∧ h ∣ u.im := by
  obtain ⟨v, rfl⟩ := hd
  exact ⟨⟨v.re, by simp [base]⟩, ⟨v.im, by simp [base]⟩⟩

theorem base_not_prime_of_square {h g : R} (hh : ¬ IsUnit h) (hsq : h ∣ F - g^2) :
    ¬ Prime (base F h) := by
  obtain ⟨t, ht⟩ := hsq
  let u : Cover F := ⟨-g, 1⟩
  let v : Cover F := ⟨g, 1⟩
  have hd : base F h ∣ u * v := by
    refine ⟨base F t, ?_⟩
    apply QuadraticAlgebra.ext
    · simp [u, v, base] <;> linear_combination ht
    · simp [u, v, base]
  intro hp
  rcases hp.dvd_or_dvd hd with hu | hv
  · exact hh (isUnit_of_dvd_one (base_dvd_components hu).2)
  · exact hh (isUnit_of_dvd_one (base_dvd_components hv).2)

def coverEval {S : Type*} [CommRing S] (b : R →+* S) (x : S) (hx : x^2 = b F) :
    Cover F →+* S where
  toFun u := b u.re + b u.im * x
  map_zero' := by change b 0 + b 0 * x = 0; simp
  map_one' := by change b 1 + b 0 * x = 1; simp
  map_add' u v := by
    change b (u.re + v.re) + b (u.im + v.im) * x = _
    simp <;> ring
  map_mul' u v := by
    change b (u*v).re + b (u*v).im * x = (b u.re + b u.im * x) * (b v.re + b v.im * x)
    simp <;> linear_combination -(b u.im * b v.im) * hx

end Cover

theorem polynomial_cover_of_coordinate {n : ℕ} {F : MvPolynomial (Fin n) ℂ}
    (hc : IsCoordinate n F) : Nonempty (Cover F ≃+* MvPolynomial (Fin n) ℂ) := by
  classical
  obtain ⟨φ, i, rfl⟩ := hc
  let R := MvPolynomial (Fin n) ℂ
  let F : R := φ (X i)
  let B := algebraMap R (Cover F)
  let W : Cover F := ⟨0, 1⟩
  have W2 : W^2 = B F := by
    change W^2 = base F F
    rw [pow_two]
    apply QuadraticAlgebra.ext <;> simp [W, base]
  let T : R →ₐ[ℂ] R := aeval (fun j => if j = i then X i ^ 2 else X j)
  have TX (j : Fin n) : T (X j) = if j = i then X i ^ 2 else X j := aeval_X _ _
  let b := T.comp φ.symm.toAlgHom
  have bφ (p : R) : b (φ p) = T p := congrArg T (φ.symm_apply_apply p)
  have bF : b F = X i ^ 2 := by
    change b (φ (X i)) = _
    rw [bφ, TX, if_pos rfl]
  let V := coverEval b.toRingHom (X i) bF.symm
  have vB (p : R) : V (B p) = b p := by
    change b p + b 0 * X i = b p
    simp
  have vW : V W = X i := by
    change b 0 + b 1 * X i = X i
    simp
  let Z (j : Fin n) := if j = i then W else B (φ (X j))
  let K : R →+* Cover F := eval₂Hom (B.comp C) Z
  have KX (j : Fin n) : K (X j) = Z j := by simp [K]
  have KC (a : ℂ) : K (C a) = B (C a) := by simp [K]
  have hKT : K.comp T.toRingHom = B.comp φ.toAlgHom.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change K (T (C a)) = B (φ (C a))
      rw [show T (C a) = C a from T.commutes a, KC, show φ (C a) = C a from φ.commutes a]
    · intro j
      change K (T (X j)) = B (φ (X j))
      rw [TX]
      by_cases hj : j = i
      · subst j
        simpa only [if_pos rfl, map_pow, KX, Z] using W2
      · simp only [if_neg hj, KX, Z]
  have KB (p : R) : K (b p) = B p :=
    (DFunLike.congr_fun hKT (φ.symm p)).trans (congrArg B (φ.apply_symm_apply p))
  have decomp (u : Cover F) : B u.re + B u.im * W = u := by
    change base F u.re + base F u.im * W = u
    apply QuadraticAlgebra.ext <;> simp [base, W]
  have KV (u : Cover F) : K (V u) = u := by
    change K (b u.re + b u.im * X i) = u
    rw [map_add, map_mul, KB, KB, KX, show Z i = W from if_pos rfl, decomp]
  have hVK : V.comp K = RingHom.id R := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change V (K (C a)) = C a
      rw [KC, vB]
      exact b.commutes a
    · intro j
      change V (K (X j)) = X j
      rw [KX]
      by_cases hj : j = i
      · subst j
        simpa only [Z, if_pos rfl] using vW
      · simp only [Z, if_neg hj, vB, bφ, TX]
  exact ⟨RingEquiv.ofBijective V
    ⟨fun u v huv => (KV u).symm.trans ((congrArg K huv).trans (KV v)),
     fun p => ⟨K p, DFunLike.congr_fun hVK p⟩⟩⟩

end Ramification
```

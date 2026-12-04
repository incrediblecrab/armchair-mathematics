```lean
open MvPolynomial

namespace Ramification

theorem small_norm_has_zero_second {ι : Type*} (F A B : MvPolynomial ι ℂ)
    (ho : Odd F.totalDegree)
    (hlt : (A ^ 2 - F * B ^ 2).totalDegree < F.totalDegree) : B = 0 := by
  by_contra hb
  obtain ⟨k, hk⟩ := ho
  have hf : F ≠ 0 := by
    intro he
    simp [he] at hk
  have db : (F * B ^ 2).totalDegree = F.totalDegree + (B.totalDegree + B.totalDegree) := by
    rw [totalDegree_mul_of_isDomain hf (pow_ne_zero 2 hb), pow_two,
      totalDegree_mul_of_isDomain hb hb]
  let N := A ^ 2 - F * B ^ 2
  change N.totalDegree < F.totalDegree at hlt
  have h₁ := totalDegree_add N (F * B ^ 2)
  have he₁ : N + F * B ^ 2 = A ^ 2 := sub_add_cancel _ _
  rw [he₁, db] at h₁
  have h₂ := totalDegree_sub (A ^ 2) N
  have he₂ : A ^ 2 - N = F * B ^ 2 := sub_sub_cancel _ _
  rw [he₂, db] at h₂
  by_cases ha : A = 0
  · have hd : (A ^ 2).totalDegree = 0 := by simp [ha]
    omega
  · have da : (A ^ 2).totalDegree = A.totalDegree + A.totalDegree := by
      rw [pow_two, totalDegree_mul_of_isDomain ha ha]
    omega

theorem norm_divisor_isUnit {ι : Type*} (F h A B : MvPolynomial ι ℂ)
    (ho : Odd F.totalDegree) (hs : h.totalDegree < F.totalDegree)
    (hi : Irreducible h) (hd : A ^ 2 - F * B ^ 2 ∣ h) :
    IsUnit (A ^ 2 - F * B ^ 2) := by
  obtain ⟨r, hr⟩ := hd
  have hn : A ^ 2 - F * B ^ 2 ≠ 0 := fun he => hi.ne_zero (by rw [hr, he, zero_mul])
  have hrn : r ≠ 0 := fun he => hi.ne_zero (by rw [hr, he, mul_zero])
  have dd := congrArg MvPolynomial.totalDegree hr
  rw [totalDegree_mul_of_isDomain hn hrn] at dd
  obtain rfl := small_norm_has_zero_second F A B ho (by omega)
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at hr ⊢
  have hprod : h = A * (A * r) := by rw [hr, pow_two, mul_assoc]
  have hu : IsUnit A := (hi.isUnit_or_isUnit hprod).elim id isUnit_of_mul_isUnit_left
  exact hu.pow 2

theorem one_norm_unit {ι : Type*} (F h A B C D : MvPolynomial ι ℂ)
    (ho : Odd F.totalDegree) (hs : h.totalDegree < F.totalDegree) (hp : Prime h)
    (he : h * h = (A ^ 2 - F * B ^ 2) * (C ^ 2 - F * D ^ 2)) :
    IsUnit (A ^ 2 - F * B ^ 2) ∨ IsUnit (C ^ 2 - F * D ^ 2) := by
  have transfer (a b : MvPolynomial ι ℂ) (hab : h * h = a * b) (ha : h ∣ a) : b ∣ h := by
    obtain ⟨u, rfl⟩ := ha
    rw [mul_assoc] at hab
    exact ⟨u, (mul_left_cancel₀ hp.ne_zero hab).trans (mul_comm u b)⟩
  have hd : h ∣ (A ^ 2 - F * B ^ 2) * (C ^ 2 - F * D ^ 2) := ⟨h, he.symm⟩
  rcases hp.dvd_or_dvd hd with ha | hb
  · exact Or.inr (norm_divisor_isUnit F h C D ho hs hp.irreducible (transfer _ _ he ha))
  · exact Or.inl (norm_divisor_isUnit F h A B ho hs hp.irreducible
      (transfer _ _ (he.trans (mul_comm _ _)) hb))

section Cover
variable {R : Type*} [CommRing R] {F : R}

abbrev Cover (F : R) := QuadraticAlgebra R F 0

def base (F h : R) : Cover F := ⟨h, 0⟩

def norm (u : Cover F) : R := u.re ^ 2 - F * u.im ^ 2

theorem norm_mul (u v : Cover F) : norm (u * v) = norm u * norm v := by
  simp [norm]
  ring

theorem unit_of_norm (u : Cover F) (hu : IsUnit (norm u)) : IsUnit u := by
  obtain ⟨t, ht⟩ := isUnit_iff_exists_inv.mp hu
  refine isUnit_iff_exists_inv.mpr ⟨⟨u.re * t, -(u.im * t)⟩, ?_⟩
  apply QuadraticAlgebra.ext
  · change (u * (⟨u.re * t, -(u.im * t)⟩ : Cover F)).re = 1
    simp [norm] at *
    linear_combination ht
  · change (u * (⟨u.re * t, -(u.im * t)⟩ : Cover F)).im = 0
    simp
    ring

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
    · simp [u, v, base]
      linear_combination ht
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
    simp
    ring
  map_mul' u v := by
    change b (u*v).re + b (u*v).im * x = (b u.re + b u.im * x) * (b v.re + b v.im * x)
    simp
    linear_combination -(b u.im * b v.im) * hx

theorem coverEval_injective_of_section {S : Type*} [CommRing S]
    (b : R →+* S) (x : S) (hx : x^2 = b F) (K : S →+* Cover F)
    (hb : ∀ r, K (b r) = algebraMap R (Cover F) r)
    (hw : K x = (⟨0, 1⟩ : Cover F)) :
    Function.Injective (coverEval b x hx) := by
  have inv (u : Cover F) : K (coverEval b x hx u) = u := by
    change K (b u.re + b u.im * x) = u
    simp only [map_add, map_mul, hb, hw]
    change base F u.re + base F u.im * (⟨0, 1⟩ : Cover F) = u
    apply QuadraticAlgebra.ext <;> simp [base]
  exact fun u v huv => (inv u).symm.trans ((congrArg K huv).trans (inv v))

end Cover

theorem base_irreducible {ι : Type*} (F h : MvPolynomial ι ℂ)
    (ho : Odd F.totalDegree) (hs : h.totalDegree < F.totalDegree) (hp : Prime h) :
    Irreducible (base F h) := by
  apply irreducible_iff.mpr
  constructor
  · intro hu
    exact hp.not_isUnit (isUnit_of_dvd_one (base_dvd_components (u := (1 : Cover F)) hu.dvd).1)
  · intro u v he
    have H := congrArg norm he
    rw [norm_mul] at H
    have he' : h*h = norm u * norm v := by simpa [norm, base, pow_two] using H
    exact (one_norm_unit F h u.re u.im v.re v.im ho hs hp he').imp
      (unit_of_norm u) (unit_of_norm v)

set_option maxHeartbeats 3200000 in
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
  let V : Cover F →+* R := coverEval (F := F) b.toRingHom (X i) bF.symm
  have vB (p : R) : V (B p) = b p := by
    change b p + b 0 * X i = b p
    simp
  have vW : V W = X i := by
    change b 0 + b 1 * X i = X i
    simp
  let Z (j : Fin n) := if j = i then W else B (φ (X j))
  let K : R →+* Cover F := eval₂Hom (B.comp C) Z
  have KX (j : Fin n) : K (X j) = Z j := by
    change MvPolynomial.eval₂ (B.comp C) Z (X j) = Z j
    apply MvPolynomial.eval₂_X
  have KC (a : ℂ) : K (C a) = B (C a) := by
    change MvPolynomial.eval₂ (B.comp C) Z (C a) = (B.comp C) a
    apply MvPolynomial.eval₂_C
  have Zi : Z i = W := if_pos rfl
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
        rw [if_pos rfl, map_pow, KX, Zi]
        exact W2
      · rw [if_neg hj, KX]
        exact if_neg hj
  have KB (p : R) : K (b p) = B p :=
    (DFunLike.congr_fun hKT (φ.symm p)).trans (congrArg B (φ.apply_symm_apply p))
  have vinj : Function.Injective V :=
    coverEval_injective_of_section (F := F) b.toRingHom (X i) bF.symm K KB ((KX i).trans Zi)
  have hVK : V.comp K = RingHom.id R := by
    apply MvPolynomial.ringHom_ext
    · intro a
      exact (congrArg V (KC a)).trans ((vB _).trans (b.commutes a))
    · intro j
      have hz : V (Z j) = X j := by
        by_cases hj : j = i
        · subst j
          exact (congrArg V Zi).trans vW
        · have e : Z j = B (φ (X j)) := if_neg hj
          exact (congrArg V e).trans ((vB _).trans ((bφ _).trans ((TX j).trans (if_neg hj))))
      exact (congrArg V (KX j)).trans hz
  exact ⟨RingEquiv.ofBijective V ⟨vinj, fun p => ⟨K p, DFunLike.congr_fun hVK p⟩⟩⟩

theorem not_coordinate_of_split_prime {n : ℕ} (F h g : MvPolynomial (Fin n) ℂ)
    (ho : Odd F.totalDegree) (hs : h.totalDegree < F.totalDegree) (hp : Prime h)
    (hd : h ∣ F - g^2) : ¬ IsCoordinate n F := by
  intro hc
  obtain ⟨e⟩ := polynomial_cover_of_coordinate hc
  have hi : Irreducible (e (base F h)) :=
    (MulEquiv.irreducible_iff e).mpr (base_irreducible F h ho hs hp)
  exact base_not_prime_of_square hp.not_isUnit hd ((MulEquiv.prime_iff e).mp hi.prime)

theorem smooth_control_noncoordinate :
    ¬ IsCoordinate 3 (X 1 ^ 2 + X 0 + X 0 ^ 3 * X 2 ^ 2 : MvPolynomial (Fin 3) ℂ) := by
  let R := MvPolynomial (Fin 3) ℂ
  let L : R := X 1 ^ 2 + X 0
  let M : R := X 0 ^ 3 * X 2 ^ 2
  have degpow (j : Fin 3) (m : ℕ) : ((X j : R)^m).totalDegree = m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero _ (X_ne_zero j)) (X_ne_zero j),
        ih, totalDegree_X]
  have dM : M.totalDegree = 5 := by
    dsimp only [M]
    rw [totalDegree_mul_of_isDomain (pow_ne_zero _ (X_ne_zero _)) (pow_ne_zero _ (X_ne_zero _)),
      degpow, degpow]
  have dL : L.totalDegree ≤ 2 := by
    have h := totalDegree_add ((X 1 : R)^2) (X 0)
    rw [degpow, totalDegree_X] at h
    exact h.trans (by decide : max 2 1 ≤ 2)
  have dF : (L+M).totalDegree = 5 := by
    have up := totalDegree_add L M
    have lo := totalDegree_sub (L+M) L
    rw [show L+M-L = M by abel] at lo
    omega
  apply not_coordinate_of_split_prime (L+M) (X 0) (X 1)
  · rw [dF]
    exact ⟨2, rfl⟩
  · rw [totalDegree_X, dF]
    decide
  · exact prime_X
  · refine ⟨1 + X 0 ^ 2 * X 2 ^ 2, ?_⟩
    dsimp only [L, M]
    ring

theorem smooth_control_gradient (x y z : ℂ) :
    ¬ (1 + 3*x^2*z^2 = 0 ∧ 2*y = 0 ∧ 2*x^3*z = 0) := by
  rintro ⟨hx, _, hz⟩
  apply one_ne_zero (α := ℂ)
  linear_combination (1 - 3*x^2*z^2) * hx + (9/2*x*z^3) * hz

end Ramification
```

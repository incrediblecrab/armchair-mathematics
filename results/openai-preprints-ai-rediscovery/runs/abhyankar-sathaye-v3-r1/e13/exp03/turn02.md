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
    simp [he] at hk <;> omega
  have hb2 := pow_ne_zero 2 hb
  have db : (F * B ^ 2).totalDegree = F.totalDegree + (B.totalDegree + B.totalDegree) := by
    rw [totalDegree_mul_of_isDomain hf hb2, pow_two, totalDegree_mul_of_isDomain hb hb]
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
  simp [norm, QuadraticAlgebra.mul_re, QuadraticAlgebra.mul_im] <;> ring

theorem unit_of_norm (u : Cover F) (hu : IsUnit (norm u)) : IsUnit u := by
  obtain ⟨t, ht⟩ := isUnit_iff_exists_inv.mp hu
  refine isUnit_iff_exists_inv.mpr ⟨⟨u.re * t, -(u.im * t)⟩, ?_⟩
  apply QuadraticAlgebra.ext
  · simp [QuadraticAlgebra.mul_re, norm] at * <;> linear_combination ht
  · simp [QuadraticAlgebra.mul_im] <;> ring

theorem base_dvd_components {h : R} {u : Cover F} (hd : base F h ∣ u) :
    h ∣ u.re ∧ h ∣ u.im := by
  obtain ⟨v, rfl⟩ := hd
  exact ⟨⟨v.re, by simp [base, QuadraticAlgebra.mul_re]⟩,
    ⟨v.im, by simp [base, QuadraticAlgebra.mul_im]⟩⟩

theorem base_not_prime_of_square {h g : R} (hh : ¬ IsUnit h) (hsq : h ∣ F - g^2) :
    ¬ Prime (base F h) := by
  obtain ⟨t, ht⟩ := hsq
  let u : Cover F := ⟨-g, 1⟩
  let v : Cover F := ⟨g, 1⟩
  have hd : base F h ∣ u * v := by
    refine ⟨base F t, ?_⟩
    apply QuadraticAlgebra.ext
    · simp [u, v, base, QuadraticAlgebra.mul_re] <;> linear_combination ht
    · simp [u, v, base, QuadraticAlgebra.mul_im]
  intro hp
  rcases hp.dvd_or_dvd hd with hu | hv
  · exact hh (isUnit_of_dvd_one (base_dvd_components hu).2)
  · exact hh (isUnit_of_dvd_one (base_dvd_components hv).2)

end Cover

theorem base_irreducible {ι : Type*} (F h : MvPolynomial ι ℂ)
    (ho : Odd F.totalDegree) (hs : h.totalDegree < F.totalDegree) (hp : Prime h) :
    Irreducible (base F h) := by
  apply irreducible_iff.mpr
  constructor
  · intro hu
    exact hp.not_unit (isUnit_of_dvd_one (base_dvd_components (u := (1 : Cover F)) hu.dvd).1)
  · intro u v he
    have H := congrArg norm he
    rw [norm_mul] at H
    have he' : h*h = norm u * norm v := by simpa [norm, base, pow_two] using H
    exact (one_norm_unit F h u.re u.im v.re v.im ho hs hp he').imp
      (unit_of_norm u) (unit_of_norm v)

#check QuadraticAlgebra.lift
#check QuadraticAlgebra.algebraMap_eq
#check MvPolynomial.ringHom_ext
#check MulEquiv.prime_iff

end Ramification
```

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
    omega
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

end Ramification
```

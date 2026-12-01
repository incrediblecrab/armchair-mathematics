```lean
import Mathlib

noncomputable section

namespace CFH17

open Polynomial

private abbrev a : ℤ := 1367432169863264385040621589
private abbrev b : ℤ := 677031173160167651396287043
private abbrev c : ℤ := 85823997163784007690567699

def certifiedQuartic : Polynomial ℤ :=
  C a * (1 + X)^4 + C b * X * (1 + X)^2 + C c * X^2

private def form {R : Type*} [CommRing R] (u v w x : R) : R :=
  u * (1 + x)^4 + v * x * (1 + x)^2 + w * x^2

private theorem form_ne_zero (u v w x : ℝ)
    (hu : u ≠ 0) (hd : 0 < 4*u*w - v^2) :
    form u v w x ≠ 0 := by
  by_cases hx : x = 0
  · simpa [form, hx] using hu
  · have hpos := add_pos_of_nonneg_of_pos
        (sq_nonneg (2*u*(1+x)^2 + v*x))
        (mul_pos hd (sq_pos_of_ne_zero hx))
    have hid :
        (2*u*(1+x)^2 + v*x)^2 + (4*u*w - v^2)*x^2 =
          4*u*form u v w x := by
      unfold form
      ring
    intro h
    rw [hid, h, mul_zero] at hpos
    exact (lt_irrefl _ hpos)

private abbrev Q : Polynomial ℂ := certifiedQuartic.map (Int.castRingHom ℂ)

private theorem eval_Q (x : ℂ) : Q.eval x = form (a : ℂ) b c x := by
  simp [Q, certifiedQuartic, form, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow]

theorem nonreal_root_of_certified_expansion (p : Polynomial ℤ)
    (hp : p = certifiedQuartic) :
    ∃ z : ℂ, z.im ≠ 0 ∧ (p.map (Int.castRingHom ℂ)).IsRoot z := by
  subst p
  have hdeg : Q.natDegree ≠ 0 := by
    intro h
    have he : Q = C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h
    have hconst : Q.eval 0 = Q.eval (-1) := by rw [he] <;> simp
    rw [eval_Q, eval_Q] at hconst
    norm_num [form, a, b, c] at hconst
  obtain ⟨z, hz⟩ : ∃ z : ℂ, Q.IsRoot z := IsAlgClosed.exists_root Q hdeg
  refine ⟨z, ?_, hz⟩
  intro hi
  have he : (z.re : ℂ) = z := by
    apply Complex.ext <;> simp [hi]
  apply form_ne_zero (a : ℝ) b c z.re (by norm_num [a]) (by norm_num [a, b, c])
  apply Complex.ofReal_injective
  calc
    _ = form (a : ℂ) b c (z.re : ℂ) := by push_cast [form] <;> rfl
    _ = Q.eval z := by rw [← eval_Q, he]
    _ = 0 := hz
    _ = _ := by simp

end CFH17

#print axioms CFH17.nonreal_root_of_certified_expansion
```

This proves the nonreal-root step from the certified quartic expansion, **not** `caiolo_ferroni_hoster_7_3_false`: the supplied Lean sources cut off inside `s4-flags-a1.lean`, before both `s6-roots-a5.lean` and the `s6-definition` file needed for the requested merge.

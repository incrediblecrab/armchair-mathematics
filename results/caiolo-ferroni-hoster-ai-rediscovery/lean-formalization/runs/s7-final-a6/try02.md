```lean
import Mathlib

open Polynomial

namespace CFHCertificate

def gammaExpansion (a b c : ℤ) : Polynomial ℤ :=
  C a * (1 + X)^4 + C b * X * (1 + X)^2 + C c * X^2

private def realValue (a b c : ℤ) (x : ℝ) : ℝ :=
  (a : ℝ) * (1 + x)^4 + (b : ℝ) * x * (1 + x)^2 + (c : ℝ) * x^2

theorem nonreal_root_of_gamma_expansion (p : Polynomial ℤ) {a b c : ℤ}
    (hp : p = gammaExpansion a b c) (hd : b^2 - 4*a*c < 0) :
    ∃ z : ℂ, z.im ≠ 0 ∧ (p.map (Int.castRingHom ℂ)).IsRoot z := by
  subst p
  let P := (gammaExpansion a b c).map (Int.castRingHom ℂ)
  have disc : (b : ℝ)^2 - 4*(a : ℝ)*c < 0 := by exact_mod_cast hd
  have ev (x : ℝ) : P.eval (x : ℂ) = (realValue a b c x : ℂ) := by
    simp [P, gammaExpansion, realValue, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow]
  have noReal (x : ℝ) : realValue a b c x ≠ 0 := by
    by_cases hx : x = 0
    · have ha : (a : ℝ) ≠ 0 := by
        intro h
        rw [h] at disc
        nlinarith only [disc, sq_nonneg (b : ℝ)]
      simpa [realValue, hx] using ha
    · intro h
      have pos : 0 < (4*(a : ℝ)*c - (b : ℝ)^2)*x^2 :=
        mul_pos (by linarith only [disc]) (sq_pos_of_ne_zero hx)
      have identity :
          (2*(a : ℝ)*(1+x)^2 + (b : ℝ)*x)^2 +
            (4*(a : ℝ)*c - (b : ℝ)^2)*x^2 = 4*(a : ℝ)*realValue a b c x := by
        unfold realValue
        ring
      rw [h, mul_zero] at identity
      linarith only [identity, pos, sq_nonneg (2*(a : ℝ)*(1+x)^2 + (b : ℝ)*x)]
  have nonconstant : P.natDegree ≠ 0 := by
    intro h
    have eqAt (t : ℝ) : realValue a b c t = realValue a b c 0 := by
      apply Complex.ofReal_injective
      rw [← ev t, ← ev 0, Polynomial.eq_C_of_natDegree_eq_zero h] <;> simp
    have hm := eqAt (-1)
    have h₁ := eqAt 1
    norm_num [realValue] at hm h₁
    have hc : (c : ℝ) = a := by linarith only [hm]
    have hb : (b : ℝ) = -4*(a : ℝ) := by linarith only [hm, h₁]
    rw [hb, hc] at disc
    nlinarith only [disc, sq_nonneg (a : ℝ)]
  obtain ⟨z, hz⟩ : ∃ z : ℂ, P.IsRoot z := IsAlgClosed.exists_root P nonconstant
  refine ⟨z, ?_, hz⟩
  intro him
  have he : (z.re : ℂ) = z := by
    apply Complex.ext <;> simp [him]
  apply noReal z.re
  apply Complex.ofReal_injective
  rw [← ev, he, Complex.ofReal_zero]
  exact hz

theorem q17_quartic_has_nonreal_root :
    ∃ z : ℂ, z.im ≠ 0 ∧
      ((gammaExpansion 1367432169863264385040621589
          677031173160167651396287043 85823997163784007690567699).map
        (Int.castRingHom ℂ)).IsRoot z := by
  apply nonreal_root_of_gamma_expansion _ rfl
  decide +kernel

end CFHCertificate

#print axioms CFHCertificate.nonreal_root_of_gamma_expansion
#print axioms CFHCertificate.q17_quartic_has_nonreal_root
```

**Partial:** This proves the certified quartic has a nonreal root, not the requested matroid theorem: the supplied Lean sources cut off inside `s4-flags-a1.lean`, before both `s6-roots-a5.lean` and the `s6-definition` file needed for the join.

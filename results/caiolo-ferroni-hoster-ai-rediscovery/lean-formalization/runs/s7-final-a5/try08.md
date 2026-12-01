```lean
import Mathlib

noncomputable section

open Polynomial

namespace CFHRootCertificate

def quartic (R : Type*) [CommRing R] (a b c : ℤ) : Polynomial R :=
  C (a : R) * (1 + X) ^ 4 +
  C (b : R) * X * (1 + X) ^ 2 +
  C (c : R) * X ^ 2

private def value {R : Type*} [CommRing R] (a b c : ℤ) (x : R) : R :=
  (a : R) * (1 + x) ^ 4 + (b : R) * x * (1 + x) ^ 2 + (c : R) * x ^ 2

private theorem eval_quartic {R : Type*} [CommRing R] (a b c : ℤ) (x : R) :
    (quartic R a b c).eval x = value a b c x := by
  simp [quartic, value, eval_add, eval_mul, eval_pow]

private theorem no_real_zero (a b c : ℤ) (hd : b ^ 2 - 4 * a * c < 0) (x : ℝ) :
    value a b c x ≠ 0 := by
  have ha : a ≠ 0 := by
    rintro rfl
    simp only [mul_zero, zero_mul, sub_zero] at hd
    exact (not_lt_of_ge (sq_nonneg b)) hd
  by_cases hx : x = 0
  · subst x
    simpa [value] using (show (a : ℝ) ≠ 0 by exact_mod_cast ha)
  have hpos : 0 < 4 * (a : ℝ) * c - (b : ℝ) ^ 2 := by
    exact_mod_cast (sub_pos.mpr (sub_neg.mp hd))
  intro hz
  have hs :
      (2 * (a : ℝ) * (1 + x) ^ 2 + b * x) ^ 2 +
        (4 * (a : ℝ) * c - (b : ℝ) ^ 2) * x ^ 2 = 0 := calc
    _ = 4 * (a : ℝ) * value a b c x := by unfold value; ring
    _ = 0 := by rw [hz, mul_zero]
  have hx2 : 0 < x ^ 2 := by positivity
  exact (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hpos hx2))) hs

theorem nonreal_root_of_negative_gamma_discriminant
    (a b c : ℤ) (hd : b ^ 2 - 4 * a * c < 0) :
    ∃ z : ℂ, z.im ≠ 0 ∧
      (quartic ℤ a b c).eval₂ (Int.castRingHom ℂ) z = 0 := by
  let p := quartic ℂ a b c
  have ev (z : ℂ) : p.eval z = value a b c z := eval_quartic a b c z
  have hn : p.natDegree ≠ 0 := by
    intro h
    have same (x y : ℂ) : p.eval x = p.eval y := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero h] <;> simp
    have hm : (c : ℂ) = a := calc
      _ = p.eval (-1) := by simp only [ev, value]; ring
      _ = p.eval 0 := same _ _
      _ = _ := by simp only [ev, value]; ring
    have h1 : (a : ℂ) * 16 + (b : ℂ) * 4 + c = a := calc
      _ = p.eval 1 := by simp only [ev, value]; ring
      _ = p.eval 0 := same _ _
      _ = _ := by simp only [ev, value]; ring
    have hc : c = a := by exact_mod_cast hm
    have he : a * 16 + b * 4 + c = a := by exact_mod_cast h1
    have hb : b = -(4 * a) := by omega
    rw [hb, hc] at hd
    nlinarith [sq_nonneg a]
  have hdeg : p.degree ≠ 0 := by
    intro h
    apply hn
    first
    | exact Polynomial.natDegree_eq_zero_of_degree_le_zero h.le
    | simpa [Polynomial.natDegree, h]
  obtain ⟨z, hz⟩ : ∃ z : ℂ, p.IsRoot z := by
    first
    | exact IsAlgClosed.exists_root p hdeg
    | exact IsAlgClosed.exists_root p hn
    | apply IsAlgClosed.exists_root <;> first | assumption | exact?
  have hv : value a b c z = 0 := (ev z).symm.trans hz
  refine ⟨z, ?_, ?_⟩
  · intro him
    have he : (z.re : ℂ) = z := by
      apply Complex.ext <;> simp [him]
    have hc : ((value a b c z.re : ℝ) : ℂ) = value a b c (z.re : ℂ) := by
      unfold value
      push_cast <;> rfl
    have hr : ((value a b c z.re : ℝ) : ℂ) = 0 := by
      rw [hc, he]
      exact hv
    exact no_real_zero a b c hd z.re (by exact_mod_cast hr)
  · simpa [quartic, value, eval₂_add, eval₂_mul, eval₂_pow] using hv

theorem q17_certificate_has_nonreal_root :
    ∃ z : ℂ, z.im ≠ 0 ∧
      (quartic ℤ 1367432169863264385040621589 677031173160167651396287043
        85823997163784007690567699).eval₂ (Int.castRingHom ℂ) z = 0 := by
  apply nonreal_root_of_negative_gamma_discriminant
  decide +kernel

end CFHRootCertificate

#print axioms CFHRootCertificate.nonreal_root_of_negative_gamma_discriminant
#print axioms CFHRootCertificate.q17_certificate_has_nonreal_root
```

This proves a nonreal root for the \(q=17\) certificate quartic, not `caiolo_ferroni_hoster_7_3_false`: the supplied stage text cuts off in `s4-flags-a1`, before both `s6-roots-a5` and `s6-definition`, and the compiled bridge assumes rather than constructs the Mathlib matroid witness.

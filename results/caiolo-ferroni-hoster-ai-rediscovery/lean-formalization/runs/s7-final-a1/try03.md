```lean
import Mathlib

noncomputable section

namespace CFH17

open Polynomial
open scoped BigOperators Classical

abbrev Pol := Polynomial ℤ
abbrev Row (P : Type*) := P → Pol

structure Ranking (P : Type*) [PartialOrder P] [OrderBot P] where
  rk : P → ℕ
  bot_eq : rk ⊥ = 0
  strict : StrictMono rk

section Incidence

variable {P : Type*} [PartialOrder P] [BoundedOrder P] [Fintype P]

private def below (t : P) : Finset P := Finset.univ.filter (· < t)

omit [BoundedOrder P] in
private theorem mem_below {s t : P} : s ∈ below t ↔ s < t := by
  simp [below]

private def seed (t : P) : Pol := if t = ⊥ then 1 else 0

/-- Right convolution by the incidence function with diagonal one and
strict-interval entry `w (rk t - rk s)`. -/
def act (r : Ranking P) (w : ℕ → Pol) (v : Row P) (t : P) : Pol :=
  v t + ∑ s ∈ below t, w (r.rk t - r.rk s) * v s

def solve (r : Ranking P) (w : ℕ → Pol) (b : Row P) (t : P) : Pol :=
  b t - ∑ s : P, if _h : s < t then
    w (r.rk t - r.rk s) * solve r w b s else 0
termination_by r.rk t
decreasing_by apply r.strict; assumption

private theorem solve_entry (r : Ranking P) (w : ℕ → Pol) (b : Row P) (t : P) :
    solve r w b t =
      b t - ∑ s ∈ below t, w (r.rk t - r.rk s) * solve r w b s := by
  rw [solve]
  simp [below, Finset.sum_filter]

private theorem solve_act (r : Ranking P) (w : ℕ → Pol) (v : Row P) :
    solve r w (act r w v) = v := by
  suffices h : ∀ n : ℕ, ∀ t : P, r.rk t = n →
      solve r w (act r w v) t = v t by
    funext t
    exact h _ t rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t ht
    have hs :
        (∑ s ∈ below t, w (r.rk t - r.rk s) * solve r w (act r w v) s) =
        ∑ s ∈ below t, w (r.rk t - r.rk s) * v s := by
      apply Finset.sum_congr rfl
      intro s hs
      have hlt := r.strict (mem_below.mp hs)
      rw [ih (r.rk s) (by omega) s rfl]
    rw [solve_entry, hs]
    unfold act
    abel

private def tri (r : Ranking P) (w : ℕ → Pol) : Row P ≃ Row P where
  toFun := act r w
  invFun := solve r w
  left_inv := solve_act r w
  right_inv := by
    intro b
    funext t
    change solve r w b t + _ = b t
    rw [solve_entry]
    abel

def D (d : ℕ) : Pol := (-X) ^ d
private def signWeight (d : ℕ) : Pol := (-1) ^ d

/-- Right action of `(χ.rev).sgn = Z(-X)⁻¹ Z(-1)`. -/
def signedReverseChi (r : Ranking P) : Row P ≃ Row P :=
  (tri r D).symm.trans (tri r signWeight)

private def quotient (p : Pol) : Pol :=
  Function.invFun (fun q : Pol => (1 - X) * q) p

private theorem quotient_mul (q : Pol) : quotient ((1 - X) * q) = q := by
  have hn : (1 - X : Pol) ≠ 0 := by
    intro h
    have he := congrArg (fun p : Pol => p.eval 0) h
    simpa using he
  exact Function.leftInverse_invFun
    (show Function.Injective (fun p : Pol => (1 - X) * p) from
      fun _ _ h => mul_left_cancel₀ hn h) q

/-- Right action of the negative reduced kernel. The subtraction of `Xδ`
gives diagonal one after division by `1-X`. -/
def minusReduced (r : Ranking P) (v : Row P) (t : P) : Pol :=
  quotient (signedReverseChi r v t - X * v t)

/-- Bottom-to-top entry of the inverse of the negative reduced kernel. -/
def paperDualChow (r : Ranking P) : Pol :=
  Function.invFun (minusReduced r) seed ⊤

def G : ℕ → Pol
  | 0 => 1
  | n + 1 => D (n + 1) - G n

private theorem G_reduce (n : ℕ) :
    (1 - X) * G n = signWeight n - X * D n := by
  induction n with
  | zero => simp [G, signWeight, D]
  | succ n ih =>
    change (1 - X) * (D (n + 1) - G n) = _
    rw [mul_sub, ih]
    simp only [D, signWeight, pow_succ]
    ring

private def reducedEquiv (r : Ranking P) : Row P ≃ Row P :=
  (tri r D).symm.trans (tri r G)

private theorem reduced_identity (r : Ranking P) (b : Row P) (t : P) :
    (1 - X) * reducedEquiv r b t = signedReverseChi r b t - X * b t := by
  let v := solve r D b
  have hd : act r D v = b := (tri r D).apply_symm_apply b
  change (1 - X) * act r G v t = act r signWeight v t - X * b t
  calc
    _ = act r signWeight v t - X * act r D v t := by
      simp only [act, mul_add, Finset.mul_sum, ← mul_assoc, G_reduce]
      simp only [sub_mul, one_mul, Finset.sum_sub_distrib]
      abel
    _ = _ := by rw [hd]

theorem paper_eq_recursion (r : Ranking P) :
    paperDualChow r = act r D (solve r G seed) ⊤ := by
  have he : minusReduced r = ⇑(reducedEquiv r) := by
    funext b t
    rw [minusReduced, ← reduced_identity, quotient_mul]
  have h := Function.leftInverse_invFun (reducedEquiv r).injective
    ((reducedEquiv r).symm seed)
  rw [Equiv.apply_symm_apply] at h
  unfold paperDualChow
  rw [he]
  exact congrFun h ⊤

end Incidence

private abbrev a : ℤ := 1367432169863264385040621589
private abbrev b : ℤ := 677031173160167651396287043
private abbrev c : ℤ := 85823997163784007690567699

def certifiedQuartic : Pol :=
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
    exact lt_irrefl _ hpos

private abbrev Q : Polynomial ℂ := certifiedQuartic.map (Int.castRingHom ℂ)

private theorem eval_Q (x : ℂ) : Q.eval x = form (a : ℂ) b c x := by
  simp [Q, certifiedQuartic, form, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow]

theorem nonreal_root_of_certified_expansion (p : Pol) (hp : p = certifiedQuartic) :
    ∃ z : ℂ, z.im ≠ 0 ∧ (p.map (Int.castRingHom ℂ)).IsRoot z := by
  subst p
  have hdeg : Q.degree ≠ 0 := by
    intro h
    have hn : Q.natDegree = 0 := by simp [Polynomial.natDegree, h]
    have he : Q = C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hn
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

theorem paper_nonreal_of_recursive_value
    {P : Type*} [PartialOrder P] [BoundedOrder P] [Fintype P] (r : Ranking P)
    (h : act r D (solve r G seed) ⊤ = certifiedQuartic) :
    ∃ z : ℂ, z.im ≠ 0 ∧ ((paperDualChow r).map (Int.castRingHom ℂ)).IsRoot z :=
  nonreal_root_of_certified_expansion _ ((paper_eq_recursion r).trans h)

end CFH17

#print axioms CFH17.paper_eq_recursion
#print axioms CFH17.nonreal_root_of_certified_expansion
#print axioms CFH17.paper_nonreal_of_recursive_value
```

This transfers the certified quartic’s nonreal root to the incidence-defined polynomial **conditional on the recursive value**; it does not establish `caiolo_ferroni_hoster_7_3_false`, because the supplied stage listing ends midway through `s4-flags-a1.lean`, before both `s6-roots-a5.lean` and the `s6-definition` files.

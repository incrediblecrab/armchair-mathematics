```lean
import Mathlib

/- The supplied stage files stop before s6. This file establishes the
   incidence-inverse and nonreal-root parts independently of the missing
   Mathlib matroid witness. -/

noncomputable section

open Polynomial
open scoped BigOperators

namespace CFHAssembly

abbrev A := Polynomial ℤ
local notation "X₀" => (Polynomial.X : A)

section Incidence

open scoped Classical

structure Ranking (P : Type*) [PartialOrder P] [OrderBot P] where
  rk : P → ℕ
  bot_eq : rk ⊥ = 0
  strict : StrictMono rk

variable {P : Type*} [PartialOrder P] [BoundedOrder P] [Fintype P]

private def below (t : P) : Finset P := Finset.univ.filter (· < t)

omit [BoundedOrder P] in
private theorem mem_below {p t : P} : p ∈ below t ↔ p < t := by
  simp [below]

def deltaBot (t : P) : A := if t = ⊥ then 1 else 0

/-- Right convolution by an incidence function with diagonal one and
strict entries depending only on the rank difference. -/
def act (r : Ranking P) (w : ℕ → A) (v : P → A) (t : P) : A :=
  v t + ∑ p ∈ below t, w (r.rk t - r.rk p) * v p

def solve (r : Ranking P) (w : ℕ → A) (b : P → A) (t : P) : A :=
  b t - ∑ p : P, if _h : p < t then
    w (r.rk t - r.rk p) * solve r w b p else 0
termination_by r.rk t
decreasing_by apply r.strict; assumption

private theorem solve_entry (r : Ranking P) (w : ℕ → A) (b : P → A) (t : P) :
    solve r w b t =
      b t - ∑ p ∈ below t, w (r.rk t - r.rk p) * solve r w b p := by
  rw [solve]
  simp [below, Finset.sum_filter]

private theorem solve_act (r : Ranking P) (w : ℕ → A) (v : P → A) :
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
        (∑ p ∈ below t, w (r.rk t - r.rk p) * solve r w (act r w v) p) =
        ∑ p ∈ below t, w (r.rk t - r.rk p) * v p := by
      apply Finset.sum_congr rfl
      intro p hp
      have hlt := r.strict (mem_below.mp hp)
      rw [ih (r.rk p) (by omega) p rfl]
    rw [solve_entry, hs]
    unfold act
    abel

def tri (r : Ranking P) (w : ℕ → A) : (P → A) ≃ (P → A) where
  toFun := act r w
  invFun := solve r w
  left_inv := solve_act r w
  right_inv := by
    intro b
    funext t
    change solve r w b t + _ = b t
    rw [solve_entry]
    abel

def signWeight (d : ℕ) : A := (-1) ^ d
def revWeight (d : ℕ) : A := (-X₀) ^ d

/-- Since `χ = ζ⁻¹ ζ.rev`, its signed reverse acts on rows by
first undoing `ζ(-X)` and then applying `ζ(-1)`. -/
def signedReverseChi (r : Ranking P) : (P → A) ≃ (P → A) :=
  (tri r revWeight).symm.trans (tri r signWeight)

private def quotientOneSubX (p : A) : A :=
  Function.invFun (fun q : A => (1 - X₀) * q) p

private theorem quotient_mul (q : A) : quotientOneSubX ((1 - X₀) * q) = q := by
  have hn : (1 - X₀) ≠ 0 := by
    intro h
    have he := congrArg (fun p : A => p.eval 0) h
    simpa using he
  exact Function.leftInverse_invFun
    (show Function.Injective (fun p : A => (1 - X₀) * p) from
      fun _ _ h => mul_left_cancel₀ hn h) q

/-- Right multiplication by the negative reduced kernel:
the diagonal is one and the strict entries are divided by `1-X`. -/
def negReduced (r : Ranking P) (b : P → A) (t : P) : A :=
  quotientOneSubX (signedReverseChi r b t - X₀ * b t)

/-- The bottom-to-top entry of the inverse of the negative reduced kernel. -/
def paperDualChow (r : Ranking P) : A :=
  Function.invFun (negReduced r) deltaBot ⊤

def geomWeight : ℕ → A
  | 0 => 1
  | n + 1 => revWeight (n + 1) - geomWeight n

private theorem geom_reduce (n : ℕ) :
    (1 - X₀) * geomWeight n = signWeight n - X₀ * revWeight n := by
  induction n with
  | zero => simp [geomWeight, signWeight, revWeight]
  | succ n ih =>
    change (1 - X₀) * (revWeight (n + 1) - geomWeight n) = _
    rw [mul_sub, ih]
    simp only [revWeight, signWeight, pow_succ]
    ring

private def factors (r : Ranking P) : (P → A) ≃ (P → A) :=
  (tri r revWeight).symm.trans (tri r geomWeight)

private theorem reduction_identity (r : Ranking P) (b : P → A) (t : P) :
    (1 - X₀) * factors r b t = signedReverseChi r b t - X₀ * b t := by
  let v := solve r revWeight b
  have hd : act r revWeight v = b := (tri r revWeight).apply_symm_apply b
  change (1 - X₀) * act r geomWeight v t = act r signWeight v t - X₀ * b t
  calc
    _ = act r signWeight v t - X₀ * act r revWeight v t := by
      simp only [act, mul_add, Finset.mul_sum, ← mul_assoc, geom_reduce]
      simp only [sub_mul, one_mul, Finset.sum_sub_distrib]
      abel
    _ = _ := by rw [hd]

private theorem negReduced_eq (r : Ranking P) : negReduced r = ⇑(factors r) := by
  funext b t
  change quotientOneSubX (signedReverseChi r b t - X₀ * b t) = factors r b t
  rw [← reduction_identity, quotient_mul]

theorem negReduced_bijective (r : Ranking P) : Function.Bijective (negReduced r) := by
  rw [negReduced_eq]
  exact (factors r).bijective

theorem paperDualChow_eq_recursive (r : Ranking P) :
    paperDualChow r = act r revWeight (solve r geomWeight deltaBot) ⊤ := by
  have h := Function.leftInverse_invFun (factors r).injective
    ((factors r).symm deltaBot)
  rw [(factors r).apply_symm_apply] at h
  unfold paperDualChow
  rw [negReduced_eq]
  exact congrFun h ⊤

end Incidence

def gammaExpansion (a b c : ℤ) : A :=
  C a * (1 + X₀)^4 + C b * X₀ * (1 + X₀)^2 + C c * X₀^2

private def realValue (a b c : ℤ) (x : ℝ) : ℝ :=
  (a : ℝ) * (1 + x)^4 + (b : ℝ) * x * (1 + x)^2 + (c : ℝ) * x^2

theorem nonreal_root_of_gamma_expansion (p : A) {a b c : ℤ}
    (hp : p = gammaExpansion a b c) (hd : b^2 - 4*a*c < 0) :
    ∃ z : ℂ, z.im ≠ 0 ∧ (p.map (Int.castRingHom ℂ)).IsRoot z := by
  subst p
  let Q := (gammaExpansion a b c).map (Int.castRingHom ℂ)
  have disc : (b : ℝ)^2 - 4*(a : ℝ)*c < 0 := by exact_mod_cast hd
  have ev (x : ℝ) : Q.eval (x : ℂ) = (realValue a b c x : ℂ) := by
    simp [Q, gammaExpansion, realValue, Polynomial.map_add, Polynomial.map_mul,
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
  have nonconstant : Q.degree ≠ 0 := by
    intro h
    have hn : Q.natDegree = 0 := by simp [Polynomial.natDegree, h]
    have eqAt (t : ℝ) : realValue a b c t = realValue a b c 0 := by
      apply Complex.ofReal_injective
      rw [← ev t, ← ev 0, Polynomial.eq_C_of_natDegree_eq_zero hn] <;> simp
    have hm := eqAt (-1)
    have h₁ := eqAt 1
    norm_num [realValue] at hm h₁
    have hc : (c : ℝ) = a := by exact_mod_cast hm
    have hb : (b : ℝ) = -4*(a : ℝ) := by linarith only [hc, h₁]
    rw [hb, hc] at disc
    nlinarith only [disc, sq_nonneg (a : ℝ)]
  obtain ⟨z, hz⟩ : ∃ z : ℂ, Q.IsRoot z := IsAlgClosed.exists_root Q nonconstant
  refine ⟨z, ?_, hz⟩
  intro him
  have he : (z.re : ℂ) = z := by
    apply Complex.ext <;> simp [him]
  apply noReal z.re
  apply Complex.ofReal_injective
  rw [← ev, he, Complex.ofReal_zero]
  exact hz

theorem paper_root_of_q17_calculation
    {P : Type*} [PartialOrder P] [BoundedOrder P] [Fintype P] (r : Ranking P)
    (h : act r revWeight (solve r geomWeight deltaBot) ⊤ =
      gammaExpansion 1367432169863264385040621589
        677031173160167651396287043 85823997163784007690567699) :
    ∃ z : ℂ, z.im ≠ 0 ∧ ((paperDualChow r).map (Int.castRingHom ℂ)).IsRoot z := by
  apply nonreal_root_of_gamma_expansion _ ((paperDualChow_eq_recursive r).trans h)
  decide +kernel

end CFHAssembly
end

#print axioms CFHAssembly.negReduced_bijective
#print axioms CFHAssembly.paperDualChow_eq_recursive
#print axioms CFHAssembly.nonreal_root_of_gamma_expansion
#print axioms CFHAssembly.paper_root_of_q17_calculation
```

This proves the incidence-inverse root transfer given the quartic calculation, not `caiolo_ferroni_hoster_7_3_false`: the supplied stage text cuts off inside `s4-flags-a1.lean` and includes neither `s6-roots-a5.lean` nor an `s6-definition` file.

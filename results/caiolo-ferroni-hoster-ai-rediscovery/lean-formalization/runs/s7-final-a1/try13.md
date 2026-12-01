```lean
import Mathlib

noncomputable section

namespace CFHJoin

open Polynomial
open scoped BigOperators Classical

abbrev Pol := Polynomial ℤ
abbrev Row (P : Type*) := P → Pol

structure Ranking (P : Type*) [PartialOrder P] where
  rk : P → ℕ
  strict : StrictMono rk

variable {P : Type*} [PartialOrder P] [Fintype P]

private def below (t : P) : Finset P := Finset.univ.filter (· < t)

private theorem mem_below {s t : P} : s ∈ below t ↔ s < t := by
  simp [below]

private def seed (a t : P) : Pol := if t = a then 1 else 0

/-- Right convolution by a unit-diagonal incidence function whose strict
entries depend only on the rank gap. -/
def act (r : Ranking P) (w : ℕ → Pol) (v : Row P) (t : P) : Pol :=
  v t + ∑ s ∈ below t, w (r.rk t - r.rk s) * v s

def solve (r : Ranking P) (w : ℕ → Pol) (v : Row P) (t : P) : Pol :=
  v t - ∑ s : P, if _h : s < t then
    w (r.rk t - r.rk s) * solve r w v s else 0
termination_by r.rk t
decreasing_by apply r.strict; assumption

private theorem solve_entry (r : Ranking P) (w : ℕ → Pol) (v : Row P) (t : P) :
    solve r w v t =
      v t - ∑ s ∈ below t, w (r.rk t - r.rk s) * solve r w v s := by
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
    intro v
    funext t
    change solve r w v t + _ = v t
    rw [solve_entry]
    abel

def D (d : ℕ) : Pol := (-X) ^ d
private def signWeight (d : ℕ) : Pol := (-1) ^ d

/-- Right action of the sign-twisted reverse characteristic kernel:
first invert `Z(-X)`, then apply `Z(-1)`. -/
def signedReverseChi (r : Ranking P) : Row P ≃ Row P :=
  (tri r D).symm.trans (tri r signWeight)

private def quotient (p : Pol) : Pol :=
  Function.invFun (fun q : Pol => (1 - X) * q) p

private theorem quotient_mul (q : Pol) : quotient ((1 - X) * q) = q := by
  have hn : (1 - X : Pol) ≠ 0 := by
    intro h
    have he := congrArg (fun p : Pol => p.eval 0) h
    simp at he
  exact Function.leftInverse_invFun
    (show Function.Injective (fun p : Pol => (1 - X) * p) from
      fun _ _ h => mul_left_cancel₀ hn h) q

def minusReduced (r : Ranking P) (v : Row P) (t : P) : Pol :=
  quotient (signedReverseChi r v t - X * v t)

/-- The `(a,b)` entry of the inverse of the negative reduced kernel.
Taking `a = ⊥` and `b = ⊤` gives the dual Chow polynomial. -/
def paperDualChow (r : Ranking P) (a b : P) : Pol :=
  Function.invFun (minusReduced r) (seed a) b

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

private theorem reduced_identity (r : Ranking P) (v : Row P) (t : P) :
    (1 - X) * reducedEquiv r v t = signedReverseChi r v t - X * v t := by
  let u := solve r D v
  have hd : act r D u = v := (tri r D).apply_symm_apply v
  change (1 - X) * act r G u t = act r signWeight u t - X * v t
  calc
    _ = act r signWeight u t - X * act r D u t := by
      simp only [act, mul_add, Finset.mul_sum, ← mul_assoc, G_reduce]
      simp only [sub_mul, one_mul, Finset.sum_sub_distrib]
      abel
    _ = _ := by rw [hd]

theorem paper_eq_recursion (r : Ranking P) (a b : P) :
    paperDualChow r a b = act r D (solve r G (seed a)) b := by
  have he : minusReduced r = ⇑(reducedEquiv r) := by
    funext v t
    rw [minusReduced, ← reduced_identity, quotient_mul]
  have h := Function.leftInverse_invFun (reducedEquiv r).injective
    ((reducedEquiv r).symm (seed a))
  rw [Equiv.apply_symm_apply] at h
  unfold paperDualChow
  rw [he]
  exact congrFun h b

section Transport

variable {T : Type*} [PartialOrder T] [Fintype T]

private theorem act_transport (r : Ranking P) (s : Ranking T) (e : P ≃o T)
    (hr : ∀ t, s.rk (e t) = r.rk t) (w : ℕ → Pol) (v : Row T) (t : P) :
    act r w (fun x => v (e x)) t = act s w v (e t) := by
  unfold act
  apply congrArg (fun p : Pol => v (e t) + p)
  apply Finset.sum_equiv e.toEquiv
  · intro x
    change x ∈ below t ↔ e x ∈ below (e t)
    simp only [mem_below, e.lt_iff_lt]
  · intro x _
    change w (r.rk t - r.rk x) * v (e x) =
      w (s.rk (e t) - s.rk (e x)) * v (e x)
    rw [hr, hr]

private theorem solve_transport (r : Ranking P) (s : Ranking T) (e : P ≃o T)
    (hr : ∀ t, s.rk (e t) = r.rk t) (w : ℕ → Pol) (v : Row T) :
    solve r w (fun x => v (e x)) = fun x => solve s w v (e x) := by
  let u := solve s w v
  have hu : act s w u = v := (tri s w).apply_symm_apply v
  have h : act r w (fun x => u (e x)) = fun x => v (e x) := by
    funext x
    exact (act_transport r s e hr w u x).trans (congrFun hu (e x))
  rw [← h, solve_act]

theorem paper_eq_model_recursion (r : Ranking P) (s : Ranking T) (e : P ≃o T)
    (hr : ∀ t, s.rk (e t) = r.rk t) (a b : P) :
    paperDualChow s (e a) (e b) = act r D (solve r G (seed a)) b := by
  have hseed : (fun x => seed (e a) (e x)) = seed a := by
    funext x
    simp [seed]
  have h := solve_transport r s e hr G (seed (e a))
  rw [hseed] at h
  rw [paper_eq_recursion, ← act_transport r s e hr D _ b, ← h]

end Transport

abbrev Flats {E : Type*} (M : Matroid E) := {A : Set E // M.IsFlat A}

private noncomputable instance flatsFintype {E : Type*} [Finite E] (M : Matroid E) :
    Fintype (Flats M) := Fintype.ofFinite _

/-- A rank-preserving presentation fixes the ranking on the actual Mathlib
flats: its value is the matroid rank, not a freely chosen weak grading. -/
def flatRanking {E : Type*} (M : Matroid E) (r : Ranking P) (e : P ≃o Flats M)
    (hr : ∀ x, (M.eRk (e x).val).toNat = r.rk x) : Ranking (Flats M) where
  rk A := (M.eRk A.val).toNat
  strict := by
    intro A B h
    obtain ⟨a, rfl⟩ := e.surjective A
    obtain ⟨b, rfl⟩ := e.surjective B
    change (M.eRk (e a).val).toNat < (M.eRk (e b).val).toNat
    rw [hr, hr]
    exact r.strict (e.lt_iff_lt.mp h)

theorem nonreal_root_on_matroid_flats_of_model_root
    {E : Type*} [Finite E] [BoundedOrder P]
    (M : Matroid E) (r : Ranking P) (e : P ≃o Flats M)
    (hr : ∀ x, (M.eRk (e x).val).toNat = r.rk x)
    (z : ℂ) (him : z.im ≠ 0)
    (hz : ((act r D (solve r G (seed ⊥)) ⊤).map (Int.castRingHom ℂ)).IsRoot z) :
    z.im ≠ 0 ∧
      ((paperDualChow (flatRanking M r e hr) (e ⊥) (e ⊤)).map
        (Int.castRingHom ℂ)).IsRoot z := by
  refine ⟨him, ?_⟩
  rw [paper_eq_model_recursion r (flatRanking M r e hr) e hr ⊥ ⊤]
  exact hz

end CFHJoin

#print axioms CFHJoin.paper_eq_recursion
#print axioms CFHJoin.paper_eq_model_recursion
#print axioms CFHJoin.nonreal_root_on_matroid_flats_of_model_root
```

This is a transfer lemma, not `caiolo_ferroni_hoster_7_3_false`: the supplied stage listing cuts off inside `s4-flags-a1.lean`, before both `s6-roots-a5.lean` and `s6-definition`, so the concrete matroid witness and the requested definition are missing from the join.

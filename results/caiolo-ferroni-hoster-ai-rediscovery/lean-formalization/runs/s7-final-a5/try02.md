```lean
import Mathlib

noncomputable section

open Polynomial
open scoped BigOperators Classical

namespace CFHBridge

abbrev A := Polynomial ℤ

variable {P : Type*} [Fintype P] [PartialOrder P]

private def below (t : P) : Finset P := Finset.univ.filter (· < t)

private theorem mem_below {s t : P} : s ∈ below t ↔ s < t := by
  simp [below]

private theorem below_card_lt {s t : P} (h : s < t) :
    (below s).card < (below t).card := by
  apply Finset.card_lt_card
  apply lt_of_le_not_ge
  · intro u hu
    exact mem_below.mpr ((mem_below.mp hu).trans h)
  · intro hs
    exact (lt_irrefl s) (mem_below.mp (hs (mem_below.mpr h)))

/-- Right incidence convolution with a kernel having diagonal one and
strict entries `w (r t - r s)`. -/
def act (r : P → ℕ) (w : ℕ → A) (f : P → A) (t : P) : A :=
  f t + ∑ s ∈ below t, w (r t - r s) * f s

private def D (d : ℕ) : A := (-X) ^ d
private def Z (d : ℕ) : A := (-1) ^ d

/-- Right action of `(χ.rev).sgn = ζ(-X)⁻¹ ζ(-1)`. -/
def signedReverseChi (r : P → ℕ) (f : P → A) : P → A :=
  act r Z (Function.invFun (act r D) f)

private def exactQuot (p : A) : A :=
  Function.invFun (fun q : A => (1 - X) * q) p

private theorem exactQuot_mul (p : A) : exactQuot ((1 - X) * p) = p := by
  have hn : (1 - X : A) ≠ 0 := by
    intro h
    have he := congrArg (fun q : A => q.eval 0) h
    simpa using he
  exact Function.leftInverse_invFun
    (show Function.Injective (fun q : A => (1 - X) * q) from
      fun _ _ h => mul_left_cancel₀ hn h) p

/-- Right action of the negative reduced kernel. Subtracting `Xδ` before
division by `1-X` gives diagonal one. -/
def negReduced (r : P → ℕ) (f : P → A) (t : P) : A :=
  exactQuot (signedReverseChi r f t - X * f t)

private def delta (b : P) (t : P) : A := if t = b then 1 else 0

/-- The `(b,t)` entry of the inverse of the negative reduced kernel.
This definition uses convolution and inversion, not the augmented recursion. -/
def paperDualChow (r : P → ℕ) (b t : P) : A :=
  Function.invFun (negReduced r) (delta b) t

private def solve (r : P → ℕ) (w : ℕ → A) (v : P → A) (t : P) : A :=
  v t - ∑ s : P, if _h : s < t then
    w (r t - r s) * solve r w v s else 0
termination_by (below t).card
decreasing_by apply below_card_lt; assumption

private theorem solve_entry (r : P → ℕ) (w : ℕ → A) (v : P → A) (t : P) :
    solve r w v t =
      v t - ∑ s ∈ below t, w (r t - r s) * solve r w v s := by
  rw [solve]
  simp [below, Finset.sum_filter]

private theorem solve_act (r : P → ℕ) (w : ℕ → A) (f : P → A) :
    solve r w (act r w f) = f := by
  suffices H : ∀ n : ℕ, ∀ t : P, (below t).card = n →
      solve r w (act r w f) t = f t by
    funext t
    exact H _ t rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t ht
    have hs :
        (∑ s ∈ below t, w (r t - r s) * solve r w (act r w f) s) =
        ∑ s ∈ below t, w (r t - r s) * f s := by
      apply Finset.sum_congr rfl
      intro s hst
      have hl := below_card_lt (mem_below.mp hst)
      rw [ih (below s).card (by omega) s rfl]
    rw [solve_entry, hs]
    unfold act
    abel

private def tri (r : P → ℕ) (w : ℕ → A) : (P → A) ≃ (P → A) where
  toFun := act r w
  invFun := solve r w
  left_inv := solve_act r w
  right_inv v := by
    funext t
    change solve r w v t + _ = v t
    rw [solve_entry]
    abel

/-- The strict augmented inverse weight `(-1)^d (1 + X + ⋯ + X^d)`. -/
private def G : ℕ → A
  | 0 => 1
  | d + 1 => D (d + 1) - G d

private theorem G_reduce (d : ℕ) :
    (1 - X) * G d = Z d - X * D d := by
  induction d with
  | zero => simp [G, Z, D]
  | succ d ih =>
    change (1 - X) * (D (d + 1) - G d) = _
    rw [mul_sub, ih]
    simp only [D, Z, pow_succ]
    ring

private theorem reduction_identity (r : P → ℕ) (f : P → A) (t : P) :
    (1 - X) * act r G f t = act r Z f t - X * act r D f t := by
  simp only [act, mul_add, Finset.mul_sum, ← mul_assoc, G_reduce]
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib]
  abel

private theorem negReduced_act (r : P → ℕ) (f : P → A) :
    negReduced r (tri r D f) = tri r G f := by
  have h := Function.leftInverse_invFun (tri r D).injective f
  change Function.invFun (act r D) (act r D f) = f at h
  funext t
  change exactQuot
    (act r Z (Function.invFun (act r D) (act r D f)) t - X * act r D f t) =
      act r G f t
  rw [h, ← reduction_identity, exactQuot_mul]

private theorem negReduced_injective (r : P → ℕ) :
    Function.Injective (negReduced r) := by
  intro u v h
  obtain ⟨f, rfl⟩ := (tri r D).surjective u
  obtain ⟨g, rfl⟩ := (tri r D).surjective v
  simp only [negReduced_act] at h
  exact congrArg (fun row => tri r D row) ((tri r G).injective h)

def recursiveDualChow (r : P → ℕ) (b t : P) : A :=
  act r D (solve r G (delta b)) t

theorem paper_eq_recursive (r : P → ℕ) (b t : P) :
    paperDualChow r b t = recursiveDualChow r b t := by
  let f := (tri r G).symm (delta b)
  have he : negReduced r (tri r D f) = delta b :=
    (negReduced_act r f).trans ((tri r G).apply_symm_apply (delta b))
  have h := Function.leftInverse_invFun (negReduced_injective r) (tri r D f)
  rw [he] at h
  exact congrFun h t

abbrev Flats {E : Type*} (M : Matroid E) := {S : Set E // M.IsFlat S}

instance enumFlats {E : Type*} [Finite E] (M : Matroid E) : Fintype (Flats M) := by
  letI : Fintype E := Fintype.ofFinite _
  exact Fintype.ofFinite _

def bottomFlat {E : Type*} (M : Matroid E) : Flats M :=
  ⟨M.closure ∅, by
    first | exact M.isFlat_closure _ | exact M.closure_isFlat _ | exact?⟩

def topFlat {E : Type*} (M : Matroid E) : Flats M :=
  ⟨M.E, by first | exact M.ground_isFlat | exact M.isFlat_ground | exact?⟩

def flatRank {E : Type*} (M : Matroid E) (s : Flats M) : ℕ :=
  (M.eRk s.val).toNat

theorem rank_five_paper_witness_of_recursive_witness {E : Type*} [Finite E]
    (h : ∃ M : Matroid E, M.eRk M.E = 5 ∧ ∃ z : ℂ, z.im ≠ 0 ∧
      (recursiveDualChow (flatRank M) (bottomFlat M) (topFlat M)).eval₂
        (Int.castRingHom ℂ) z = 0) :
    ∃ M : Matroid E, M.E.Finite ∧ M.eRk M.E = 5 ∧ ∃ z : ℂ, z.im ≠ 0 ∧
      (paperDualChow (flatRank M) (bottomFlat M) (topFlat M)).eval₂
        (Int.castRingHom ℂ) z = 0 := by
  obtain ⟨M, hr, z, him, hz⟩ := h
  refine ⟨M, Set.toFinite _, hr, z, him, ?_⟩
  rwa [paper_eq_recursive]

end CFHBridge

#print axioms CFHBridge.paper_eq_recursive
#print axioms CFHBridge.rank_five_paper_witness_of_recursive_witness
```

This gives the root-transfer implication, not the unconditional `caiolo_ferroni_hoster_7_3_false`: the supplied stage listing cuts off inside `s4-flags-a1.lean`, before both `s6-roots-a5.lean` and the `s6-definition` files needed for the requested merge.

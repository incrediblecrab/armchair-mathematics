```lean
import Mathlib

open Polynomial
open scoped BigOperators

noncomputable section

namespace DualChow

abbrev Poly := Polynomial ℤ
abbrev Row (P : Type*) := ℕ → P → Poly

/-- A normalized weak rank. In particular, the rank of a finite bounded
graded poset can be used here. -/
structure Ranking (P : Type*) [PartialOrder P] [BoundedOrder P] where
  level : P → ℕ
  bot_zero : level ⊥ = 0
  strict : StrictMono level

variable {P : Type*} [Fintype P] [PartialOrder P]

def lowerCone (z : P) : Finset P := by
  classical
  exact Finset.univ.filter fun y => y ≤ z

def layer (r : P → ℕ) (j : ℕ) (z : P) : Finset P :=
  (lowerCone z).filter fun y => r y = j

def visit {A : Type*} [AddCommMonoid A] (r : P → ℕ) (j : ℕ)
    (f : P → A) (z : P) : A :=
  ∑ y ∈ layer r j z, f y

private theorem layer_zero [BoundedOrder P] (D : Ranking P) (z : P) :
    layer D.level 0 z = {⊥} := by
  classical
  ext y
  simp only [layer, lowerCone, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · intro h
    by_contra hn
    have e := D.strict (bot_lt_iff_ne_bot.mpr hn)
    rw [D.bot_zero, h.2] at e
    exact lt_irrefl _ e
  · rintro rfl
    exact ⟨bot_le, D.bot_zero⟩

/-- The mask is read from high rank to low rank, starting at `j`. A true
bit selects an element below the current bound. For a mask on the proper
ranks, consecutive selections have distinct ranks, so form a strict chain. -/
def flagCount (r : P → ℕ) : List Bool → ℕ → P → ℕ
  | [], _, _ => 1
  | false :: w, j, z => flagCount r w (j - 1) z
  | true :: w, j, z => visit r j (flagCount r w (j - 1)) z

/-- Submask inclusion-exclusion. Each omitted true bit supplies a minus sign. -/
def inclusionExclusion : List Bool → (List Bool → ℤ) → ℤ
  | [], f => f []
  | false :: w, f => inclusionExclusion w (fun v => f (false :: v))
  | true :: w, f =>
      inclusionExclusion w (fun v => f (true :: v)) -
      inclusionExclusion w (fun v => f (false :: v))

def flagH (r : P → ℕ) (w : List Bool) (j : ℕ) (z : P) : ℤ :=
  inclusionExclusion w (fun v => (flagCount r v j z : ℤ))

private theorem ie_sum {I : Type*} (w : List Bool) (s : Finset I)
    (f : I → List Bool → ℤ) :
    inclusionExclusion w (fun v => ∑ i ∈ s, f i v) =
      ∑ i ∈ s, inclusionExclusion w (f i) := by
  induction w generalizing f with
  | nil => rfl
  | cons b w ih =>
      cases b <;> simp only [inclusionExclusion, ih, Finset.sum_sub_distrib]

private theorem h_no (r : P → ℕ) (w : List Bool) (j : ℕ) (z : P) :
    flagH r (false :: w) j z = flagH r w (j - 1) z := rfl

private theorem h_yes (r : P → ℕ) (w : List Bool) (j : ℕ) (z : P) :
    flagH r (true :: w) j z =
      visit r j (flagH r w (j - 1)) z - flagH r w (j - 1) z := by
  change inclusionExclusion w
      (fun v => ((visit r j (flagCount r v (j - 1)) z : ℕ) : ℤ)) -
      inclusionExclusion w (fun v => (flagCount r v (j - 1) z : ℤ)) = _
  simp only [visit, Nat.cast_sum]
  rw [ie_sum w (layer r j z) (fun y v => (flagCount r v (j - 1) y : ℤ))] <;> rfl

/- The actual entry at z is stored at (r z,z). The other coordinates
allow right incidence convolution to be implemented one layer at a time. -/

def memory (r : P → ℕ) (t : Poly) (f : Row P) : Row P
  | 0, _ => 0
  | n + 1, z => t * (visit r n (f n) z + memory r t f n z)

def zetaAct (r : P → ℕ) (t : Poly) (f : Row P) : Row P :=
  fun n z => f n z + memory r t f n z

private theorem memory_sum (r : P → ℕ) (t : Poly) (f : Row P) (n : ℕ) (z : P) :
    memory r t f n z =
      ∑ y ∈ lowerCone z, if r y < n then t ^ (n - r y) * f (r y) y else 0 := by
  classical
  induction n with
  | zero => simp [memory]
  | succ n ih =>
      rw [memory, ih, visit, layer, Finset.sum_filter,
        ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro y _
      rcases lt_trichotomy (r y) n with h | h | h
      · have hl : r y < n + 1 := by omega
        have he : n + 1 - r y = (n - r y) + 1 := by omega
        simp only [if_neg (ne_of_lt h), if_pos h, if_pos hl, zero_add, he, pow_succ]
        ring
      · have he : n + 1 - n = 1 := by omega
        simp [h, he]
      · have hl : ¬ r y < n + 1 := by omega
        simp [ne_of_gt h, not_lt_of_ge (le_of_lt h), hl]

/-- At actual endpoints this is right convolution by
`ζ_t(y,z) = t^(rank z - rank y)`. -/
theorem zetaAct_at_rank [BoundedOrder P] (D : Ranking P) (t : Poly)
    (f : Row P) (z : P) :
    zetaAct D.level t f (D.level z) z =
      ∑ y ∈ lowerCone z, t ^ (D.level z - D.level y) * f (D.level y) y := by
  classical
  have hz : z ∈ lowerCone z := by simp [lowerCone]
  have hd : (∑ y ∈ lowerCone z, if z = y then f (D.level y) y else 0) =
      f (D.level z) z := by simp [hz]
  change f (D.level z) z + memory D.level t f (D.level z) z = _
  rw [memory_sum, ← hd, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro y hy
  by_cases he : z = y
  · subst y
    simp
  · have hle : y ≤ z := by simpa [lowerCone] using hy
    have hl := D.strict (lt_of_le_of_ne hle (Ne.symm he))
    simp [he, hl]

def inverseMemory (r : P → ℕ) (t : Poly) (f : Row P) : Row P
  | 0, _ => 0
  | n + 1, z =>
      t * (visit r n (fun y => f n y - inverseMemory r t f n y) z +
        inverseMemory r t f n z)

def mobAct (r : P → ℕ) (t : Poly) (f : Row P) : Row P :=
  fun n z => f n z - inverseMemory r t f n z

private theorem memory_mob (r : P → ℕ) (t : Poly) (f : Row P) (n : ℕ) :
    memory r t (mobAct r t f) n = inverseMemory r t f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      funext z
      change t * (visit r n (mobAct r t f n) z + memory r t (mobAct r t f) n z) =
        t * (visit r n (mobAct r t f n) z + inverseMemory r t f n z)
      rw [ih]

private theorem inverseMemory_zeta (r : P → ℕ) (t : Poly) (f : Row P) (n : ℕ) :
    inverseMemory r t (zetaAct r t f) n = memory r t f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      funext z
      simp [inverseMemory, memory, ih, zetaAct]

theorem zeta_mob (r : P → ℕ) (t : Poly) (f : Row P) :
    zetaAct r t (mobAct r t f) = f := by
  funext n z
  change (f n z - inverseMemory r t f n z) + memory r t (mobAct r t f) n z = _
  rw [memory_mob]
  abel

theorem mob_zeta (r : P → ℕ) (t : Poly) (f : Row P) :
    mobAct r t (zetaAct r t f) = f := by
  funext n z
  change (f n z + memory r t f n z) - inverseMemory r t (zetaAct r t f) n z = _
  rw [inverseMemory_zeta]
  abel

/-- Right convolution by the sign-twisted reverse characteristic kernel:
`K = (χ^rev)^sgn = (ζ_{-X})⁻¹ ζ_{-1}`. -/
def kernelAct (r : P → ℕ) (f : Row P) : Row P :=
  zetaAct r (-1) (mobAct r (-X) f)

/-- Right convolution by `Xδ - K`. This is `(X-1)` times the negative
reduced kernel: the diagonal is `X-1`, and the off-diagonal entries are `-K`. -/
def scaledKernel (r : P → ℕ) (f : Row P) : Row P :=
  fun n z => X * f n z - kernelAct r f n z

def scaledDelta : Row P
  | 0, _ => X - 1
  | _ + 1, _ => 0

/-- The bottom row of minus the inverse of the reduced kernel, specified by
its denominator-cleared convolution equation. The equation and uniqueness
are proved below, independently of this choice of preimage. -/
def dualRow (r : P → ℕ) : Row P :=
  Function.invFun (scaledKernel r) scaledDelta

def dualChow [BoundedOrder P] (D : Ranking P) : Poly :=
  dualRow D.level (D.level ⊤) ⊤

private theorem memory_congr (r : P → ℕ) (t : Poly) (n : ℕ) {f g : Row P}
    (h : ∀ i, i < n → f i = g i) : memory r t f n = memory r t g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hn := h n (Nat.lt_succ_self n)
      have hm := ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n)))
      funext z
      simp only [memory, hn, hm]

private def scaledOnAux (r : P → ℕ) (f : Row P) : Row P :=
  fun n z => X * zetaAct r (-X) f n z - zetaAct r (-1) f n z

private theorem x_sub_one_ne : (X : Poly) - 1 ≠ 0 := by
  intro h
  have e := congrArg (fun p : Poly => p.eval 0) h
  norm_num at e

private theorem aux_inj (r : P → ℕ) : Function.Injective (scaledOnAux r) := by
  intro f g h
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      have hp := memory_congr r (-X) n ih
      have hq := memory_congr r (-1) n ih
      funext z
      have e := congrFun (congrFun h n) z
      change X * (f n z + memory r (-X) f n z) - (f n z + memory r (-1) f n z) =
        X * (g n z + memory r (-X) g n z) - (g n z + memory r (-1) g n z) at e
      rw [hp, hq] at e
      apply mul_left_cancel₀ x_sub_one_ne
      linear_combination e

theorem scaledKernel_injective (r : P → ℕ) : Function.Injective (scaledKernel r) := by
  intro f g h
  have ident (u : Row P) : scaledOnAux r (mobAct r (-X) u) = scaledKernel r u := by
    funext n z
    change X * zetaAct r (-X) (mobAct r (-X) u) n z -
        zetaAct r (-1) (mobAct r (-X) u) n z =
      X * u n z - zetaAct r (-1) (mobAct r (-X) u) n z
    rw [zeta_mob]
  have e := aux_inj r ((ident f).trans (h.trans (ident g).symm))
  simpa only [zeta_mob] using congrArg (zetaAct r (-X)) e

/- A stable subset of [n] omitting n is encoded by a tiling. In increasing
rank order the tiles are b and ab; the a positions are the stable subset.
We store tiles in decreasing rank order, so the two decoded masks are
[true] and [true,false], respectively. -/

def tiles : ℕ → List (List Bool)
  | 0 => [[]]
  | 1 => [[false]]
  | n + 2 =>
      ((tiles (n + 1)).map (List.cons false)) ++
      ((tiles n).map (List.cons true))

def decode : List Bool → List Bool
  | [] => []
  | false :: t => true :: decode t
  | true :: t => true :: false :: decode t

private def width : Bool → ℕ
  | false => 1
  | true => 2

private def factor : Bool → Poly
  | false => 1 + X
  | true => X

private def weight : List Bool → Poly
  | [] => 1
  | b :: t => factor b * weight t

private theorem weight_basis (t : List Bool) :
    weight t = (X : Poly) ^ t.count true * (1 + X) ^ t.count false := by
  induction t with
  | nil => simp [weight]
  | cons b t ih =>
      cases b <;> simp [weight, factor, ih, pow_succ] <;> ring

private theorem tile_degree : ∀ (n : ℕ) (t : List Bool), t ∈ tiles n →
    2 * t.count true + t.count false = n
  | 0, t, ht => by
      simp [tiles] at ht
      subst t
      decide
  | 1, t, ht => by
      simp [tiles] at ht
      subst t
      decide
  | n + 2, t, ht => by
      simp only [tiles, List.mem_append, List.mem_map] at ht
      rcases ht with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      · have e := tile_degree (n + 1) u hu
        simp
        omega
      · have e := tile_degree n u hu
        simp
        omega

private def value (r : P → ℕ) (j : ℕ) : List (List Bool) → P → Poly
  | [], _ => 0
  | t :: ts, z => weight t * C (flagH r (decode t) j z) + value r j ts z

private theorem value_append (r : P → ℕ) (j : ℕ) (a b : List (List Bool)) (z : P) :
    value r j (a ++ b) z = value r j a z + value r j b z := by
  induction a with
  | nil => simp [value]
  | cons t ts ih => simp [value, ih, add_assoc]

private theorem head_value (r : P → ℕ) (j : ℕ) (d : Bool) (t : List Bool) (z : P) :
    (C (flagH r (decode (d :: t)) (j + width d) z) : Poly) =
      visit r (j + width d) (fun y => C (flagH r (decode t) j y)) z -
        C (flagH r (decode t) j z) := by
  have e₁ : j + 1 - 1 = j := by omega
  have e₂ : j + 2 - 1 = j + 1 := by omega
  cases d <;> simp [width, decode, h_yes, h_no, e₁, e₂, visit]

private theorem value_push (r : P → ℕ) (j : ℕ) (d : Bool) (ts : List (List Bool))
    (z : P) :
    value r (j + width d) (ts.map (List.cons d)) z =
      factor d * (visit r (j + width d) (value r j ts) z - value r j ts z) := by
  induction ts with
  | nil => simp [value, visit]
  | cons t ts ih =>
      simp only [List.map_cons, value, weight, head_value, ih, visit,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      ring

private def gamma (r : P → ℕ) (n : ℕ) : P → Poly :=
  value r n (tiles n)

private def lag (r : P → ℕ) : ℕ → P → Poly
  | 0, _ => 0
  | n + 1, z => gamma r n z

private def auxRow (r : P → ℕ) : Row P
  | 0, _ => 1
  | n + 1, z => (1 + X) * gamma r n z + X * lag r n z

private theorem gamma_step (r : P → ℕ) (n : ℕ) (z : P) :
    gamma r (n + 1) z = visit r (n + 1) (auxRow r (n + 1)) z - auxRow r (n + 1) z := by
  cases n with
  | zero =>
      change value r 1 ((tiles 0).map (List.cons false)) z = _
      have h := value_push r 0 false (tiles 0) z
      simp only [width, zero_add] at h
      rw [h]
      simp [auxRow, lag, gamma, factor, visit, ← Finset.mul_sum] <;> ring
  | succ n =>
      change value r (n + 2)
        (((tiles (n + 1)).map (List.cons false)) ++ ((tiles n).map (List.cons true))) z = _
      have hs := value_push r (n + 1) false (tiles (n + 1)) z
      have hd := value_push r n true (tiles n) z
      have hshift : n + 1 + 1 = n + 2 := rfl
      simp only [width, hshift] at hs
      simp only [width] at hd
      rw [value_append, hs, hd]
      simp only [auxRow, lag, gamma, factor, visit, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      <;> ring

private theorem memories [BoundedOrder P] (D : Ranking P) (n : ℕ) (z : P) :
    memory D.level (-X) (auxRow D.level) (n + 1) z =
        -X * (gamma D.level n z + lag D.level n z) ∧
    memory D.level (-1) (auxRow D.level) (n + 1) z =
        -(gamma D.level n z + X * lag D.level n z) := by
  induction n with
  | zero =>
      simp [memory, auxRow, visit, layer_zero D, gamma, tiles, value, weight,
        decode, flagH, inclusionExclusion, flagCount, lag]
  | succ n ih =>
      change
        -X * (visit D.level (n + 1) (auxRow D.level (n + 1)) z +
          memory D.level (-X) (auxRow D.level) (n + 1) z) = _ ∧
        (-1 : Poly) * (visit D.level (n + 1) (auxRow D.level (n + 1)) z +
          memory D.level (-1) (auxRow D.level) (n + 1) z) = _
      rw [ih.1, ih.2, gamma_step D.level n z]
      simp only [lag, auxRow]
      constructor <;> ring

private theorem solution [BoundedOrder P] (D : Ranking P) :
    scaledKernel D.level (zetaAct D.level (-X) (auxRow D.level)) = scaledDelta := by
  funext n z
  simp only [scaledKernel, kernelAct, mob_zeta]
  cases n with
  | zero => simp [zetaAct, memory, auxRow, scaledDelta]
  | succ n =>
      obtain ⟨hp, hq⟩ := memories D n z
      simp only [zetaAct, hp, hq, auxRow, scaledDelta]
      ring

private theorem dualRow_eq [BoundedOrder P] (D : Ranking P) :
    dualRow D.level = zetaAct D.level (-X) (auxRow D.level) := by
  unfold dualRow
  rw [← solution D]
  exact Function.leftInverse_invFun (scaledKernel_injective D.level) _

theorem dualRow_equation [BoundedOrder P] (D : Ranking P) :
    scaledKernel D.level (dualRow D.level) = scaledDelta := by
  rw [dualRow_eq D, solution D]

theorem dualChow_rank_zero [BoundedOrder P] (D : Ranking P) (hr : D.level ⊤ = 0) :
    dualChow D = 1 := by
  simp [dualChow, hr, dualRow_eq D, zetaAct, memory, auxRow]

private theorem value_basis (r : P → ℕ) (n : ℕ) (ts : List (List Bool)) (z : P)
    (hlen : ∀ t ∈ ts, 2 * t.count true + t.count false = n) :
    value r n ts z =
      (ts.map fun t => C (flagH r (decode t) n z) * X ^ t.count true *
        (1 + X) ^ (n - 2 * t.count true)).sum := by
  induction ts with
  | nil => simp [value]
  | cons t ts ih =>
      have e := hlen t (by simp)
      have hk : n - 2 * t.count true = t.count false := by omega
      have hu := ih (fun v hv => hlen v (List.mem_cons_of_mem _ hv))
      simp only [value, List.map_cons, List.sum_cons, hu, weight_basis, hk]
      ring

/-- CFH Theorem 4.9 for rank `n+1`: `t.count true` is the cardinality of
the stable set, and `decode t` selects its complement in the proper ranks. -/
theorem dualChow_flags [BoundedOrder P] (D : Ranking P) {n : ℕ}
    (hr : D.level ⊤ = n + 1) :
    dualChow D =
      ((tiles n).map fun t => C (flagH D.level (decode t) n ⊤) * X ^ t.count true *
        (1 + X) ^ (n - 2 * t.count true)).sum := by
  calc
    dualChow D = gamma D.level n ⊤ := by
      rw [dualChow, hr, dualRow_eq D]
      change auxRow D.level (n + 1) ⊤ +
        memory D.level (-X) (auxRow D.level) (n + 1) ⊤ = _
      rw [(memories D n ⊤).1]
      simp only [auxRow]
      ring
    _ = _ := value_basis D.level n (tiles n) ⊤ (tile_degree n)

def beta [BoundedOrder P] (D : Ranking P) (w : List Bool) : ℤ :=
  flagH D.level w w.length ⊤

/-- In rank five the mask order is 4,3,2,1. The singleton omissions are
1, 2, 3; the only allowed double omission is {1,3}. -/
theorem dualChow_rank_five [BoundedOrder P] (D : Ranking P) (hr : D.level ⊤ = 5) :
    dualChow D =
      C (beta D [true, true, true, true]) * (1 + X) ^ 4 +
      C (beta D [true, true, true, false] + beta D [true, true, false, true] +
         beta D [true, false, true, true]) * X * (1 + X) ^ 2 +
      C (beta D [true, false, true, false]) * X ^ 2 := by
  rw [dualChow_flags D (n := 4) hr]
  simp [tiles, decode, beta, map_add]
  ring

end DualChow

#print axioms DualChow.zetaAct_at_rank
#print axioms DualChow.zeta_mob
#print axioms DualChow.mob_zeta
#print axioms DualChow.scaledKernel_injective
#print axioms DualChow.dualRow_equation
#print axioms DualChow.dualChow_rank_zero
#print axioms DualChow.dualChow_flags
#print axioms DualChow.dualChow_rank_five
```

The file derives the stable-set flag expansion from the defining incidence equation and specializes it to all three rank-five gamma coefficients; compilation was not run here.

```lean
import Mathlib

open scoped BigOperators Classical
open Polynomial

namespace DualChowFlags

noncomputable section

/- A row is stored by rank. At rank i, T i sums over the possible
   penultimate elements of that rank. Only entries at actual poset
   elements are read by T. -/

section RowAlgebra

variable {A : Type*} [CommRing A]

def history (T : ℕ → A → A) (c : A) (f : ℕ → A) : ℕ → A
  | 0 => 0
  | n + 1 => c * (history T c f n + T n (f n))

def zetaAction (T : ℕ → A → A) (c : A) (f : ℕ → A) (n : ℕ) : A :=
  f n + history T c f n

theorem history_formula (T : ℕ → A → A) (c : A) (f : ℕ → A) (n : ℕ) :
    history T c f n =
      ∑ i ∈ Finset.range n, c ^ (n - i) * T i (f i) := by
  induction n with
  | zero => simp [history]
  | succ n ih =>
    rw [history, ih, mul_add, Finset.mul_sum, Finset.sum_range_succ]
    have hn : n + 1 - n = 1 := by omega
    rw [hn, pow_one]
    apply congrArg (fun a : A => a + c * T n (f n))
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have he : n + 1 - i = (n - i) + 1 := by omega
    rw [he, pow_succ]
    ring

/- Row action of the characteristic kernel:
       K = (χʳᵉᵛ)ˢᵍⁿ = Z(-X)⁻¹ Z(-1),
   where Z(c) has interval entries c^(rank difference).

   The first register is the strict history for Z(-X). The second
   register carries the exact quotient of the difference of the two
   histories by X-1, so polynomial division is unnecessary. -/

def advance (T : ℕ → A → A) (x : A) (n : ℕ) (s : A × A) (u : A) :
    A × A :=
  let a := s.1 + T n (u - s.1)
  (-x * a, a - s.2)

def readState (T : ℕ → A → A) (x : A) (u : ℕ → A) : ℕ → A × A
  | 0 => (0, 0)
  | n + 1 => advance T x n (readState T x u n) (u n)

def inverseZ (T : ℕ → A → A) (x : A) (u : ℕ → A) (n : ℕ) : A :=
  u n - (readState T x u n).1

def characteristicAction (T : ℕ → A → A) (x : A) (u : ℕ → A) : ℕ → A :=
  zetaAction T (-1) (inverseZ T x u)

def minusReduced (T : ℕ → A → A) (x : A) (u : ℕ → A) (n : ℕ) : A :=
  u n - (readState T x u n).2

private theorem histories (T : ℕ → A → A) (x : A) (u : ℕ → A) (n : ℕ) :
    history T (-x) (inverseZ T x u) n = (readState T x u n).1 ∧
    history T (-1) (inverseZ T x u) n =
      (readState T x u n).1 + (x - 1) * (readState T x u n).2 := by
  induction n with
  | zero => simp [history, readState]
  | succ n ih =>
    constructor
    · rw [history, ih.1] <;> rfl
    · rw [history, ih.2]
      simp only [readState, advance, inverseZ] <;> ring

theorem weightedZeta_inverse (T : ℕ → A → A) (x : A) (u : ℕ → A) :
    zetaAction T (-x) (inverseZ T x u) = u ∧
    inverseZ T x (zetaAction T (-x) u) = u := by
  constructor
  · funext n
    unfold zetaAction
    rw [(histories T x u n).1]
    simp [inverseZ]
  · have hp (n : ℕ) :
        (readState T x (zetaAction T (-x) u) n).1 = history T (-x) u n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        change -x * ((readState T x (zetaAction T (-x) u) n).1 +
            T n (zetaAction T (-x) u n -
              (readState T x (zetaAction T (-x) u) n).1)) =
          -x * (history T (-x) u n + T n (u n))
        rw [ih]
        simp [zetaAction]
    funext n
    unfold inverseZ
    rw [hp]
    simp [zetaAction]

/- This is the fraction-free identity for the paper's reduction:
   minusReduced acts by -K̄, with diagonal +1 and strict part -K/(X-1). -/
theorem reduced_characteristic (T : ℕ → A → A) (x : A) (u : ℕ → A) (n : ℕ) :
    characteristicAction T x u n - u n =
      (x - 1) * (u n - minusReduced T x u n) := by
  unfold characteristicAction zetaAction
  rw [(histories T x u n).2]
  unfold inverseZ minusReduced
  ring

def writeState (T : ℕ → A → A) (x : A) (b : ℕ → A) : ℕ → A × A
  | 0 => (0, 0)
  | n + 1 =>
    let s := writeState T x b n
    advance T x n s (b n + s.2)

def chowRow (T : ℕ → A → A) (x : A) (b : ℕ → A) (n : ℕ) : A :=
  b n + (writeState T x b n).2

private theorem read_after_write (T : ℕ → A → A) (x : A) (b : ℕ → A) (n : ℕ) :
    readState T x (chowRow T x b) n = writeState T x b n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [readState, writeState, ih, chowRow]

private theorem write_after_read (T : ℕ → A → A) (x : A) (u : ℕ → A) (n : ℕ) :
    writeState T x (minusReduced T x u) n = readState T x u n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [writeState, readState, ih, minusReduced]

theorem chow_inverse (T : ℕ → A → A) (x : A) (b : ℕ → A) :
    minusReduced T x (chowRow T x b) = b ∧
    chowRow T x (minusReduced T x b) = b := by
  constructor
  · funext n
    simp [minusReduced, read_after_write, chowRow]
  · funext n
    simp [chowRow, write_after_read, minusReduced]

end RowAlgebra

abbrev Poly := Polynomial ℤ
abbrev Values (P : Type*) := P → Poly

structure Grading (P : Type*) [PartialOrder P] [BoundedOrder P] where
  rank : P → ℕ
  bot_zero : rank ⊥ = 0
  strictMono : StrictMono rank
  cover_step : ∀ {s t : P}, s < t → (¬ ∃ w : P, s < w ∧ w < t) →
    rank t = rank s + 1

variable {P : Type*} [Fintype P] [PartialOrder P] [BoundedOrder P]

def layer (r : P → ℕ) (i : ℕ) (p : P) : Finset P :=
  Finset.univ.filter fun s => r s = i ∧ s < p

def pick {A : Type*} [AddCommMonoid A] (r : P → ℕ) (i : ℕ)
    (v : P → A) (p : P) : A :=
  ∑ s ∈ layer r i p, v s

private def pickHom {A : Type*} [AddCommGroup A] (r : P → ℕ) (i : ℕ) :
    (P → A) →+ (P → A) where
  toFun := pick r i
  map_zero' := by funext p; simp [pick]
  map_add' := by intro a b; funext p; simp [pick, Finset.sum_add_distrib]

def atom (P : Type*) [PartialOrder P] [BoundedOrder P] (p : P) : ℤ :=
  if p = ⊥ then 1 else 0

def liftZ (v : P → ℤ) (p : P) : Poly := C (v p)

def variableX (P : Type*) : Values P := fun _ => X

def unitRow (P : Type*) [Fintype P] [PartialOrder P] [BoundedOrder P] :
    ℕ → Values P
  | 0 => liftZ (atom P)
  | _ + 1 => 0

/- Bottom-to-top entry of -(K̄)⁻¹, independently of any flag formula. -/
def dualChow (g : Grading P) : Poly :=
  chowRow (pick g.rank) (variableX P) (unitRow P) (g.rank ⊤) ⊤

/- Rank sets are listed in decreasing order. `flagF g w p` counts
   chains strictly between bottom and p with exactly the ranks w. -/
def flagF (g : Grading P) : List ℕ → P → ℤ
  | [] => pick g.rank 0 (atom P)
  | i :: w => pick g.rank i (flagF g w)

theorem flagF_empty (g : Grading P) (p : P) (hp : ⊥ < p) :
    flagF g [] p = 1 := by
  classical
  simp [flagF, pick, atom, layer, g.bot_zero, hp, Finset.sum_ite_eq']

/- Each included rank has sign +1, each deleted rank sign -1:
   this enumerates all subflags with sign (-1)^(|S|-|T|). -/
def inclusion {A : Type*} [Sub A] : List ℕ → (List ℕ → A) → A
  | [], f => f []
  | i :: w, f => inclusion w (fun v => f (i :: v)) - inclusion w f

def flagH (g : Grading P) (w : List ℕ) : P → ℤ :=
  inclusion w (flagF g)

private theorem inclusion_map {A : Type*} {B : Type*}
    [AddCommGroup A] [AddCommGroup B] (L : A →+ B)
    (w : List ℕ) (f : List ℕ → A) :
    inclusion w (fun v => L (f v)) = L (inclusion w f) := by
  induction w generalizing f with
  | nil => rfl
  | cons i w ih =>
    simp only [inclusion, map_sub]
    exact congrArg₂ (fun a b : B => a - b) (ih (fun v => f (i :: v))) (ih f)

theorem flagH_cons (g : Grading P) (i : ℕ) (w : List ℕ) :
    flagH g (i :: w) = pick g.rank i (flagH g w) - flagH g w := by
  exact congrArg (fun v => v - flagH g w)
    (inclusion_map (pickHom g.rank i) w (flagF g))

/- A tiling by b and ab encodes a stable set S not containing the
   last position: its left halves of dominoes are S. The recorded
   ranks are Sᶜ, pairs = |S|, singles = n-2|S|. Building from the
   last tile enumerates these sets without testing all subsets. -/
structure TileTerm where
  ranks : List ℕ
  pairs : ℕ
  singles : ℕ

def adjoin (i d m : ℕ) (a : TileTerm) : TileTerm :=
  ⟨i :: a.ranks, a.pairs + d, a.singles + m⟩

def tiles : ℕ → List TileTerm
  | 0 => [⟨[], 0, 0⟩]
  | 1 => [⟨[1], 0, 1⟩]
  | n + 2 =>
    (tiles (n + 1)).map (adjoin (n + 2) 0 1) ++
      (tiles n).map (adjoin (n + 2) 1 0)

def scale (c : Poly) (v : Values P) : Values P :=
  (fun _ : P => c) * v

def termValue (g : Grading P) (a : TileTerm) : Values P :=
  scale (X ^ a.pairs * (1 + X) ^ a.singles) (liftZ (flagH g a.ranks))

private def gammaSum (g : Grading P) (n : ℕ) : Values P :=
  ((tiles n).map (termValue g)).sum

private def step (r : P → ℕ) (i : ℕ) (v : Values P) : Values P :=
  pick r i v - v

private theorem pick_lift (r : P → ℕ) (i : ℕ) (v : P → ℤ) :
    pick r i (liftZ v) = liftZ (pick r i v) := by
  funext p
  simp [pick, liftZ]

private theorem step_lift (r : P → ℕ) (i : ℕ) (v : P → ℤ) :
    step r i (liftZ v) = liftZ (pick r i v - v) := by
  rw [step, pick_lift]
  funext p
  simp [liftZ]

private theorem step_scale (r : P → ℕ) (i : ℕ) (c : Poly) (v : Values P) :
    step r i (scale c v) = scale c (step r i v) := by
  funext p
  simp [step, scale, pick, Finset.mul_sum, mul_sub]

private theorem step_add (r : P → ℕ) (i : ℕ) (v w : Values P) :
    step r i (v + w) = step r i v + step r i w := by
  funext p
  simp [step, pick, Finset.sum_add_distrib] <;> ring

private theorem scale_add (c : Poly) (v w : Values P) :
    scale c (v + w) = scale c v + scale c w :=
  mul_add _ _ _

private theorem term_adjoin (g : Grading P) (i d m : ℕ) (a : TileTerm) :
    termValue g (adjoin i d m a) =
      step g.rank i (scale (X ^ d * (1 + X) ^ m) (termValue g a)) := by
  simp only [termValue, adjoin, flagH_cons, step_scale, step_lift]
  funext p
  simp only [scale, Pi.mul_apply, pow_add] <;> ring

private theorem sum_adjoin (g : Grading P) (i d m : ℕ) (l : List TileTerm) :
    ((l.map (adjoin i d m)).map (termValue g)).sum =
      step g.rank i (scale (X ^ d * (1 + X) ^ m) ((l.map (termValue g)).sum)) := by
  induction l with
  | nil =>
    funext p
    simp [step, scale, pick]
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, term_adjoin, ih, scale_add, step_add]

private theorem gamma_zero (g : Grading P) :
    gammaSum g 0 = liftZ (flagF g []) := by
  funext p
  simp [gammaSum, tiles, termValue, flagH, inclusion, scale]

private theorem gamma_one (g : Grading P) :
    gammaSum g 1 = step g.rank 1 (scale (1 + X) (gammaSum g 0)) := by
  simpa [gammaSum, tiles, adjoin] using sum_adjoin g 1 0 1 (tiles 0)

private theorem gamma_two_more (g : Grading P) (n : ℕ) :
    gammaSum g (n + 2) = step g.rank (n + 2)
      (scale (1 + X) (gammaSum g (n + 1)) + scale X (gammaSum g n)) := by
  simp only [gammaSum, tiles, List.map_append, List.sum_append, sum_adjoin,
    pow_zero, pow_one, one_mul, mul_one, step_add]

private def previous (g : Grading P) : ℕ → Values P
  | 0 => 0
  | n + 1 => gammaSum g n

private theorem gamma_next (g : Grading P) (n : ℕ) :
    gammaSum g (n + 1) = step g.rank (n + 1)
      ((1 + variableX P) * gammaSum g n + variableX P * previous g n) := by
  cases n with
  | zero => simpa [previous, scale, variableX] using gamma_one g
  | succ n => exact gamma_two_more g n

/- The two registers of the actual incidence inverse are determined
   by the current and preceding stable-set expansions. -/
private theorem state_flags (g : Grading P) (n : ℕ) :
    writeState (pick g.rank) (variableX P) (unitRow P) (n + 1) =
      (-variableX P * (gammaSum g n + previous g n), gammaSum g n) := by
  induction n with
  | zero =>
    simp [writeState, advance, unitRow, previous, gamma_zero, flagF, pick_lift]
  | succ n ih =>
    let x := variableX P
    let u := gammaSum g n
    let v := previous g n
    let T := pick (A := Poly) g.rank (n + 1)
    have h : 0 + u - (-x * (u + v)) = (1 + x) * u + x * v := by ring
    have k : gammaSum g (n + 1) =
        T ((1 + x) * u + x * v) - ((1 + x) * u + x * v) := gamma_next g n
    rw [writeState, ih]
    change
      (-x * (-x * (u + v) + T (0 + u - (-x * (u + v)))),
        -x * (u + v) + T (0 + u - (-x * (u + v))) - u) =
      (-x * (gammaSum g (n + 1) + u), gammaSum g (n + 1))
    rw [h, k]
    apply Prod.ext <;> dsimp only <;> ring

theorem dualChow_from_flags (g : Grading P) {n : ℕ} (hr : g.rank ⊤ = n + 1) :
    dualChow g = (((tiles n).map (termValue g)).sum) (⊤ : P) := by
  unfold dualChow
  rw [hr]
  unfold chowRow
  rw [state_flags]
  simp [unitRow, gammaSum]

theorem dualChow_rank_five (g : Grading P) (hr : g.rank ⊤ = 5) :
    dualChow g =
      C (flagH g [4, 3, 2, 1] ⊤) * (1 + X) ^ 4 +
      C (flagH g [4, 3, 2] ⊤ + flagH g [4, 3, 1] ⊤ + flagH g [4, 2, 1] ⊤) *
        X * (1 + X) ^ 2 +
      C (flagH g [4, 2] ⊤) * X ^ 2 := by
  rw [dualChow_from_flags g (n := 4) hr]
  simp [tiles, adjoin, termValue, scale, liftZ] <;> ring

end

end DualChowFlags

#print axioms DualChowFlags.history_formula
#print axioms DualChowFlags.weightedZeta_inverse
#print axioms DualChowFlags.reduced_characteristic
#print axioms DualChowFlags.chow_inverse
#print axioms DualChowFlags.flagF_empty
#print axioms DualChowFlags.flagH_cons
#print axioms DualChowFlags.dualChow_from_flags
#print axioms DualChowFlags.dualChow_rank_five
```

The file derives the stable-set flag expansion from the negative reduced-kernel inverse and specializes it to all three rank-five gamma coefficients; compilation was not verified here.

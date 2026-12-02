import Mathlib

/-!
# Daga and Ramu (arXiv:2611.28727v1), Section 11.1, problem (4): the setting

Page 31, problem (4): "For every m, find a learner for Int_m that makes at most Ldim(Int_m)
mistakes against every adversary and, on a uniformly random target presented in uniformly random
order, no more mistakes on average than the natural learner."

The domain [m] = {1, …, m} is represented by `Fin m` = {0, …, m − 1} (a relabelling by x ↦ x − 1,
which preserves order, so intervals go to intervals).
-/

namespace LearnerMean

/-- A hypothesis on the domain: a labelling of the points by 0/1 (`false`/`true`). -/
abbrev Hyp (m : ℕ) := Fin m → Bool

/-- The interval {a, a+1, …, b} as a labelling. -/
def interval {m : ℕ} (a b : ℕ) : Hyp m := fun x => decide (a ≤ x.val ∧ x.val ≤ b)

/-- Page 2: "Int_m = {∅} ∪ {{a, a + 1, …, b} : 1 ≤ a ≤ b ≤ m}". -/
def intervals (m : ℕ) : Finset (Hyp m) :=
  insert (fun _ => false)
    (((Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 ≤ p.2)).image
      (fun p => interval p.1.val p.2.val))

/-- H^b_x = {h ∈ H : h(x) = b} (page 9). -/
def restrict {m : ℕ} (H : Finset (Hyp m)) (x : Fin m) (b : Bool) : Finset (Hyp m) :=
  H.filter (fun h => h x = b)

/-- `Shatters H d` is "Ldim(H) ≥ d" in the recursive characterisation of Fact 7 (page 9):
Ldim(H) ≥ d + 1 iff some point x has H⁰ₓ, H¹ₓ ≠ ∅ with Ldim(H⁰ₓ) ≥ d and Ldim(H¹ₓ) ≥ d; and
Ldim(H) ≥ 0 iff H ≠ ∅ (Fact 7(ii): Ldim(H) = 0 when |H| = 1). -/
def Shatters {m : ℕ} : Finset (Hyp m) → ℕ → Prop
  | H, 0 => H.Nonempty
  | H, d + 1 => ∃ x : Fin m, Shatters (restrict H x false) d ∧ Shatters (restrict H x true) d

instance decShatters {m : ℕ} : ∀ (H : Finset (Hyp m)) (d : ℕ), Decidable (Shatters H d)
  | H, 0 => inferInstanceAs (Decidable H.Nonempty)
  | H, d + 1 =>
    haveI : ∀ x : Fin m, Decidable (Shatters (restrict H x false) d ∧
        Shatters (restrict H x true) d) := fun _ =>
      @instDecidableAnd _ _ (decShatters _ d) (decShatters _ d)
    inferInstanceAs (Decidable (∃ x : Fin m, Shatters (restrict H x false) d ∧
        Shatters (restrict H x true) d))

/-- The Littlestone dimension: the largest d with Ldim(H) ≥ d (a class on m points has
Littlestone dimension at most m, since every split uses a new point). -/
def ldim {m : ℕ} (H : Finset (Hyp m)) : ℕ := Nat.findGreatest (fun d => Shatters H d) m

/-- A deterministic online learner: given the labelled examples seen so far (most recent first)
and the next point, it predicts a label. -/
def Learner (m : ℕ) := List (Fin m × Bool) → Fin m → Bool

/-- Mistakes of learner `L` on the target `h` when the points `xs` arrive in this order, starting
from the history `hist`. After each prediction the true label h(x) is revealed. -/
def mistakesFrom {m : ℕ} (L : Learner m) (h : Hyp m) : List (Fin m × Bool) → List (Fin m) → ℕ
  | _, [] => 0
  | hist, x :: xs => (if L hist x = h x then 0 else 1) + mistakesFrom L h ((x, h x) :: hist) xs

/-- Mistakes of `L` on target `h` and the stream `xs`, from the empty history. -/
def mistakes {m : ℕ} (L : Learner m) (h : Hyp m) (xs : List (Fin m)) : ℕ := mistakesFrom L h [] xs

/-- "makes at most d mistakes against every adversary". The adversary presents points, never one
twice (page 9), and answers each with a label consistent with some member of Int_m. For a
deterministic learner every such play is the run of the learner on the target that the final
labels agree with, on the sequence of presented points; so the bound is: for every target in
Int_m and every duplicate-free sequence of points, at most d mistakes. -/
def MistakeBound {m : ℕ} (L : Learner m) (d : ℕ) : Prop :=
  ∀ h ∈ intervals m, ∀ xs : List (Fin m), xs.Nodup → mistakes L h xs ≤ d

/-- Page 21: "the target is drawn uniformly from Int_m, including the empty interval, and the
points of [m] arrive in uniformly random order". The mean number of mistakes: the average over
targets h ∈ Int_m and permutations σ of the domain, the points arriving as σ(0), σ(1), …. -/
noncomputable def mean {m : ℕ} (L : Learner m) : ℚ :=
  (∑ h ∈ intervals m, ∑ σ : Equiv.Perm (Fin m), (mistakes L h (List.ofFn σ) : ℚ)) /
    ((intervals m).card * (Nat.factorial m) : ℚ)

/-- The label of `x` in the history, if `x` has been seen. -/
def lookup {m : ℕ} : List (Fin m × Bool) → Fin m → Option Bool
  | [], _ => none
  | (z, y) :: hist, x => if z = x then some y else lookup hist x

/-- The natural learner (page 21): "The natural learner predicts 0 until the first positive
example. After it, the learner predicts 1 between the smallest and the largest positive seen and
0 where no remaining interval reaches; on either side of the positives it predicts 1 exactly when
more than half of the remaining candidates for that endpoint put the point inside the interval."
For a point left of the positives, the remaining candidates for the left endpoint are the a ≤ lo
with no negative example in [a, lo], and such an a puts x inside exactly when a ≤ x (symmetrically
on the right). A point already seen gets its seen label (the adversary never repeats a point, so
this case does not arise on the streams considered). -/
def natural (m : ℕ) : Learner m := fun hist x =>
  match lookup hist x with
  | some y => y
  | none =>
    let pos := (hist.filter (fun e => e.2)).map (fun e => e.1.val)
    let neg := (hist.filter (fun e => !e.2)).map (fun e => e.1.val)
    match pos.min?, pos.max? with
    | some lo, some hi =>
      if lo ≤ x.val ∧ x.val ≤ hi then true
      else if x.val < lo then
        let cands := (List.range m).filter (fun a => a ≤ lo ∧ neg.all (fun n => !(a ≤ n ∧ n ≤ lo)))
        decide (cands.length < 2 * (cands.filter (fun a => a ≤ x.val)).length)
      else
        let cands := (List.range m).filter (fun b => hi ≤ b ∧ neg.all (fun n => !(hi ≤ n ∧ n ≤ b)))
        decide (cands.length < 2 * (cands.filter (fun b => x.val ≤ b)).length)
    | _, _ => false

/-- Problem (4) at one m: some learner makes at most Ldim(Int_m) mistakes against every adversary
and has mean at most that of the natural learner. -/
def Problem4At (m : ℕ) : Prop :=
  ∃ L : Learner m, MistakeBound L (ldim (intervals m)) ∧ mean L ≤ mean (natural m)

/-- Problem (4): "For every m, find a learner …", read as the claim that one exists for every m. -/
def Problem4 : Prop := ∀ m : ℕ, Problem4At m

end LearnerMean


/-!
# The abstract dynamic program, as integer totals (kernel-evaluable version 2)
-/

namespace LearnerMean.DP

def fact : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def postMoves (kL kR : ℕ) : List (ℕ × ℕ × Bool × (ℕ × ℕ) × (ℕ × ℕ)) :=
  ((List.range kL).map fun j =>
      ((j + 1) * (kR + 1), (kL - j) * (kR + 1), decide (kL + 1 < 2 * (j + 1)),
        (j, kR), (kL - (j + 1), kR))) ++
  ((List.range kR).map fun j =>
      ((j + 1) * (kL + 1), (kR - j) * (kL + 1), decide (kR + 1 < 2 * (j + 1)),
        (kL, j), (kL, kR - (j + 1))))

def ins (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | b :: t => if a ≤ b then a :: b :: t else b :: ins a t

def splitGap (g : List ℕ) (L i : ℕ) : List ℕ :=
  let r := g.erase L
  let r := if i - 1 = 0 then r else ins (i - 1) r
  if L - i = 0 then r else ins (L - i) r

def vPre (g : List ℕ) : ℕ := 1 + (g.map fun L => L * (L + 1) / 2).sum

def preMoves (g : List ℕ) : List (ℕ × ℕ × (ℕ × ℕ) × List ℕ) :=
  g.flatMap fun L => (List.range L).map fun j =>
    ((j + 1) * (L - j), vPre g - (j + 1) * (L - j), (j, L - (j + 1)), splitGap g L (j + 1))

/-- ascending lists of parts ≥ lo summing to n with at most len parts (fuel f ≥ n) -/
def gen : ℕ → ℕ → ℕ → ℕ → List (List ℕ)
  | _, 0, _, _ => [[]]
  | 0, _ + 1, _, _ => []
  | _, _ + 1, _, 0 => []
  | f + 1, n + 1, lo, len + 1 =>
    (List.range (n + 2)).flatMap fun p =>
      if lo ≤ p ∧ 0 < p then (gen f (n + 1 - p) p len).map (p :: ·) else []

/-- pre states with gap sum s that can occur below the root [m]: at most m + 1 - s parts -/
def preStates (m s : ℕ) : List (List ℕ) := gen s s 1 (m + 1 - s)

/-- numeric key of an ascending list -/
def key (g : List ℕ) : ℕ := g.foldl (fun acc a => acc * 64 + a) 0

/-- Nat-keyed lookup -/
def lkN {β : Type} : List (ℕ × β) → ℕ → β → β
  | [], _, d => d
  | (a, b) :: t, x, d => if a = x then b else lkN t x d

/-! ## natural learner -/

/-- post table: entry k is the list over kL = 0..k of the total for (kL, k - kL) -/
def postNatVal (t : List (List ℕ)) (kL kR : ℕ) : ℕ :=
  let k := kL + kR
  let get := fun (c : ℕ × ℕ) => (t.getD (c.1 + c.2) []).getD c.1 0
  (postMoves kL kR).foldl (fun acc mv =>
    match mv with
    | (wIn, wOut, pr, cIn, cOut) =>
      acc + (if pr then wOut else wIn) * fact (k - 1)
        + get cIn * (fact (k - 1) / fact (cIn.1 + cIn.2))
        + get cOut * (fact (k - 1) / fact (cOut.1 + cOut.2))) 0

def postNatTab : ℕ → List (List ℕ)
  | 0 => [[0]]
  | n + 1 =>
    let t := postNatTab n
    t ++ [(List.range (n + 2)).map (fun kL => postNatVal t kL (n + 1 - kL))]

def preNatVal (tp : List (List ℕ)) (t : List (ℕ × ℕ)) (g : List ℕ) : ℕ :=
  let k := g.sum
  (preMoves g).foldl (fun acc mv =>
    match mv with
    | (wIn, _, cIn, cOut) =>
      acc + wIn * fact (k - 1)
        + (tp.getD (cIn.1 + cIn.2) []).getD cIn.1 0 * (fact (k - 1) / fact (cIn.1 + cIn.2))
        + lkN t (key cOut) 0) 0

/-- natural totals for the pre states with gap sum s -/
def preNatTab (m : ℕ) (tp : List (List ℕ)) : ℕ → List (ℕ × ℕ)
  | 0 => [(key [], 0)]
  | s + 1 =>
    let t := preNatTab m tp s
    (preStates m (s + 1)).map fun g => (key g, preNatVal tp t g)

def natRoot (m : ℕ) : ℕ := lkN (preNatTab m (postNatTab m) m) (key [m]) 0

/-! ## constrained optimum, budgets 0..B, all budgets at once -/

def addOpt : Option ℕ → Option ℕ → Option ℕ
  | some a, some b => some (a + b)
  | _, _ => none

def minOpt : Option ℕ → Option ℕ → Option ℕ
  | some a, some b => some (min a b)
  | some a, none => some a
  | none, b => b

/-- per-move cost vector over budgets b = 0..B: predict 1 (mistake when outside) or 0 -/
def moveVec (B k wIn wOut : ℕ) (vIn vOut : List (Option ℕ)) (sIn sOut : ℕ) : List (Option ℕ) :=
  (List.range (B + 1)).map fun b =>
    if b = 0 then none else
    let p1 := match vIn.getD b none, vOut.getD (b - 1) none with
      | some x, some y => some (wOut * fact (k - 1) + x * sIn + y * sOut)
      | _, _ => none
    let p0 := match vIn.getD (b - 1) none, vOut.getD b none with
      | some x, some y => some (wIn * fact (k - 1) + x * sIn + y * sOut)
      | _, _ => none
    minOpt p0 p1

def addVec : List (Option ℕ) → List (Option ℕ) → List (Option ℕ)
  | a :: s, b :: t => addOpt a b :: addVec s t
  | _, _ => []

def zeroVec (B : ℕ) : List (Option ℕ) := (List.range (B + 1)).map fun _ => some 0

def postOptVal (B : ℕ) (t : List (List (List (Option ℕ)))) (kL kR : ℕ) : List (Option ℕ) :=
  let k := kL + kR
  let get := fun (c : ℕ × ℕ) => (t.getD (c.1 + c.2) []).getD c.1 []
  (postMoves kL kR).foldl (fun acc mv =>
    match mv with
    | (wIn, wOut, _, cIn, cOut) =>
      addVec acc (moveVec B k wIn wOut (get cIn) (get cOut)
        (fact (k - 1) / fact (cIn.1 + cIn.2)) (fact (k - 1) / fact (cOut.1 + cOut.2)))) (zeroVec B)

def postOptTab (B : ℕ) : ℕ → List (List (List (Option ℕ)))
  | 0 => [[zeroVec B]]
  | n + 1 =>
    let t := postOptTab B n
    t ++ [(List.range (n + 2)).map (fun kL => postOptVal B t kL (n + 1 - kL))]

def preOptVal (B : ℕ) (tp : List (List (List (Option ℕ)))) (t : List (ℕ × List (Option ℕ)))
    (g : List ℕ) : List (Option ℕ) :=
  let k := g.sum
  (preMoves g).foldl (fun acc mv =>
    match mv with
    | (wIn, wOut, cIn, cOut) =>
      addVec acc (moveVec B k wIn wOut ((tp.getD (cIn.1 + cIn.2) []).getD cIn.1 [])
        (lkN t (key cOut) []) (fact (k - 1) / fact (cIn.1 + cIn.2)) 1)) (zeroVec B)

def preOptTab (m B : ℕ) (tp : List (List (List (Option ℕ)))) : ℕ → List (ℕ × List (Option ℕ))
  | 0 => [(key [], zeroVec B)]
  | s + 1 =>
    let t := preOptTab m B tp s
    (preStates m (s + 1)).map fun g => (key g, preOptVal B tp t g)

def optRoot (m B : ℕ) : Option ℕ :=
  (lkN (preOptTab m B (postOptTab B m) m) (key [m]) []).getD B none


/-! ## Literal tables produced at elaboration time

`#lit_def name : T := e` evaluates `e` with Lean's evaluator while elaborating this file and adds the
definition `name : T := v`, where `v` is the resulting value written out as a literal term (`ToExpr`).
No proof relies on the evaluator: every table is checked against the DP recursion by `decide +kernel`
in the level theorems below, so a wrong literal would make those theorems fail. -/

section LitGen
open Lean Elab Command Term Meta

unsafe def mkLitDefUnsafe (α : Type) [ToExpr α] (name : Name) (tyStx valStx : Syntax) :
    CommandElabM Unit := do
  let ns ← getCurrNamespace
  let (ty, val) ← liftTermElabM do
    let ty := toTypeExpr α
    let v : α ← evalTerm α ty valStx
    pure (ty, toExpr v)
  liftCoreM <| addAndCompile <| .defnDecl
    { name := ns ++ name, levelParams := [], type := ty, value := val,
      hints := .abbrev, safety := .safe }

@[implemented_by mkLitDefUnsafe]
opaque mkLitDef (α : Type) [ToExpr α] (name : Name) (tyStx valStx : Syntax) : CommandElabM Unit

elab "#lit_def_LLN " id:ident " := " v:term : command => do
  mkLitDef (List (List ℕ)) id.getId (← `(List (List ℕ))) v
elab "#lit_def_LPN " id:ident " := " v:term : command => do
  mkLitDef (List (ℕ × ℕ)) id.getId (← `(List (ℕ × ℕ))) v
elab "#lit_def_LLLO " id:ident " := " v:term : command => do
  mkLitDef (List (List (List (Option ℕ)))) id.getId (← `(List (List (List (Option ℕ))))) v
elab "#lit_def_LPLO " id:ident " := " v:term : command => do
  mkLitDef (List (ℕ × List (Option ℕ))) id.getId (← `(List (ℕ × List (Option ℕ)))) v

end LitGen


#lit_def_LLN postNatLit := postNatTab 24
#lit_def_LPN preNatLit0 := preNatTab 24 (postNatTab 24) 0
#lit_def_LPN preNatLit1 := preNatTab 24 (postNatTab 24) 1
#lit_def_LPN preNatLit2 := preNatTab 24 (postNatTab 24) 2
#lit_def_LPN preNatLit3 := preNatTab 24 (postNatTab 24) 3
#lit_def_LPN preNatLit4 := preNatTab 24 (postNatTab 24) 4
#lit_def_LPN preNatLit5 := preNatTab 24 (postNatTab 24) 5
#lit_def_LPN preNatLit6 := preNatTab 24 (postNatTab 24) 6
#lit_def_LPN preNatLit7 := preNatTab 24 (postNatTab 24) 7
#lit_def_LPN preNatLit8 := preNatTab 24 (postNatTab 24) 8
#lit_def_LPN preNatLit9 := preNatTab 24 (postNatTab 24) 9
#lit_def_LPN preNatLit10 := preNatTab 24 (postNatTab 24) 10
#lit_def_LPN preNatLit11 := preNatTab 24 (postNatTab 24) 11
#lit_def_LPN preNatLit12 := preNatTab 24 (postNatTab 24) 12
#lit_def_LPN preNatLit13 := preNatTab 24 (postNatTab 24) 13
#lit_def_LPN preNatLit14 := preNatTab 24 (postNatTab 24) 14
#lit_def_LPN preNatLit15 := preNatTab 24 (postNatTab 24) 15
#lit_def_LPN preNatLit16 := preNatTab 24 (postNatTab 24) 16
#lit_def_LPN preNatLit17 := preNatTab 24 (postNatTab 24) 17
#lit_def_LPN preNatLit18 := preNatTab 24 (postNatTab 24) 18
#lit_def_LPN preNatLit19 := preNatTab 24 (postNatTab 24) 19
#lit_def_LPN preNatLit20 := preNatTab 24 (postNatTab 24) 20
#lit_def_LPN preNatLit21 := preNatTab 24 (postNatTab 24) 21
#lit_def_LPN preNatLit22 := preNatTab 24 (postNatTab 24) 22
#lit_def_LPN preNatLit23 := preNatTab 24 (postNatTab 24) 23
#lit_def_LPN preNatLit24 := preNatTab 24 (postNatTab 24) 24
#lit_def_LLLO postOptLit := postOptTab 7 24
#lit_def_LPLO preOptLit0 := preOptTab 24 7 (postOptTab 7 24) 0
#lit_def_LPLO preOptLit1 := preOptTab 24 7 (postOptTab 7 24) 1
#lit_def_LPLO preOptLit2 := preOptTab 24 7 (postOptTab 7 24) 2
#lit_def_LPLO preOptLit3 := preOptTab 24 7 (postOptTab 7 24) 3
#lit_def_LPLO preOptLit4 := preOptTab 24 7 (postOptTab 7 24) 4
#lit_def_LPLO preOptLit5 := preOptTab 24 7 (postOptTab 7 24) 5
#lit_def_LPLO preOptLit6 := preOptTab 24 7 (postOptTab 7 24) 6
#lit_def_LPLO preOptLit7 := preOptTab 24 7 (postOptTab 7 24) 7
#lit_def_LPLO preOptLit8 := preOptTab 24 7 (postOptTab 7 24) 8
#lit_def_LPLO preOptLit9 := preOptTab 24 7 (postOptTab 7 24) 9
#lit_def_LPLO preOptLit10 := preOptTab 24 7 (postOptTab 7 24) 10
#lit_def_LPLO preOptLit11 := preOptTab 24 7 (postOptTab 7 24) 11
#lit_def_LPLO preOptLit12 := preOptTab 24 7 (postOptTab 7 24) 12
#lit_def_LPLO preOptLit13 := preOptTab 24 7 (postOptTab 7 24) 13
#lit_def_LPLO preOptLit14 := preOptTab 24 7 (postOptTab 7 24) 14
#lit_def_LPLO preOptLit15 := preOptTab 24 7 (postOptTab 7 24) 15
#lit_def_LPLO preOptLit16 := preOptTab 24 7 (postOptTab 7 24) 16
#lit_def_LPLO preOptLit17 := preOptTab 24 7 (postOptTab 7 24) 17
#lit_def_LPLO preOptLit18 := preOptTab 24 7 (postOptTab 7 24) 18
#lit_def_LPLO preOptLit19 := preOptTab 24 7 (postOptTab 7 24) 19
#lit_def_LPLO preOptLit20 := preOptTab 24 7 (postOptTab 7 24) 20
#lit_def_LPLO preOptLit21 := preOptTab 24 7 (postOptTab 7 24) 21
#lit_def_LPLO preOptLit22 := preOptTab 24 7 (postOptTab 7 24) 22
#lit_def_LPLO preOptLit23 := preOptTab 24 7 (postOptTab 7 24) 23
#lit_def_LPLO preOptLit24 := preOptTab 24 7 (postOptTab 7 24) 24

/-! ## DP semantics, generic part: lemmas about the DP code for arbitrary tables satisfying the level equations -/

/-- states that occur: ascending, positive parts, sum + length ≤ 25 -/
def ValidPre (g : List ℕ) : Prop := g.Pairwise (· ≤ ·) ∧ (∀ a ∈ g, 0 < a) ∧ g.sum + g.length ≤ 25

def ValidPost (kL kR : ℕ) : Prop := kL + kR ≤ 23

/-- one entry of `moveVec` (budget `b`), with the children's budget vectors as functions -/
def moveEntry (b k wIn wOut : ℕ) (fIn fOut : ℕ → Option ℕ) (sIn sOut : ℕ) : Option ℕ :=
  if b = 0 then none else
  minOpt
    (match fIn (b - 1), fOut b with
      | some x, some y => some (wIn * fact (k - 1) + x * sIn + y * sOut)
      | _, _ => none)
    (match fIn b, fOut (b - 1) with
      | some x, some y => some (wOut * fact (k - 1) + x * sIn + y * sOut)
      | _, _ => none)

/-! ### list utilities -/

theorem foldl_add_sum {α : Type} (F : ℕ → α → ℕ) (f : α → ℕ) (hF : ∀ acc x, F acc x = acc + f x) :
    ∀ (l : List α) (a : ℕ), l.foldl F a = a + (l.map f).sum := by
  intro l
  induction l with
  | nil => intro a; simp
  | cons x t ih => intro a; simp [List.foldl, hF, ih, Nat.add_assoc]

theorem foldl_ext {α β : Type} (F G : β → α → β) (h : ∀ acc x, F acc x = G acc x) (l : List α) (a : β) :
    l.foldl F a = l.foldl G a := by
  rw [show F = G from funext fun acc => funext fun x => h acc x]

theorem getD_map_range {α : Type} (f : ℕ → α) (n b : ℕ) (d : α) (hb : b < n) :
    ((List.range n).map f).getD b d = f b := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_range, hb]

theorem getD_mem_or {α : Type} (l : List α) (i : ℕ) (d : α) : l.getD i d = d ∨ l.getD i d ∈ l := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => left; simp
  | some v => right; simp only [Option.getD_some]; exact List.mem_of_getElem? h

theorem le_sum_of_mem' {g : List ℕ} {x : ℕ} (h : x ∈ g) : x ≤ g.sum := by
  have := (List.perm_cons_erase h).sum_eq
  simp only [List.sum_cons] at this
  omega

/-! ### insertion and splitGap -/

theorem ins_perm (a : ℕ) : ∀ l : List ℕ, (ins a l).Perm (a :: l)
  | [] => List.Perm.refl _
  | b :: t => by
    unfold ins
    split
    · exact List.Perm.refl _
    · exact ((ins_perm a t).cons b).trans (List.Perm.swap a b t)

theorem ins_sorted (a : ℕ) : ∀ l : List ℕ, l.Pairwise (· ≤ ·) → (ins a l).Pairwise (· ≤ ·)
  | [] => fun _ => by simp [ins]
  | b :: t => fun h => by
    unfold ins
    split
    · next hab =>
      refine List.Pairwise.cons ?_ h
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hab
      · exact le_trans hab (List.rel_of_pairwise_cons h hx)
    · next hab =>
      refine List.Pairwise.cons ?_ (ins_sorted a t h.of_cons)
      intro x hx
      rcases List.mem_cons.1 ((ins_perm a t).mem_iff.1 hx) with rfl | hx
      · omega
      · exact List.rel_of_pairwise_cons h hx

/-- facts about a list `r` that are preserved by `ins a` with `0 < a` -/
theorem ins_props (a : ℕ) (r : List ℕ) :
    (ins a r).sum = a + r.sum ∧ (ins a r).length = r.length + 1 ∧ (∀ x ∈ ins a r, x = a ∨ x ∈ r) := by
  have hp := ins_perm a r
  refine ⟨by simpa using hp.sum_eq, by simpa using hp.length_eq, fun x hx => ?_⟩
  exact List.mem_cons.1 (hp.mem_iff.1 hx)

theorem insIf_props (a : ℕ) (r : List ℕ) (hr : r.Pairwise (· ≤ ·)) :
    (if a = 0 then r else ins a r).sum = a + r.sum ∧
    (if a = 0 then r else ins a r).length ≤ r.length + 1 ∧
    (if a = 0 then r else ins a r).Pairwise (· ≤ ·) ∧
    (∀ x ∈ (if a = 0 then r else ins a r), x ∈ r ∨ (x = a ∧ 0 < x)) := by
  split_ifs with h
  · exact ⟨by omega, by omega, hr, fun x hx => Or.inl hx⟩
  · obtain ⟨a1, a2, a3⟩ := ins_props a r
    refine ⟨a1, by omega, ins_sorted a r hr, fun x hx => ?_⟩
    rcases a3 x hx with rfl | hx
    · exact Or.inr ⟨rfl, by omega⟩
    · exact Or.inl hx

theorem splitGap_props (g : List ℕ) (L i : ℕ) (hL : L ∈ g) (hg : g.Pairwise (· ≤ ·)) :
    (splitGap g L i).sum + L = g.sum + (i - 1) + (L - i) ∧
    (splitGap g L i).length ≤ g.length + 1 ∧
    (splitGap g L i).Pairwise (· ≤ ·) ∧
    (∀ x ∈ splitGap g L i, x ∈ g ∨ (x = i - 1 ∧ 0 < x) ∨ (x = L - i ∧ 0 < x)) := by
  have hp := List.perm_cons_erase hL
  have hs : g.sum = L + (g.erase L).sum := by simpa using hp.sum_eq
  have hlen : g.length = (g.erase L).length + 1 := by simpa using hp.length_eq
  have hsort : (g.erase L).Pairwise (· ≤ ·) := hg.sublist (by apply List.erase_sublist)
  have hmem : ∀ x ∈ g.erase L, x ∈ g := fun x hx => List.mem_of_mem_erase hx
  have e : splitGap g L i = if L - i = 0 then (if i - 1 = 0 then g.erase L else ins (i - 1) (g.erase L))
      else ins (L - i) (if i - 1 = 0 then g.erase L else ins (i - 1) (g.erase L)) := rfl
  obtain ⟨a1, a2, a3, a4⟩ := insIf_props (i - 1) (g.erase L) hsort
  obtain ⟨b1, b2, b3, b4⟩ := insIf_props (L - i) _ a3
  rw [e]
  refine ⟨by omega, by omega, b3, fun x hx => ?_⟩
  rcases b4 x hx with hx | hx
  · rcases a4 x hx with hx | hx
    · exact Or.inl (hmem x hx)
    · exact Or.inr (Or.inl hx)
  · exact Or.inr (Or.inr hx)

/-! ### moves -/

theorem mem_preMoves {g : List ℕ} {mv : ℕ × ℕ × (ℕ × ℕ) × List ℕ} (h : mv ∈ preMoves g) :
    ∃ L ∈ g, ∃ j < L, mv = ((j + 1) * (L - j), vPre g - (j + 1) * (L - j), (j, L - (j + 1)),
      splitGap g L (j + 1)) := by
  unfold preMoves at h
  simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h
  obtain ⟨L, hL, j, hj, rfl⟩ := h
  exact ⟨L, hL, j, hj, rfl⟩

theorem mem_postMoves {kL kR : ℕ} {mv : ℕ × ℕ × Bool × (ℕ × ℕ) × (ℕ × ℕ)} (h : mv ∈ postMoves kL kR) :
    (∃ j < kL, mv = ((j + 1) * (kR + 1), (kL - j) * (kR + 1), decide (kL + 1 < 2 * (j + 1)),
        (j, kR), (kL - (j + 1), kR))) ∨
    (∃ j < kR, mv = ((j + 1) * (kL + 1), (kR - j) * (kL + 1), decide (kR + 1 < 2 * (j + 1)),
        (kL, j), (kL, kR - (j + 1)))) := by
  unfold postMoves at h
  simp only [List.mem_append, List.mem_map, List.mem_range] at h
  rcases h with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · exact Or.inl ⟨j, hj, rfl⟩
  · exact Or.inr ⟨j, hj, rfl⟩

theorem validPre_sum_le {g : List ℕ} (hg : ValidPre g) : g.sum ≤ 24 := by
  obtain ⟨_, hpos, h⟩ := hg
  cases g with
  | nil => simp
  | cons a t => simp only [List.length_cons] at h; omega

/-- the pre child of a pre move has gap sum one less -/
theorem preMove_sum {g : List ℕ} (hg : ValidPre g) {mv : ℕ × ℕ × (ℕ × ℕ) × List ℕ} (h : mv ∈ preMoves g) :
    mv.2.2.2.sum = g.sum - 1 ∧ mv.2.2.1.1 + mv.2.2.1.2 + 1 ≤ g.sum := by
  obtain ⟨L, hL, j, hj, rfl⟩ := mem_preMoves h
  obtain ⟨h1, -, -, -⟩ := splitGap_props g L (j + 1) hL hg.1
  have := le_sum_of_mem' hL
  dsimp only
  omega

theorem V1_root : ValidPre [24] := by
  refine ⟨?_, ?_, ?_⟩ <;> simp

theorem V1_pre {g : List ℕ} (hg : ValidPre g) {mv : ℕ × ℕ × (ℕ × ℕ) × List ℕ} (h : mv ∈ preMoves g) :
    ValidPre mv.2.2.2 ∧ ValidPost mv.2.2.1.1 mv.2.2.1.2 := by
  have hle := validPre_sum_le hg
  obtain ⟨L, hL, j, hj, rfl⟩ := mem_preMoves h
  obtain ⟨h1, h2, h3, h4⟩ := splitGap_props g L (j + 1) hL hg.1
  have hLs := le_sum_of_mem' hL
  have hpos := hg.2.1
  have h5 := hg.2.2
  have hLpos := hpos L hL
  show ValidPre (splitGap g L (j + 1)) ∧ ValidPost j (L - (j + 1))
  refine ⟨⟨h3, fun x hx => ?_, by omega⟩, by unfold ValidPost; omega⟩
  rcases h4 x hx with hx | ⟨-, hx⟩ | ⟨-, hx⟩
  · exact hpos x hx
  · exact hx
  · exact hx

theorem V1_post {kL kR : ℕ} (hk : ValidPost kL kR) {mv : ℕ × ℕ × Bool × (ℕ × ℕ) × (ℕ × ℕ)}
    (h : mv ∈ postMoves kL kR) :
    ValidPost mv.2.2.2.1.1 mv.2.2.2.1.2 ∧ ValidPost mv.2.2.2.2.1 mv.2.2.2.2.2 := by
  unfold ValidPost at *
  rcases mem_postMoves h with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ <;> (dsimp only; omega)

/-! ### the state generator and keys -/

theorem gen_complete : ∀ (f n lo len : ℕ) (g : List ℕ), g.Pairwise (· ≤ ·) → (∀ x ∈ g, lo ≤ x ∧ 0 < x) →
    g.sum = n → g.length ≤ len → n ≤ f → g ∈ gen f n lo len := by
  intro f
  induction f with
  | zero =>
    intro n lo len g _ hpos hs _ hf
    cases g with
    | nil => simp at hs; subst hs; simp [gen]
    | cons p t =>
      have := (hpos p (by simp)).2
      simp only [List.sum_cons] at hs
      omega
  | succ f ih =>
    intro n lo len g hsort hpos hs hlen hf
    cases g with
    | nil => simp at hs; subst hs; simp [gen]
    | cons p t =>
      have hp := hpos p (by simp)
      simp only [List.sum_cons] at hs
      simp only [List.length_cons] at hlen
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      obtain ⟨len', rfl⟩ : ∃ len', len = len' + 1 := ⟨len - 1, by omega⟩
      rw [gen, List.mem_flatMap]
      refine ⟨p, List.mem_range.2 (by omega), ?_⟩
      rw [if_pos ⟨hp.1, hp.2⟩]
      refine List.mem_map.2 ⟨t, ih _ _ _ t hsort.of_cons ?_ ?_ ?_ ?_, rfl⟩
      · intro x hx
        exact ⟨List.rel_of_pairwise_cons hsort hx, (hpos x (by simp [hx])).2⟩
      · omega
      · omega
      · omega

theorem gen_sound : ∀ (f n lo len : ℕ) (g : List ℕ), g ∈ gen f n lo len → g.sum = n ∧ ∀ x ∈ g, 0 < x := by
  intro f
  induction f with
  | zero =>
    intro n lo len g h
    cases n with
    | zero => simp [gen] at h; subst h; simp
    | succ n => simp [gen] at h
  | succ f ih =>
    intro n lo len g h
    cases n with
    | zero => simp [gen] at h; subst h; simp
    | succ n =>
      cases len with
      | zero => simp [gen] at h
      | succ len =>
        rw [gen, List.mem_flatMap] at h
        obtain ⟨p, hp, h⟩ := h
        rw [List.mem_range] at hp
        split_ifs at h with hc
        · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
          obtain ⟨h1, h2⟩ := ih _ _ _ t ht
          refine ⟨by simp only [List.sum_cons, h1]; omega, ?_⟩
          intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact hc.2
          · exact h2 x hx
        · simp at h

theorem mem_preStates {g : List ℕ} (hg : ValidPre g) : g ∈ preStates 24 g.sum := by
  have hle := validPre_sum_le hg
  obtain ⟨h1, h2, h3⟩ := hg
  unfold preStates
  exact gen_complete _ _ _ _ g h1 (fun x hx => ⟨h2 x hx, h2 x hx⟩) rfl (by omega) le_rfl

theorem sound_preStates {s : ℕ} {g : List ℕ} (h : g ∈ preStates 24 s) : g.sum = s ∧ ∀ x ∈ g, 0 < x :=
  gen_sound _ _ _ _ g h

def keyR : List ℕ → ℕ
  | [] => 0
  | a :: t => keyR t * 64 + a

theorem keyR_eq : ∀ l : List ℕ, l.foldr (fun x y => y * 64 + x) 0 = keyR l
  | [] => rfl
  | a :: t => by simp [keyR, keyR_eq t]

theorem key_eq_keyR (g : List ℕ) : key g = keyR g.reverse := by
  unfold key
  rw [List.foldl_eq_foldr_reverse]
  exact keyR_eq _

theorem keyR_inj : ∀ a b : List ℕ, (∀ x ∈ a, 0 < x ∧ x < 64) → (∀ x ∈ b, 0 < x ∧ x < 64) →
    keyR a = keyR b → a = b
  | [], [], _, _, _ => rfl
  | [], y :: u, _, hb, h => by
    have := hb y (by simp)
    simp only [keyR] at h
    omega
  | x :: t, [], ha, _, h => by
    have := ha x (by simp)
    simp only [keyR] at h
    omega
  | x :: t, y :: u, ha, hb, h => by
    have hx := ha x (by simp)
    have hy := hb y (by simp)
    simp only [keyR] at h
    have h1 : x = y := by omega
    have h2 : keyR t = keyR u := by omega
    rw [h1, keyR_inj t u (fun z hz => ha z (by simp [hz])) (fun z hz => hb z (by simp [hz])) h2]

theorem key_inj {a b : List ℕ} (ha : ∀ x ∈ a, 0 < x ∧ x < 64) (hb : ∀ x ∈ b, 0 < x ∧ x < 64)
    (h : key a = key b) : a = b := by
  rw [key_eq_keyR, key_eq_keyR] at h
  have := keyR_inj a.reverse b.reverse (fun x hx => ha x (List.mem_reverse.1 hx))
    (fun x hx => hb x (List.mem_reverse.1 hx)) h
  exact List.reverse_inj.1 this

theorem lkN_map {β : Type} (F : List ℕ → β) (d : β) (c : List ℕ) :
    ∀ L : List (List ℕ), c ∈ L → (∀ g ∈ L, key g = key c → g = c) →
      lkN (L.map fun g => (key g, F g)) (key c) d = F c
  | [], h, _ => by simp at h
  | g :: t, h, hinj => by
    simp only [List.map_cons, lkN]
    by_cases hk : key g = key c
    · rw [if_pos hk, hinj g (by simp) hk]
    · rw [if_neg hk]
      have hc : c ∈ t := by
        rcases List.mem_cons.1 h with h | h
        · subst h; exact absurd rfl hk
        · exact h
      exact lkN_map F d c t hc (fun g' hg' => hinj g' (by simp [hg']))

theorem lkN_mem {β : Type} (x : ℕ) (d : β) : ∀ L : List (ℕ × β), lkN L x d = d ∨ ∃ p ∈ L, lkN L x d = p.2
  | [] => Or.inl rfl
  | (a, b) :: t => by
    simp only [lkN]
    by_cases h : a = x
    · rw [if_pos h]; exact Or.inr ⟨(a, b), by simp, rfl⟩
    · rw [if_neg h]
      rcases lkN_mem x d t with h' | ⟨p, hp, h'⟩
      · exact Or.inl h'
      · exact Or.inr ⟨p, by simp [hp], h'⟩

/-- looking up a valid state in a level table built over `preStates 24 g.sum` -/
theorem lkN_preStates {β : Type} (F : List ℕ → β) (d : β) {g : List ℕ} (hg : ValidPre g) :
    lkN ((preStates 24 g.sum).map fun c => (key c, F c)) (key g) d = F g := by
  have hle := validPre_sum_le hg
  apply lkN_map F d g _ (mem_preStates hg)
  intro c hc hk
  obtain ⟨hs, hpos⟩ := sound_preStates hc
  refine key_inj (fun x hx => ⟨hpos x hx, ?_⟩) (fun x hx => ⟨hg.2.1 x hx, ?_⟩) hk
  · have := le_sum_of_mem' hx; omega
  · have := le_sum_of_mem' hx; omega

/-! ### natural tables -/

section Nat
variable (TP : List (List ℕ)) (TN : ℕ → List (ℕ × ℕ))

def natPostT (kL kR : ℕ) : ℕ := (TP.getD (kL + kR) []).getD kL 0

def natPreT (g : List ℕ) : ℕ := lkN (TN g.sum) (key g) 0

def PostNatOK : Prop :=
  ∀ n < 25, (List.range (n + 1)).map (fun kL => postNatVal TP kL (n - kL)) = TP.getD n []

def PreNatOK : Prop :=
  ∀ s, 0 < s → s ≤ 24 → (preStates 24 s).map (fun g => (key g, preNatVal TP (TN (s - 1)) g)) = TN s

theorem natPostT_eq (hP : PostNatOK TP) {kL kR : ℕ} (h : kL + kR < 25) :
    natPostT TP kL kR = postNatVal TP kL kR := by
  unfold natPostT
  rw [← hP _ h, getD_map_range _ _ _ _ (by omega), Nat.add_sub_cancel_left]

theorem natPostT_rec (hP : PostNatOK TP) {kL kR : ℕ} (h : ValidPost kL kR) :
    natPostT TP kL kR = ((postMoves kL kR).map (fun mv =>
      (if mv.2.2.1 then mv.2.1 else mv.1) * fact (kL + kR - 1)
      + natPostT TP mv.2.2.2.1.1 mv.2.2.2.1.2 * (fact (kL + kR - 1) / fact (mv.2.2.2.1.1 + mv.2.2.2.1.2))
      + natPostT TP mv.2.2.2.2.1 mv.2.2.2.2.2 * (fact (kL + kR - 1) / fact (mv.2.2.2.2.1 + mv.2.2.2.2.2)))).sum := by
  unfold ValidPost at h
  rw [natPostT_eq TP hP (by omega)]
  dsimp only [postNatVal]
  refine (foldl_add_sum _ _ ?_ _ _).trans (Nat.zero_add _)
  intro acc mv
  rcases mv with ⟨a, b, c, ⟨d1, d2⟩, ⟨e1, e2⟩⟩
  simp only [Nat.add_assoc] <;> rfl

theorem natPreT_eq (hN : PreNatOK TP TN) {g : List ℕ} (hg : ValidPre g) (hs : 0 < g.sum) :
    natPreT TN g = preNatVal TP (TN (g.sum - 1)) g := by
  unfold natPreT
  rw [← hN _ hs (validPre_sum_le hg)]
  exact lkN_preStates _ _ hg

theorem natPreT_rec (hN : PreNatOK TP TN) {g : List ℕ} (hg : ValidPre g) (hs : 0 < g.sum) :
    natPreT TN g = ((preMoves g).map (fun mv =>
      mv.1 * fact (g.sum - 1) + natPostT TP mv.2.2.1.1 mv.2.2.1.2 * (fact (g.sum - 1) / fact (mv.2.2.1.1 + mv.2.2.1.2))
      + natPreT TN mv.2.2.2)).sum := by
  rw [natPreT_eq TP TN hN hg hs]
  dsimp only [preNatVal]
  refine (foldl_add_sum _ (fun mv => mv.1 * fact (g.sum - 1) + natPostT TP mv.2.2.1.1 mv.2.2.1.2 *
      (fact (g.sum - 1) / fact (mv.2.2.1.1 + mv.2.2.1.2)) + lkN (TN (g.sum - 1)) (key mv.2.2.2) 0) ?_ _ _).trans ?_
  · intro acc mv
    rcases mv with ⟨a, b, ⟨c1, c2⟩, d⟩
    simp only [Nat.add_assoc] <;> rfl
  · rw [Nat.zero_add]
    congr 1
    apply List.map_congr_left
    intro mv hmv
    have h1 := (preMove_sum hg hmv).1
    unfold natPreT
    rw [h1]

end Nat

/-! ### optimum tables -/

theorem length_addVec : ∀ a v : List (Option ℕ), (addVec a v).length = min a.length v.length
  | _ :: s, _ :: t => by simp [addVec, length_addVec s t]
  | [], _ => by simp [addVec]
  | _ :: _, [] => by simp [addVec]

theorem getD_addVec : ∀ (a v : List (Option ℕ)) (b : ℕ), b < a.length → b < v.length →
    (addVec a v).getD b none = addOpt (a.getD b none) (v.getD b none)
  | _ :: _, _ :: _, 0, _, _ => rfl
  | _ :: s, _ :: t, b + 1, h1, h2 => by
    simp only [addVec, List.getD_cons_succ]
    exact getD_addVec s t b (by simpa using h1) (by simpa using h2)
  | [], _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h => by simp at h

theorem getD_foldl_addVec (b : ℕ) (hb : b < 8) : ∀ (vs : List (List (Option ℕ))) (z : List (Option ℕ)),
    z.length = 8 → (∀ v ∈ vs, v.length = 8) →
    (vs.foldl addVec z).length = 8 ∧
    (vs.foldl addVec z).getD b none = (vs.map fun v => v.getD b none).foldl addOpt (z.getD b none)
  | [], _, hz, _ => ⟨hz, rfl⟩
  | v :: vs, z, hz, hv => by
    have hv0 := hv v (by simp)
    have hl : (addVec z v).length = 8 := by simp [length_addVec, hz, hv0]
    obtain ⟨h1, h2⟩ := getD_foldl_addVec b hb vs (addVec z v) hl (fun w hw => hv w (by simp [hw]))
    refine ⟨h1, ?_⟩
    simp only [List.foldl_cons, List.map_cons]
    rw [h2, getD_addVec z v b (by omega) (by omega)]

theorem length_moveVec (B k wIn wOut : ℕ) (vIn vOut : List (Option ℕ)) (sIn sOut : ℕ) :
    (moveVec B k wIn wOut vIn vOut sIn sOut).length = B + 1 := by
  simp [moveVec]

theorem getD_moveVec (B k wIn wOut : ℕ) (vIn vOut : List (Option ℕ)) (sIn sOut b : ℕ) (hb : b ≤ B) :
    (moveVec B k wIn wOut vIn vOut sIn sOut).getD b none =
      moveEntry b k wIn wOut (fun i => vIn.getD i none) (fun i => vOut.getD i none) sIn sOut := by
  unfold moveVec
  rw [getD_map_range _ _ _ _ (by omega)]
  rfl

theorem zeroVec_length : (zeroVec 7).length = 8 := by decide

theorem getD_zeroVec {b : ℕ} (hb : b ≤ 7) : (zeroVec 7).getD b none = some 0 := by
  unfold zeroVec
  rw [getD_map_range _ _ _ _ (by omega)]

/-- the value of a fold of move vectors at one budget -/
theorem getD_fold_moveVecs {α : Type} (V : α → List (Option ℕ)) (hV : ∀ x, (V x).length = 8)
    (l : List α) {b : ℕ} (hb : b ≤ 7) :
    ((l.map V).foldl addVec (zeroVec 7)).getD b none =
      (l.map fun x => (V x).getD b none).foldl addOpt (some 0) := by
  rw [(getD_foldl_addVec b (by omega) (l.map V) (zeroVec 7) zeroVec_length
      (fun v hv => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 hv; exact hV x)).2, getD_zeroVec hb,
    List.map_map]
  rfl

def budgetOK (v : List (Option ℕ)) : Bool :=
  (List.range 7).all fun b =>
    match v.getD b none, v.getD (b + 1) none with
    | some x, some y => decide (y ≤ x)
    | some _, none => false
    | none, _ => true

theorem budgetOK_spec {v : List (Option ℕ)} (h : budgetOK v = true) {b : ℕ} (hb : b < 7) :
    (v.getD b none ≠ none → v.getD (b + 1) none ≠ none) ∧
    (∀ T T', v.getD b none = some T → v.getD (b + 1) none = some T' → T' ≤ T) := by
  unfold budgetOK at h
  rw [List.all_eq_true] at h
  have := h b (List.mem_range.2 hb)
  revert this
  cases v.getD b none <;> cases v.getD (b + 1) none <;> simp

section Opt
variable (OP : List (List (List (Option ℕ)))) (ON : ℕ → List (ℕ × List (Option ℕ)))

def optPostT (kL kR b : ℕ) : Option ℕ := ((OP.getD (kL + kR) []).getD kL []).getD b none

def optPreT (g : List ℕ) (b : ℕ) : Option ℕ := (lkN (ON g.sum) (key g) []).getD b none

def PostOptOK : Prop :=
  ∀ n < 25, (List.range (n + 1)).map (fun kL => postOptVal 7 OP kL (n - kL)) = OP.getD n []

def PreOptOK : Prop :=
  ∀ s, 0 < s → s ≤ 24 → (preStates 24 s).map (fun g => (key g, preOptVal 7 OP (ON (s - 1)) g)) = ON s

theorem postOptVal_eq (B : ℕ) (t : List (List (List (Option ℕ)))) (kL kR : ℕ) :
    postOptVal B t kL kR = ((postMoves kL kR).map (fun mv =>
      moveVec B (kL + kR) mv.1 mv.2.1 ((t.getD (mv.2.2.2.1.1 + mv.2.2.2.1.2) []).getD mv.2.2.2.1.1 [])
        ((t.getD (mv.2.2.2.2.1 + mv.2.2.2.2.2) []).getD mv.2.2.2.2.1 [])
        (fact (kL + kR - 1) / fact (mv.2.2.2.1.1 + mv.2.2.2.1.2))
        (fact (kL + kR - 1) / fact (mv.2.2.2.2.1 + mv.2.2.2.2.2)))).foldl addVec (zeroVec B) := by
  rw [List.foldl_map]
  dsimp only [postOptVal]

theorem preOptVal_eq (B : ℕ) (tp : List (List (List (Option ℕ)))) (t : List (ℕ × List (Option ℕ)))
    (g : List ℕ) :
    preOptVal B tp t g = ((preMoves g).map (fun mv =>
      moveVec B g.sum mv.1 mv.2.1 ((tp.getD (mv.2.2.1.1 + mv.2.2.1.2) []).getD mv.2.2.1.1 [])
        (lkN t (key mv.2.2.2) []) (fact (g.sum - 1) / fact (mv.2.2.1.1 + mv.2.2.1.2)) 1)).foldl
        addVec (zeroVec B) := by
  rw [List.foldl_map]
  dsimp only [preOptVal]

theorem optPostT_rec (hP : PostOptOK OP) {kL kR b : ℕ} (h : ValidPost kL kR) (hb : b ≤ 7) :
    optPostT OP kL kR b = ((postMoves kL kR).map (fun mv =>
      moveEntry b (kL + kR) mv.1 mv.2.1 (optPostT OP mv.2.2.2.1.1 mv.2.2.2.1.2)
        (optPostT OP mv.2.2.2.2.1 mv.2.2.2.2.2)
        (fact (kL + kR - 1) / fact (mv.2.2.2.1.1 + mv.2.2.2.1.2))
        (fact (kL + kR - 1) / fact (mv.2.2.2.2.1 + mv.2.2.2.2.2)))).foldl addOpt (some 0) := by
  unfold ValidPost at h
  have e1 : (OP.getD (kL + kR) []).getD kL [] = postOptVal 7 OP kL kR := by
    rw [← hP _ (by omega), getD_map_range _ _ _ _ (by omega), Nat.add_sub_cancel_left]
  unfold optPostT
  rw [e1, postOptVal_eq, getD_fold_moveVecs _ (fun _ => length_moveVec ..) _ hb]
  congr 1
  apply List.map_congr_left
  intro mv _
  rw [getD_moveVec _ _ _ _ _ _ _ _ _ hb]

theorem optPreT_rec (hN : PreOptOK OP ON) {g : List ℕ} (hg : ValidPre g) (hs : 0 < g.sum) {b : ℕ} (hb : b ≤ 7) :
    optPreT ON g b = ((preMoves g).map (fun mv =>
      moveEntry b g.sum mv.1 mv.2.1 (optPostT OP mv.2.2.1.1 mv.2.2.1.2) (optPreT ON mv.2.2.2)
        (fact (g.sum - 1) / fact (mv.2.2.1.1 + mv.2.2.1.2)) 1)).foldl addOpt (some 0) := by
  have e1 : lkN (ON g.sum) (key g) [] = preOptVal 7 OP (ON (g.sum - 1)) g := by
    rw [← hN _ hs (validPre_sum_le hg)]
    exact lkN_preStates _ _ hg
  unfold optPreT
  rw [e1, preOptVal_eq, getD_fold_moveVecs _ (fun _ => length_moveVec ..) _ hb]
  congr 1
  apply List.map_congr_left
  intro mv hmv
  rw [getD_moveVec _ _ _ _ _ _ _ _ _ hb]
  have h1 := (preMove_sum hg hmv).1
  have e2 : (fun i => (lkN (ON (g.sum - 1)) (key mv.2.2.2) []).getD i none) = optPreT ON mv.2.2.2 := by
    funext i; unfold optPreT; rw [h1]
  rw [e2]
  rfl

theorem optPostT_budget (hM : ∀ row ∈ OP, ∀ v ∈ row, budgetOK v = true) (kL kR : ℕ) {b : ℕ} (hb : b < 7) :
    (optPostT OP kL kR b ≠ none → optPostT OP kL kR (b + 1) ≠ none) ∧
    (∀ T T', optPostT OP kL kR b = some T → optPostT OP kL kR (b + 1) = some T' → T' ≤ T) := by
  unfold optPostT
  apply budgetOK_spec _ hb
  rcases getD_mem_or OP (kL + kR) [] with h1 | h1
  · rw [h1]; rfl
  · rcases getD_mem_or (OP.getD (kL + kR) []) kL [] with h2 | h2
    · rw [h2]; rfl
    · exact hM _ h1 _ h2

theorem optPreT_budget (hM : ∀ s ≤ 24, ∀ p ∈ ON s, budgetOK p.2 = true) {g : List ℕ} (hg : ValidPre g)
    {b : ℕ} (hb : b < 7) :
    (optPreT ON g b ≠ none → optPreT ON g (b + 1) ≠ none) ∧
    (∀ T T', optPreT ON g b = some T → optPreT ON g (b + 1) = some T' → T' ≤ T) := by
  unfold optPreT
  apply budgetOK_spec _ hb
  rcases lkN_mem (key g) ([] : List (Option ℕ)) (ON g.sum) with h | ⟨p, hp, h⟩
  · rw [h]; rfl
  · rw [h]; exact hM _ (validPre_sum_le hg) p hp

end Opt

/-! ## certified natural tables, one kernel evaluation per level -/

set_option maxHeartbeats 0 in
theorem postNat_levels : ∀ n < 25, (List.range (n + 1)).map (fun kL => postNatVal postNatLit kL (n - kL)) = postNatLit.getD n [] := by decide +kernel

set_option maxHeartbeats 0 in
theorem preNat_level1 : (preStates 24 1).map (fun g => (key g, preNatVal postNatLit preNatLit0 g)) = preNatLit1 := by decide +kernel

set_option maxHeartbeats 0 in
theorem preNat_level2 : (preStates 24 2).map (fun g => (key g, preNatVal postNatLit preNatLit1 g)) = preNatLit2 := by decide +kernel

set_option maxHeartbeats 0 in
theorem preNat_level3 : (preStates 24 3).map (fun g => (key g, preNatVal postNatLit preNatLit2 g)) = preNatLit3 := by decide +kernel

set_option maxHeartbeats 0 in
theorem preNat_level4 : (preStates 24 4).map (fun g => (key g, preNatVal postNatLit preNatLit3 g)) = preNatLit4 := by decide +kernel

set_option maxHeartbeats 0 in
theorem preNat_level5 : (preStates 24 5).map (fun g => (key g, preNatVal postNatLit preNatLit4 g)) = preNatLit5 := by decide +kernel

set_option maxHeartbeats 0 in
theorem preNat_level6 : (preStates 24 6).map (fun g => (key g, preNatVal postNatLit preNatLit5 g)) = preNatLit6 := by decide +kernel

set_option maxHeartbeats 0 in
theorem preNat_level7 : (preStates 24 7).map (fun g => (key g, preNatVal postNatLit preNatLit6 g)) = preNatLit7 := by decide +kernel

set_option maxHeartbeats 0 in
theorem preNat_level8 : (preStates 24 8).map (fun g => (key g, preNatVal postNatLit preNatLit7 g)) = preNatLit8 := by decide +kernel

set_option maxHeartbeats 0 in
theorem preNat_level9 : (preStates 24 9).map (fun g => (key g, preNatVal postNatLit preNatLit8 g)) = preNatLit9 := by decide +kernel

set_option maxHeartbeats 0 in
theorem preNat_level10 : (preStates 24 10).map (fun g => (key g, preNatVal postNatLit preNatLit9 g)) = preNatLit10 := by decide +kernel

set_option maxHeartbeats 0 in
theorem preNat_level11 : (preStates 24 11).map (fun g => (key g, preNatVal postNatLit preNatLit10 g)) = preNatLit11 := by decide +kernel

set_option maxHeartbeats 0 in
theorem preNat_level12 : (preStates 24 12).map (fun g => (key g, preNatVal postNatLit preNatLit11 g)) = preNatLit12 := by decide +kernel

set_option maxHeartbeats 0 in
theorem preNat_level13 : (preStates 24 13).map (fun g => (key g, preNatVal postNatLit preNatLit12 g)) = preNatLit13 := by decide +kernel

set_option maxHeartbeats 0 in
theorem preNat_level14 : (preStates 24 14).map (fun g => (key g, preNatVal postNatLit preNatLit13 g)) = preNatLit14 := by decide +kernel

set_option maxHeartbeats 0 in
theorem preNat_level15 : (preStates 24 15).map (fun g => (key g, preNatVal postNatLit preNatLit14 g)) = preNatLit15 := by decide +kernel

set_option maxHeartbeats 0 in
theorem preNat_level16 : (preStates 24 16).map (fun g => (key g, preNatVal postNatLit preNatLit15 g)) = preNatLit16 := by decide +kernel

set_option maxHeartbeats 0 in
theorem preNat_level17 : (preStates 24 17).map (fun g => (key g, preNatVal postNatLit preNatLit16 g)) = preNatLit17 := by decide +kernel

set_option maxHeartbeats 0 in
theorem preNat_level18 : (preStates 24 18).map (fun g => (key g, preNatVal postNatLit preNatLit17 g)) = preNatLit18 := by decide +kernel

set_option maxHeartbeats 0 in
theorem preNat_level19 : (preStates 24 19).map (fun g => (key g, preNatVal postNatLit preNatLit18 g)) = preNatLit19 := by decide +kernel

set_option maxHeartbeats 0 in
theorem preNat_level20 : (preStates 24 20).map (fun g => (key g, preNatVal postNatLit preNatLit19 g)) = preNatLit20 := by decide +kernel

set_option maxHeartbeats 0 in
theorem preNat_level21 : (preStates 24 21).map (fun g => (key g, preNatVal postNatLit preNatLit20 g)) = preNatLit21 := by decide +kernel

set_option maxHeartbeats 0 in
theorem preNat_level22 : (preStates 24 22).map (fun g => (key g, preNatVal postNatLit preNatLit21 g)) = preNatLit22 := by decide +kernel

set_option maxHeartbeats 0 in
theorem preNat_level23 : (preStates 24 23).map (fun g => (key g, preNatVal postNatLit preNatLit22 g)) = preNatLit23 := by decide +kernel

set_option maxHeartbeats 0 in
theorem preNat_level24 : (preStates 24 24).map (fun g => (key g, preNatVal postNatLit preNatLit23 g)) = preNatLit24 := by decide +kernel

/-! ## certified optimum tables (budgets 0..7), one kernel evaluation per level -/

set_option maxHeartbeats 0 in
theorem postOpt_levels : ∀ n < 25, (List.range (n + 1)).map (fun kL => postOptVal 7 postOptLit kL (n - kL)) = postOptLit.getD n [] := by decide +kernel

set_option maxHeartbeats 0 in
theorem preOpt_level1 : (preStates 24 1).map (fun g => (key g, preOptVal 7 postOptLit preOptLit0 g)) = preOptLit1 := by decide +kernel

set_option maxHeartbeats 0 in
theorem preOpt_level2 : (preStates 24 2).map (fun g => (key g, preOptVal 7 postOptLit preOptLit1 g)) = preOptLit2 := by decide +kernel

set_option maxHeartbeats 0 in
theorem preOpt_level3 : (preStates 24 3).map (fun g => (key g, preOptVal 7 postOptLit preOptLit2 g)) = preOptLit3 := by decide +kernel

set_option maxHeartbeats 0 in
theorem preOpt_level4 : (preStates 24 4).map (fun g => (key g, preOptVal 7 postOptLit preOptLit3 g)) = preOptLit4 := by decide +kernel

set_option maxHeartbeats 0 in
theorem preOpt_level5 : (preStates 24 5).map (fun g => (key g, preOptVal 7 postOptLit preOptLit4 g)) = preOptLit5 := by decide +kernel

set_option maxHeartbeats 0 in
theorem preOpt_level6 : (preStates 24 6).map (fun g => (key g, preOptVal 7 postOptLit preOptLit5 g)) = preOptLit6 := by decide +kernel

set_option maxHeartbeats 0 in
theorem preOpt_level7 : (preStates 24 7).map (fun g => (key g, preOptVal 7 postOptLit preOptLit6 g)) = preOptLit7 := by decide +kernel

set_option maxHeartbeats 0 in
theorem preOpt_level8 : (preStates 24 8).map (fun g => (key g, preOptVal 7 postOptLit preOptLit7 g)) = preOptLit8 := by decide +kernel

set_option maxHeartbeats 0 in
theorem preOpt_level9 : (preStates 24 9).map (fun g => (key g, preOptVal 7 postOptLit preOptLit8 g)) = preOptLit9 := by decide +kernel

set_option maxHeartbeats 0 in
theorem preOpt_level10 : (preStates 24 10).map (fun g => (key g, preOptVal 7 postOptLit preOptLit9 g)) = preOptLit10 := by decide +kernel

set_option maxHeartbeats 0 in
theorem preOpt_level11 : (preStates 24 11).map (fun g => (key g, preOptVal 7 postOptLit preOptLit10 g)) = preOptLit11 := by decide +kernel

set_option maxHeartbeats 0 in
theorem preOpt_level12 : (preStates 24 12).map (fun g => (key g, preOptVal 7 postOptLit preOptLit11 g)) = preOptLit12 := by decide +kernel

set_option maxHeartbeats 0 in
theorem preOpt_level13 : (preStates 24 13).map (fun g => (key g, preOptVal 7 postOptLit preOptLit12 g)) = preOptLit13 := by decide +kernel

set_option maxHeartbeats 0 in
theorem preOpt_level14 : (preStates 24 14).map (fun g => (key g, preOptVal 7 postOptLit preOptLit13 g)) = preOptLit14 := by decide +kernel

set_option maxHeartbeats 0 in
theorem preOpt_level15 : (preStates 24 15).map (fun g => (key g, preOptVal 7 postOptLit preOptLit14 g)) = preOptLit15 := by decide +kernel

set_option maxHeartbeats 0 in
theorem preOpt_level16 : (preStates 24 16).map (fun g => (key g, preOptVal 7 postOptLit preOptLit15 g)) = preOptLit16 := by decide +kernel

set_option maxHeartbeats 0 in
theorem preOpt_level17 : (preStates 24 17).map (fun g => (key g, preOptVal 7 postOptLit preOptLit16 g)) = preOptLit17 := by decide +kernel

set_option maxHeartbeats 0 in
theorem preOpt_level18 : (preStates 24 18).map (fun g => (key g, preOptVal 7 postOptLit preOptLit17 g)) = preOptLit18 := by decide +kernel

set_option maxHeartbeats 0 in
theorem preOpt_level19 : (preStates 24 19).map (fun g => (key g, preOptVal 7 postOptLit preOptLit18 g)) = preOptLit19 := by decide +kernel

set_option maxHeartbeats 0 in
theorem preOpt_level20 : (preStates 24 20).map (fun g => (key g, preOptVal 7 postOptLit preOptLit19 g)) = preOptLit20 := by decide +kernel

set_option maxHeartbeats 0 in
theorem preOpt_level21 : (preStates 24 21).map (fun g => (key g, preOptVal 7 postOptLit preOptLit20 g)) = preOptLit21 := by decide +kernel

set_option maxHeartbeats 0 in
theorem preOpt_level22 : (preStates 24 22).map (fun g => (key g, preOptVal 7 postOptLit preOptLit21 g)) = preOptLit22 := by decide +kernel

set_option maxHeartbeats 0 in
theorem preOpt_level23 : (preStates 24 23).map (fun g => (key g, preOptVal 7 postOptLit preOptLit22 g)) = preOptLit23 := by decide +kernel

set_option maxHeartbeats 0 in
theorem preOpt_level24 : (preStates 24 24).map (fun g => (key g, preOptVal 7 postOptLit preOptLit23 g)) = preOptLit24 := by decide +kernel

/-! ## DP semantics, concrete part (m = 24): natural learner -/

def preNatLitF : ℕ → List (ℕ × ℕ)
  | 0 => preNatLit0
  | 1 => preNatLit1
  | 2 => preNatLit2
  | 3 => preNatLit3
  | 4 => preNatLit4
  | 5 => preNatLit5
  | 6 => preNatLit6
  | 7 => preNatLit7
  | 8 => preNatLit8
  | 9 => preNatLit9
  | 10 => preNatLit10
  | 11 => preNatLit11
  | 12 => preNatLit12
  | 13 => preNatLit13
  | 14 => preNatLit14
  | 15 => preNatLit15
  | 16 => preNatLit16
  | 17 => preNatLit17
  | 18 => preNatLit18
  | 19 => preNatLit19
  | 20 => preNatLit20
  | 21 => preNatLit21
  | 22 => preNatLit22
  | 23 => preNatLit23
  | 24 => preNatLit24
  | _ => []

def natPost (kL kR : ℕ) : ℕ := (postNatLit.getD (kL + kR) []).getD kL 0
def natPre (g : List ℕ) : ℕ := lkN (preNatLitF g.sum) (key g) 0

theorem preNatOK : PreNatOK postNatLit preNatLitF := by
  intro s hs hs'
  match s, hs, hs' with
  | 1, _, _ => exact preNat_level1
  | 2, _, _ => exact preNat_level2
  | 3, _, _ => exact preNat_level3
  | 4, _, _ => exact preNat_level4
  | 5, _, _ => exact preNat_level5
  | 6, _, _ => exact preNat_level6
  | 7, _, _ => exact preNat_level7
  | 8, _, _ => exact preNat_level8
  | 9, _, _ => exact preNat_level9
  | 10, _, _ => exact preNat_level10
  | 11, _, _ => exact preNat_level11
  | 12, _, _ => exact preNat_level12
  | 13, _, _ => exact preNat_level13
  | 14, _, _ => exact preNat_level14
  | 15, _, _ => exact preNat_level15
  | 16, _, _ => exact preNat_level16
  | 17, _, _ => exact preNat_level17
  | 18, _, _ => exact preNat_level18
  | 19, _, _ => exact preNat_level19
  | 20, _, _ => exact preNat_level20
  | 21, _, _ => exact preNat_level21
  | 22, _, _ => exact preNat_level22
  | 23, _, _ => exact preNat_level23
  | 24, _, _ => exact preNat_level24
  | _ + 25, _, h => omega

/-! ### the interface -/

theorem V1a : ValidPre [24] := V1_root

theorem V1b {g : List ℕ} {mv : ℕ × ℕ × (ℕ × ℕ) × List ℕ} (hg : ValidPre g) (h : mv ∈ preMoves g) :
    ValidPre mv.2.2.2 ∧ ValidPost mv.2.2.1.1 mv.2.2.1.2 := V1_pre hg h

theorem V1c {kL kR : ℕ} {mv : ℕ × ℕ × Bool × (ℕ × ℕ) × (ℕ × ℕ)} (hk : ValidPost kL kR)
    (h : mv ∈ postMoves kL kR) :
    ValidPost mv.2.2.2.1.1 mv.2.2.2.1.2 ∧ ValidPost mv.2.2.2.2.1 mv.2.2.2.2.2 := V1_post hk h

theorem N1 {kL kR : ℕ} (hk : ValidPost kL kR) (_hpos : 0 < kL + kR) :
    natPost kL kR = ((postMoves kL kR).map (fun mv =>
      (if mv.2.2.1 then mv.2.1 else mv.1) * fact (kL + kR - 1)
      + natPost mv.2.2.2.1.1 mv.2.2.2.1.2 * (fact (kL + kR - 1) / fact (mv.2.2.2.1.1 + mv.2.2.2.1.2))
      + natPost mv.2.2.2.2.1 mv.2.2.2.2.2 * (fact (kL + kR - 1) / fact (mv.2.2.2.2.1 + mv.2.2.2.2.2)))).sum :=
  natPostT_rec postNatLit postNat_levels hk

theorem N1_zero : natPost 0 0 = 0 := rfl

theorem N2 {g : List ℕ} (hg : ValidPre g) (hs : 0 < g.sum) :
    natPre g = ((preMoves g).map (fun mv =>
      mv.1 * fact (g.sum - 1) + natPost mv.2.2.1.1 mv.2.2.1.2 * (fact (g.sum - 1) / fact (mv.2.2.1.1 + mv.2.2.1.2))
      + natPre mv.2.2.2)).sum :=
  natPreT_rec postNatLit preNatLitF preNatOK hg hs

theorem N2_nil : natPre [] = 0 := rfl

theorem N3 : natPre [24] = 579635631078424015011840000 := rfl


/-! ## DP semantics, concrete part (m = 24, B = 7): budget-constrained optimum -/

def preOptLitF : ℕ → List (ℕ × List (Option ℕ))
  | 0 => preOptLit0
  | 1 => preOptLit1
  | 2 => preOptLit2
  | 3 => preOptLit3
  | 4 => preOptLit4
  | 5 => preOptLit5
  | 6 => preOptLit6
  | 7 => preOptLit7
  | 8 => preOptLit8
  | 9 => preOptLit9
  | 10 => preOptLit10
  | 11 => preOptLit11
  | 12 => preOptLit12
  | 13 => preOptLit13
  | 14 => preOptLit14
  | 15 => preOptLit15
  | 16 => preOptLit16
  | 17 => preOptLit17
  | 18 => preOptLit18
  | 19 => preOptLit19
  | 20 => preOptLit20
  | 21 => preOptLit21
  | 22 => preOptLit22
  | 23 => preOptLit23
  | 24 => preOptLit24
  | _ => []

def optPost (kL kR b : ℕ) : Option ℕ := ((postOptLit.getD (kL + kR) []).getD kL []).getD b none
def optPre (g : List ℕ) (b : ℕ) : Option ℕ := (lkN (preOptLitF g.sum) (key g) []).getD b none

theorem preOptOK : PreOptOK postOptLit preOptLitF := by
  intro s hs hs'
  match s, hs, hs' with
  | 1, _, _ => exact preOpt_level1
  | 2, _, _ => exact preOpt_level2
  | 3, _, _ => exact preOpt_level3
  | 4, _, _ => exact preOpt_level4
  | 5, _, _ => exact preOpt_level5
  | 6, _, _ => exact preOpt_level6
  | 7, _, _ => exact preOpt_level7
  | 8, _, _ => exact preOpt_level8
  | 9, _, _ => exact preOpt_level9
  | 10, _, _ => exact preOpt_level10
  | 11, _, _ => exact preOpt_level11
  | 12, _, _ => exact preOpt_level12
  | 13, _, _ => exact preOpt_level13
  | 14, _, _ => exact preOpt_level14
  | 15, _, _ => exact preOpt_level15
  | 16, _, _ => exact preOpt_level16
  | 17, _, _ => exact preOpt_level17
  | 18, _, _ => exact preOpt_level18
  | 19, _, _ => exact preOpt_level19
  | 20, _, _ => exact preOpt_level20
  | 21, _, _ => exact preOpt_level21
  | 22, _, _ => exact preOpt_level22
  | 23, _, _ => exact preOpt_level23
  | 24, _, _ => exact preOpt_level24
  | _ + 25, _, h => omega

theorem postOpt_budgetOK : ∀ row ∈ postOptLit, ∀ v ∈ row, budgetOK v = true := by decide +kernel

theorem preOpt_budgetOK : ∀ s ≤ 24, ∀ p ∈ preOptLitF s, budgetOK p.2 = true := by
  intro s hs
  match s, hs with
  | 0, _ => exact (show ∀ p ∈ preOptLit0, budgetOK p.2 = true by decide +kernel)
  | 1, _ => exact (show ∀ p ∈ preOptLit1, budgetOK p.2 = true by decide +kernel)
  | 2, _ => exact (show ∀ p ∈ preOptLit2, budgetOK p.2 = true by decide +kernel)
  | 3, _ => exact (show ∀ p ∈ preOptLit3, budgetOK p.2 = true by decide +kernel)
  | 4, _ => exact (show ∀ p ∈ preOptLit4, budgetOK p.2 = true by decide +kernel)
  | 5, _ => exact (show ∀ p ∈ preOptLit5, budgetOK p.2 = true by decide +kernel)
  | 6, _ => exact (show ∀ p ∈ preOptLit6, budgetOK p.2 = true by decide +kernel)
  | 7, _ => exact (show ∀ p ∈ preOptLit7, budgetOK p.2 = true by decide +kernel)
  | 8, _ => exact (show ∀ p ∈ preOptLit8, budgetOK p.2 = true by decide +kernel)
  | 9, _ => exact (show ∀ p ∈ preOptLit9, budgetOK p.2 = true by decide +kernel)
  | 10, _ => exact (show ∀ p ∈ preOptLit10, budgetOK p.2 = true by decide +kernel)
  | 11, _ => exact (show ∀ p ∈ preOptLit11, budgetOK p.2 = true by decide +kernel)
  | 12, _ => exact (show ∀ p ∈ preOptLit12, budgetOK p.2 = true by decide +kernel)
  | 13, _ => exact (show ∀ p ∈ preOptLit13, budgetOK p.2 = true by decide +kernel)
  | 14, _ => exact (show ∀ p ∈ preOptLit14, budgetOK p.2 = true by decide +kernel)
  | 15, _ => exact (show ∀ p ∈ preOptLit15, budgetOK p.2 = true by decide +kernel)
  | 16, _ => exact (show ∀ p ∈ preOptLit16, budgetOK p.2 = true by decide +kernel)
  | 17, _ => exact (show ∀ p ∈ preOptLit17, budgetOK p.2 = true by decide +kernel)
  | 18, _ => exact (show ∀ p ∈ preOptLit18, budgetOK p.2 = true by decide +kernel)
  | 19, _ => exact (show ∀ p ∈ preOptLit19, budgetOK p.2 = true by decide +kernel)
  | 20, _ => exact (show ∀ p ∈ preOptLit20, budgetOK p.2 = true by decide +kernel)
  | 21, _ => exact (show ∀ p ∈ preOptLit21, budgetOK p.2 = true by decide +kernel)
  | 22, _ => exact (show ∀ p ∈ preOptLit22, budgetOK p.2 = true by decide +kernel)
  | 23, _ => exact (show ∀ p ∈ preOptLit23, budgetOK p.2 = true by decide +kernel)
  | 24, _ => exact (show ∀ p ∈ preOptLit24, budgetOK p.2 = true by decide +kernel)
  | _ + 25, h => omega

theorem O1_post {kL kR b : ℕ} (hk : ValidPost kL kR) (_hpos : 0 < kL + kR) (hb : b ≤ 7) :
    optPost kL kR b = ((postMoves kL kR).map (fun mv =>
      moveEntry b (kL + kR) mv.1 mv.2.1 (optPost mv.2.2.2.1.1 mv.2.2.2.1.2)
        (optPost mv.2.2.2.2.1 mv.2.2.2.2.2)
        (fact (kL + kR - 1) / fact (mv.2.2.2.1.1 + mv.2.2.2.1.2))
        (fact (kL + kR - 1) / fact (mv.2.2.2.2.1 + mv.2.2.2.2.2)))).foldl addOpt (some 0) :=
  optPostT_rec postOptLit postOpt_levels hk hb

theorem O1_post_zero {b : ℕ} (hb : b ≤ 7) : optPost 0 0 b = some 0 := by
  interval_cases b <;> rfl

theorem O1_pre {g : List ℕ} {b : ℕ} (hg : ValidPre g) (hs : 0 < g.sum) (hb : b ≤ 7) :
    optPre g b = ((preMoves g).map (fun mv =>
      moveEntry b g.sum mv.1 mv.2.1 (optPost mv.2.2.1.1 mv.2.2.1.2) (optPre mv.2.2.2)
        (fact (g.sum - 1) / fact (mv.2.2.1.1 + mv.2.2.1.2)) 1)).foldl addOpt (some 0) :=
  optPreT_rec postOptLit preOptLitF preOptOK hg hs hb

theorem O1_pre_nil {b : ℕ} (hb : b ≤ 7) : optPre [] b = some 0 := by
  interval_cases b <;> rfl

theorem O2_post {kL kR b : ℕ} (_hk : ValidPost kL kR) (hb : b < 7) :
    optPost kL kR b ≠ none → optPost kL kR (b + 1) ≠ none :=
  (optPostT_budget postOptLit postOpt_budgetOK kL kR hb).1

theorem O2_pre {g : List ℕ} {b : ℕ} (hg : ValidPre g) (hb : b < 7) :
    optPre g b ≠ none → optPre g (b + 1) ≠ none :=
  (optPreT_budget preOptLitF preOpt_budgetOK hg hb).1

theorem O2'_post {kL kR b T T' : ℕ} (_hk : ValidPost kL kR) (hb : b < 7) :
    optPost kL kR b = some T → optPost kL kR (b + 1) = some T' → T' ≤ T :=
  (optPostT_budget postOptLit postOpt_budgetOK kL kR hb).2 T T'

theorem O2'_pre {g : List ℕ} {b T T' : ℕ} (hg : ValidPre g) (hb : b < 7) :
    optPre g b = some T → optPre g (b + 1) = some T' → T' ≤ T :=
  (optPreT_budget preOptLitF preOpt_budgetOK hg hb).2 T T'

theorem O3 : optPre [24] 7 = some 580887626057296656924672000 := rfl

end LearnerMean.DP


namespace LearnerMean

/-- The version space: members of `H` consistent with every labelled example of `hist`. -/
def VS {m : ℕ} (H : Finset (Hyp m)) (hist : List (Fin m × Bool)) : Finset (Hyp m) :=
  H.filter (fun h => ∀ e ∈ hist, h e.1 = e.2)

theorem VS_nil {m : ℕ} (H : Finset (Hyp m)) : VS H [] = H := by
  simp [VS]

theorem mem_VS {m : ℕ} {H : Finset (Hyp m)} {hist : List (Fin m × Bool)} {h : Hyp m} :
    h ∈ VS H hist ↔ h ∈ H ∧ ∀ e ∈ hist, h e.1 = e.2 := Finset.mem_filter

theorem restrict_VS {m : ℕ} (H : Finset (Hyp m)) (hist : List (Fin m × Bool)) (x : Fin m) (y : Bool) :
    restrict (VS H hist) x y = VS H ((x, y) :: hist) := by
  ext h
  simp only [restrict, Finset.mem_filter, mem_VS, List.mem_cons, forall_eq_or_imp]
  tauto

theorem restrict_subset {m : ℕ} (H : Finset (Hyp m)) (x : Fin m) (b : Bool) :
    restrict H x b ⊆ H := Finset.filter_subset _ _

theorem Shatters.nonempty {m : ℕ} : ∀ {H : Finset (Hyp m)} {r : ℕ}, Shatters H r → H.Nonempty
  | _, 0, h => h
  | H, r + 1, h => by
    obtain ⟨x, h0, _⟩ := h
    exact (Shatters.nonempty h0).mono (restrict_subset H x false)

/-- Adversary forcing (the easy half of Littlestone's theorem, with the recursive definition of
Fact 7): if the version space after `hist` has Littlestone dimension ≥ r, then for any learner
there is a consistent target and a duplicate-free stream of unseen points on which the learner
makes at least r more mistakes. -/
theorem force {m : ℕ} (L : Learner m) (H : Finset (Hyp m)) :
    ∀ (r : ℕ) (hist : List (Fin m × Bool)), Shatters (VS H hist) r →
      ∃ h ∈ VS H hist, ∃ xs : List (Fin m), xs.Nodup ∧ (∀ x ∈ xs, ∀ e ∈ hist, e.1 ≠ x) ∧
        r ≤ mistakesFrom L h hist xs
  | 0, hist, hS => by
    obtain ⟨h, hh⟩ := hS.nonempty
    exact ⟨h, hh, [], List.nodup_nil, by simp, Nat.zero_le _⟩
  | r + 1, hist, hS => by
    obtain ⟨x, h0, h1⟩ := hS
    obtain ⟨p, hp⟩ : ∃ p, L hist x = p := ⟨_, rfl⟩
    have hpick : Shatters (VS H ((x, !p) :: hist)) r := by
      rw [← restrict_VS]
      cases p
      · simpa using h1
      · simpa using h0
    obtain ⟨h, hh, xs, hnd, hxs, hle⟩ := force L H r ((x, !p) :: hist) hpick
    obtain ⟨g0, hg0⟩ := h0.nonempty
    obtain ⟨g1, hg1⟩ := h1.nonempty
    have hg0' := Finset.mem_filter.1 hg0
    have hg1' := Finset.mem_filter.1 hg1
    have hxnot : ∀ e ∈ hist, e.1 ≠ x := by
      intro e he hex
      have a0 := (mem_VS.1 hg0'.1).2 e he
      have a1 := (mem_VS.1 hg1'.1).2 e he
      rw [hex] at a0 a1
      rw [hg0'.2] at a0
      rw [hg1'.2] at a1
      rw [← a0] at a1
      exact Bool.false_ne_true a1.symm
    have hhx : h x = !p := (mem_VS.1 hh).2 (x, !p) (by simp)
    have hhV : h ∈ VS H hist :=
      mem_VS.2 ⟨(mem_VS.1 hh).1, fun e he => (mem_VS.1 hh).2 e (List.mem_cons_of_mem _ he)⟩
    have hxxs : x ∉ xs := fun hm => hxs x hm (x, !p) (by simp) rfl
    refine ⟨h, hhV, x :: xs, List.nodup_cons.2 ⟨hxxs, hnd⟩, ?_, ?_⟩
    · intro z hz e he
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hxnot e he
      · exact hxs z hz e (List.mem_cons_of_mem _ he)
    · simp only [mistakesFrom, hhx]
      rw [hp]
      cases p <;> simp at hle ⊢ <;> omega

theorem not_shatters_of_mistakeBound {m : ℕ} (L : Learner m) (d : ℕ) (hL : MistakeBound L d) :
    ¬ Shatters (intervals m) (d + 1) := by
  intro hS
  rw [← VS_nil (intervals m)] at hS
  obtain ⟨h, hh, xs, hnd, -, hle⟩ := force L (intervals m) (d + 1) [] hS
  have := hL h (by rwa [VS_nil] at hh) xs hnd
  unfold mistakes at this
  omega

end LearnerMean


namespace LearnerMean

open Finset

/-- Sum of `f` over all orderings of the finite set `U`: choose the first element, then order
the rest. `n` is meant to be `U.card`. -/
noncomputable def orderSum {α : Type*} [DecidableEq α] {M : Type*} [AddCommMonoid M] :
    ℕ → Finset α → (List α → M) → M
  | 0, _, f => f []
  | n + 1, U, f => ∑ x ∈ U, orderSum n (U.erase x) (fun τ => f (x :: τ))

/-- The arrangements of `U`: duplicate-free lists with element set `U`. -/
noncomputable def arr {α : Type*} [DecidableEq α] (U : Finset α) : Finset (List α) :=
  (U.toList.permutations).toFinset

theorem mem_arr {α : Type*} [DecidableEq α] (U : Finset α) (l : List α) :
    l ∈ arr U ↔ l.Nodup ∧ l.toFinset = U := by
  unfold arr
  rw [List.mem_toFinset, List.mem_permutations]
  constructor
  · intro h
    refine ⟨h.nodup_iff.2 (Finset.nodup_toList U), ?_⟩
    rw [List.toFinset_eq_of_perm _ _ h, Finset.toList_toFinset]
  · rintro ⟨hnd, hU⟩
    rw [List.perm_ext_iff_of_nodup hnd (Finset.nodup_toList U)]
    intro a
    rw [Finset.mem_toList, ← hU, List.mem_toFinset]

theorem arr_empty {α : Type*} [DecidableEq α] : arr (∅ : Finset α) = {[]} := by
  ext l
  rw [mem_arr, Finset.mem_singleton]
  constructor
  · rintro ⟨-, h⟩
    exact (List.toFinset_eq_empty_iff _).1 h
  · rintro rfl
    simp

private theorem cons_mem_arr_iff {α : Type*} [DecidableEq α] (U : Finset α)
    (x : α) (t : List α) :
    (x :: t) ∈ arr U ↔ x ∈ U ∧ t ∈ arr (U.erase x) := by
  simp only [mem_arr, List.nodup_cons, List.toFinset_cons]
  constructor
  · rintro ⟨⟨hx, ht⟩, rfl⟩
    refine ⟨by simp, ht, ?_⟩
    ext y
    by_cases hy : y = x <;> simp [Finset.mem_erase, hy, hx]
  · rintro ⟨hx, ht, h⟩
    have hnot : x ∉ t.toFinset := by
      rw [h]
      simp
    refine ⟨⟨?_, ht⟩, ?_⟩
    · simpa only [List.mem_toFinset] using hnot
    · rw [h, Finset.insert_erase hx]

theorem sum_arr_cons {α : Type*} [DecidableEq α] {M : Type*} [AddCommMonoid M] (U : Finset α)
    (f : List α → M) :
    ∑ l ∈ arr U, f l = if U = ∅ then f [] else ∑ x ∈ U, ∑ t ∈ arr (U.erase x), f (x :: t) := by
  by_cases hU : U = ∅
  · subst U
    simp [arr_empty]
  · rw [if_neg hU]
    calc
      ∑ l ∈ arr U, f l =
          ∑ p ∈ U.sigma (fun x => arr (U.erase x)), f (p.1 :: p.2) := by
        symm
        refine Finset.sum_bij
          (fun (p : Sigma (fun _ : α => List α)) _ => p.1 :: p.2) ?_ ?_ ?_ ?_
        · rintro ⟨x, t⟩ hp
          exact (cons_mem_arr_iff U x t).2 (Finset.mem_sigma.mp hp)
        · rintro ⟨x, t⟩ _ ⟨y, s⟩ _ he
          obtain ⟨rfl, rfl⟩ := List.cons.inj he
          rfl
        · intro l hl
          cases l with
          | nil =>
              have hempty : U = ∅ := by
                simpa using ((mem_arr U []).mp hl).2.symm
              exact (hU hempty).elim
          | cons x t =>
              exact ⟨⟨x, t⟩, Finset.mem_sigma.mpr ((cons_mem_arr_iff U x t).mp hl), rfl⟩
        · intros
          rfl
      _ = ∑ x ∈ U, ∑ t ∈ arr (U.erase x), f (x :: t) := by
        first | rw [Finset.sum_sigma] | rw [Finset.sum_sigma']

theorem orderSum_eq_sum_arr {α : Type*} [DecidableEq α] {M : Type*} [AddCommMonoid M] :
    ∀ (n : ℕ) (U : Finset α), U.card = n → ∀ f : List α → M, orderSum n U f = ∑ l ∈ arr U, f l
  | 0, U, hU, f => by
    rw [Finset.card_eq_zero] at hU
    subst hU
    simp [orderSum, arr_empty]
  | n + 1, U, hU, f => by
    have hne : U ≠ ∅ := by
      intro h; rw [h] at hU; simp at hU
    rw [sum_arr_cons, if_neg hne]
    simp only [orderSum]
    refine Finset.sum_congr rfl fun x hx => ?_
    exact orderSum_eq_sum_arr n (U.erase x) (by rw [Finset.card_erase_of_mem hx, hU]; rfl) _

private theorem ofFn_cast_get {α : Type*} (l : List α) {n : ℕ} (h : l.length = n) :
    List.ofFn (fun i : Fin n => l.get (Fin.cast h.symm i)) = l := by
  subst n
  exact List.ofFn_get l

/-- Summing a function of the one-line word over all permutations of `Fin m` is `orderSum` over
`univ`. -/
theorem sum_perm_eq_orderSum {M : Type*} [AddCommMonoid M] (m : ℕ) (f : List (Fin m) → M) :
    ∑ σ : Equiv.Perm (Fin m), f (List.ofFn σ) = orderSum m (Finset.univ : Finset (Fin m)) f := by
  classical
  rw [orderSum_eq_sum_arr m _ (by simp) f]
  refine Finset.sum_bij (fun (σ : Equiv.Perm (Fin m)) _ => List.ofFn σ) ?_ ?_ ?_ ?_
  · intro σ _
    apply (mem_arr _ _).2
    constructor
    · simp only [List.nodup_ofFn, σ.injective]
    · ext y
      simp only [List.mem_toFinset, List.mem_ofFn, Finset.mem_univ, iff_true]
      exact ⟨σ.symm y, by simp⟩
  · intro σ _ τ _ h
    apply Equiv.coe_fn_injective
    apply List.ofFn_injective
    exact h
  · intro l hl
    obtain ⟨hnd, hU⟩ := (mem_arr _ _).1 hl
    have hlen : l.length = m := calc
      l.length = l.toFinset.card := by
        symm
        apply List.toFinset_card_of_nodup
        exact hnd
      _ = m := by simp only [hU, Finset.card_univ, Fintype.card_fin]
    let g : Fin m → Fin m := fun i => l.get (Fin.cast hlen.symm i)
    have hg : Function.Bijective g := by
      rw [← Finite.injective_iff_bijective]
      intro i j hij
      have hc : Fin.cast hlen.symm i = Fin.cast hlen.symm j := by
        simpa only [g, hnd.get_inj_iff] using hij
      have hv := congrArg Fin.val hc
      simp only [Fin.coe_cast] at hv
      exact Fin.ext hv
    let σ : Equiv.Perm (Fin m) := Equiv.ofBijective g hg
    exact ⟨σ, Finset.mem_univ _, ofFn_cast_get l hlen⟩
  · intros
    rfl

end LearnerMean


/-! # Generic backward induction over histories (any finite class `H`) -/

namespace LearnerMean

open Finset

variable {m : ℕ}

/-- The points not yet presented in `hist`. -/
def unseen (hist : List (Fin m × Bool)) : Finset (Fin m) :=
  Finset.univ.filter (fun x => ∀ e ∈ hist, e.1 ≠ x)

theorem mem_unseen {hist : List (Fin m × Bool)} {x : Fin m} :
    x ∈ unseen hist ↔ ∀ e ∈ hist, e.1 ≠ x := by
  simp [unseen]

theorem unseen_cons (hist : List (Fin m × Bool)) (x : Fin m) (y : Bool) :
    unseen ((x, y) :: hist) = (unseen hist).erase x := by
  ext z
  simp only [mem_unseen, Finset.mem_erase, List.mem_cons, forall_eq_or_imp]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨fun h => h1 h.symm, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨fun h => h1 h.symm, h2⟩

/-- Total mistakes of `L` after `hist`, summed over consistent targets and over all orders of the
unseen points. -/
noncomputable def tot (L : Learner m) (H : Finset (Hyp m)) (hist : List (Fin m × Bool)) : ℕ :=
  ∑ h ∈ VS H hist, orderSum (unseen hist).card (unseen hist) (mistakesFrom L h hist)

/-- `L` makes at most `b` further mistakes after `hist`, against every consistent target and
every duplicate-free stream of unseen points. -/
def Feasible (L : Learner m) (H : Finset (Hyp m)) (hist : List (Fin m × Bool)) (b : ℕ) : Prop :=
  ∀ h ∈ VS H hist, ∀ xs : List (Fin m), xs.Nodup → (∀ x ∈ xs, x ∈ unseen hist) →
    mistakesFrom L h hist xs ≤ b

theorem orderSum_add_const {α : Type*} [DecidableEq α] :
    ∀ (n : ℕ) (U : Finset α), U.card = n → ∀ (c : ℕ) (g : List α → ℕ),
      orderSum n U (fun τ => c + g τ) = n.factorial * c + orderSum n U g
  | 0, U, _, c, g => by simp [orderSum]
  | n + 1, U, hU, c, g => by
    simp only [orderSum]
    have : ∀ x ∈ U, orderSum n (U.erase x) (fun τ => c + g (x :: τ))
        = n.factorial * c + orderSum n (U.erase x) (fun τ => g (x :: τ)) := fun x hx =>
      orderSum_add_const n (U.erase x) (by rw [Finset.card_erase_of_mem hx, hU]; rfl) c _
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_const, hU, smul_eq_mul,
      Nat.factorial_succ]
    ring

theorem tot_step (L : Learner m) (H : Finset (Hyp m)) (hist : List (Fin m × Bool)) (n : ℕ)
    (hn : (unseen hist).card = n + 1) :
    tot L H hist = ∑ x ∈ unseen hist,
      (n.factorial * ((VS H hist).filter (fun h => L hist x ≠ h x)).card
        + tot L H ((x, false) :: hist) + tot L H ((x, true) :: hist)) := by
  unfold tot
  rw [hn]
  simp only [orderSum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  have hcard : ((unseen hist).erase x).card = n := by
    rw [Finset.card_erase_of_mem hx, hn]; rfl
  simp only [mistakesFrom]
  have h1 : ∀ h ∈ VS H hist, orderSum n ((unseen hist).erase x)
      (fun τ => (if L hist x = h x then 0 else 1) + mistakesFrom L h ((x, h x) :: hist) τ)
      = n.factorial * (if L hist x = h x then 0 else 1)
        + orderSum n ((unseen hist).erase x) (mistakesFrom L h ((x, h x) :: hist)) :=
    fun h _ => orderSum_add_const n _ hcard _ _
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h2 : ∑ h ∈ VS H hist, (if L hist x = h x then 0 else 1)
      = ((VS H hist).filter (fun h => L hist x ≠ h x)).card := by
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro h _
    by_cases hh : L hist x = h x <;> simp [hh]
  rw [h2]
  have h3 : ∑ h ∈ VS H hist, orderSum n ((unseen hist).erase x) (mistakesFrom L h ((x, h x) :: hist))
      = tot L H ((x, false) :: hist) + tot L H ((x, true) :: hist) := by
    unfold tot
    rw [unseen_cons, unseen_cons, hcard, ← restrict_VS, ← restrict_VS]
    unfold restrict
    rw [← Finset.sum_filter_add_sum_filter_not (VS H hist) (fun h => h x = false)]
    have e : (VS H hist).filter (fun h => ¬ h x = false) = (VS H hist).filter (fun h => h x = true) := by
      ext h; simp
    rw [e]
    congr 1
    · apply Finset.sum_congr rfl
      intro h hh
      rw [(Finset.mem_filter.1 hh).2]
    · apply Finset.sum_congr rfl
      intro h hh
      rw [(Finset.mem_filter.1 hh).2]
  rw [h3]
  unfold tot
  ring

theorem feasible_not_shatters (L : Learner m) (H : Finset (Hyp m)) (hist : List (Fin m × Bool))
    (b : ℕ) (hF : Feasible L H hist b) : ¬ Shatters (VS H hist) (b + 1) := by
  intro hS
  obtain ⟨h, hh, xs, hnd, hxs, hle⟩ := force L H (b + 1) hist hS
  have := hF h hh xs hnd (fun x hx => mem_unseen.2 (fun e he => hxs x hx e he))
  omega

theorem feasible_allowed (L : Learner m) (H : Finset (Hyp m)) (hist : List (Fin m × Bool))
    (b : ℕ) (hF : Feasible L H hist b) (x : Fin m) (hx : x ∈ unseen hist) :
    ¬ Shatters (restrict (VS H hist) x (!L hist x)) b := by
  intro hS
  rw [restrict_VS] at hS
  obtain ⟨h, hh, xs, hnd, hxs, hle⟩ := force L H b _ hS
  have hhx : h x = !L hist x := by
    have := (Finset.mem_filter.1 hh).2 (x, !L hist x) (by simp)
    simpa using this
  have hhp : h ∈ VS H hist := by
    refine Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hh).1, fun e he => ?_⟩
    exact (Finset.mem_filter.1 hh).2 e (List.mem_cons_of_mem _ he)
  have hxxs : x ∉ xs := fun hm => hxs x hm (x, !L hist x) (by simp) rfl
  have hnd' : (x :: xs).Nodup := List.nodup_cons.2 ⟨hxxs, hnd⟩
  have hun : ∀ z ∈ x :: xs, z ∈ unseen hist := by
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hx
    · exact mem_unseen.2 (fun e he => hxs z hz e (List.mem_cons_of_mem _ he))
  have := hF h hhp (x :: xs) hnd' hun
  simp only [mistakesFrom, hhx] at this
  cases hp : L hist x <;> simp [hp] at this hle <;> omega

theorem feasible_child (L : Learner m) (H : Finset (Hyp m)) (hist : List (Fin m × Bool))
    (b : ℕ) (hF : Feasible L H hist b) (x : Fin m) (hx : x ∈ unseen hist) (y : Bool) :
    Feasible L H ((x, y) :: hist) (if L hist x = y then b else b - 1) := by
  intro h hh xs hnd hun
  have hhx : h x = y := by
    have := (Finset.mem_filter.1 hh).2 (x, y) (by simp)
    simpa using this
  have hhp : h ∈ VS H hist := by
    refine Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hh).1, fun e he => ?_⟩
    exact (Finset.mem_filter.1 hh).2 e (List.mem_cons_of_mem _ he)
  have hxxs : x ∉ xs := fun hm => by
    have := mem_unseen.1 (hun x hm) (x, y) (by simp)
    exact this rfl
  have hnd' : (x :: xs).Nodup := List.nodup_cons.2 ⟨hxxs, hnd⟩
  have hun' : ∀ z ∈ x :: xs, z ∈ unseen hist := by
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hx
    · exact mem_unseen.2 (fun e he => mem_unseen.1 (hun z hz) e (List.mem_cons_of_mem _ he))
  have := hF h hhp (x :: xs) hnd' hun'
  simp only [mistakesFrom, hhx] at this
  split_ifs with hp <;> simp [hp] at this <;> omega

/-- Backward induction: any potential `Ψ` satisfying the one-step inequality for every prediction
rule that keeps the worst-case bound is a lower bound for the total of every learner that keeps it. -/
theorem lower_bound (L : Learner m) (H : Finset (Hyp m)) (Ψ : List (Fin m × Bool) → ℕ → ℕ)
    (P : List (Fin m × Bool) → Prop)
    (hP : ∀ hist x y, P hist → x ∈ unseen hist → P ((x, y) :: hist))
    (hempty : ∀ hist b, VS H hist = ∅ → Ψ hist b = 0)
    (hbase : ∀ hist b, (unseen hist).card = 0 → Ψ hist b = 0)
    (hstep : ∀ hist b n, P hist → (unseen hist).card = n + 1 → (VS H hist).Nonempty →
      ¬ Shatters (VS H hist) (b + 1) →
      ∀ p : Fin m → Bool, (∀ x ∈ unseen hist, ¬ Shatters (restrict (VS H hist) x (!p x)) b) →
        Ψ hist b ≤ ∑ x ∈ unseen hist, (n.factorial * (restrict (VS H hist) x (!p x)).card
          + Ψ ((x, p x) :: hist) b + Ψ ((x, !p x) :: hist) (b - 1))) :
    ∀ (n : ℕ) (hist : List (Fin m × Bool)) (b : ℕ), P hist → (unseen hist).card = n →
      Feasible L H hist b → Ψ hist b ≤ tot L H hist := by
  intro n
  induction n with
  | zero =>
    intro hist b _ hn _
    rw [hbase hist b hn]
    exact Nat.zero_le _
  | succ n ih =>
    intro hist b hPh hn hF
    by_cases hV : (VS H hist).Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty] at hV
      rw [hempty hist b hV]
      exact Nat.zero_le _
    have hS := feasible_not_shatters L H hist b hF
    have hall : ∀ x ∈ unseen hist, ¬ Shatters (restrict (VS H hist) x (!L hist x)) b :=
      fun x hx => feasible_allowed L H hist b hF x hx
    refine (hstep hist b n hPh hn hV hS (L hist) hall).trans ?_
    rw [tot_step L H hist n hn]
    apply Finset.sum_le_sum
    intro x hx
    have hc : ∀ y : Bool, (unseen ((x, y) :: hist)).card = n := by
      intro y
      rw [unseen_cons, Finset.card_erase_of_mem hx, hn]
      rfl
    have hfil : ((VS H hist).filter (fun h => L hist x ≠ h x)).card
        = (restrict (VS H hist) x (!L hist x)).card := by
      unfold restrict
      congr 1
      ext h
      simp only [Finset.mem_filter]
      cases L hist x <;> cases h x <;> simp
    have f1 := feasible_child L H hist b hF x hx (L hist x)
    have f2 := feasible_child L H hist b hF x hx (!L hist x)
    rw [if_pos rfl] at f1
    rw [if_neg (by cases L hist x <;> simp)] at f2
    have c1 := ih ((x, L hist x) :: hist) b (hP hist x _ hPh hx) (hc _) f1
    have c2 := ih ((x, !L hist x) :: hist) (b - 1) (hP hist x _ hPh hx) (hc _) f2
    rw [hfil]
    cases hp : L hist x
    · rw [hp] at c1 c2
      simp only [Bool.not_false] at c2 ⊢
      omega
    · rw [hp] at c1 c2
      simp only [Bool.not_true] at c2 ⊢
      omega

/-- The same induction with equality replaced by an upper bound, for one fixed learner. -/
theorem upper_bound (L : Learner m) (H : Finset (Hyp m)) (Ψ : List (Fin m × Bool) → ℕ)
    (P : List (Fin m × Bool) → Prop)
    (hP : ∀ hist x y, P hist → x ∈ unseen hist → P ((x, y) :: hist))
    (hstep : ∀ hist n, P hist → (unseen hist).card = n + 1 → (VS H hist).Nonempty →
      ∑ x ∈ unseen hist, (n.factorial * (restrict (VS H hist) x (!L hist x)).card
          + Ψ ((x, false) :: hist) + Ψ ((x, true) :: hist)) ≤ Ψ hist) :
    ∀ (n : ℕ) (hist : List (Fin m × Bool)), P hist → (unseen hist).card = n → tot L H hist ≤ Ψ hist := by
  intro n
  induction n with
  | zero =>
    intro hist _ hn
    unfold tot
    rw [hn]
    simp [orderSum, mistakesFrom]
  | succ n ih =>
    intro hist hPh hn
    by_cases hV : (VS H hist).Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty] at hV
      unfold tot
      rw [hV]
      simp
    refine le_trans ?_ (hstep hist n hPh hn hV)
    rw [tot_step L H hist n hn]
    apply Finset.sum_le_sum
    intro x hx
    have hc : ∀ y : Bool, (unseen ((x, y) :: hist)).card = n := by
      intro y
      rw [unseen_cons, Finset.card_erase_of_mem hx, hn]
      rfl
    have hfil : ((VS H hist).filter (fun h => L hist x ≠ h x)).card
        = (restrict (VS H hist) x (!L hist x)).card := by
      unfold restrict
      congr 1
      ext h
      simp only [Finset.mem_filter]
      cases L hist x <;> cases h x <;> simp
    rw [hfil]
    have c1 := ih ((x, false) :: hist) (hP hist x _ hPh hx) (hc _)
    have c2 := ih ((x, true) :: hist) (hP hist x _ hPh hx) (hc _)
    omega

/-- At the root, `tot` is the numerator of `mean`. -/
theorem tot_nil (L : Learner m) :
    tot L (intervals m) [] = ∑ h ∈ intervals m, ∑ σ : Equiv.Perm (Fin m), mistakes L h (List.ofFn σ) := by
  unfold tot
  rw [VS_nil]
  have hu : unseen ([] : List (Fin m × Bool)) = Finset.univ := by
    ext x; simp [unseen]
  rw [hu, Finset.card_univ, Fintype.card_fin]
  apply Finset.sum_congr rfl
  intro h _
  rw [sum_perm_eq_orderSum]
  rfl

end LearnerMean

/-! # Concrete version spaces of intervals after a history -/

namespace LearnerMean.Conc

/-- the pieces left of a gap (s, L) after the point x in it is labelled negative -/
def pieces (s L x : ℕ) : List (ℕ × ℕ) :=
  (if x - s = 0 then [] else [(s, x - s)]) ++
  (if s + L - (x + 1) = 0 then [] else [(x + 1, s + L - (x + 1))])

/-- split the (first) gap containing x at x -/
def splitG : List (ℕ × ℕ) → ℕ → List (ℕ × ℕ)
  | [], _ => []
  | g :: t, x => if g.1 ≤ x ∧ x < g.1 + g.2 then pieces g.1 g.2 x ++ t else g :: splitG t x

/-- the (first) gap containing x -/
def gapOf : List (ℕ × ℕ) → ℕ → ℕ × ℕ
  | [], _ => (0, 0)
  | g :: t, x => if g.1 ≤ x ∧ x < g.1 + g.2 then g else gapOf t x

end LearnerMean.Conc

namespace LearnerMean

open Conc

/-- Concrete state. `pre gaps`: no positive seen; `gaps` lists (start, length) of the maximal runs
of unseen points. `post l lo hi r`: consistent intervals are [a,b] with l ≤ a ≤ lo, hi ≤ b ≤ r. -/
inductive CState | pre (gaps : List (ℕ × ℕ)) | post (l lo hi r : ℕ)

def upd : CState → ℕ → Bool → CState
  | .pre gaps, x, true => .post (gapOf gaps x).1 x x ((gapOf gaps x).1 + (gapOf gaps x).2 - 1)
  | .pre gaps, x, false => .pre (splitG gaps x)
  | .post l lo hi r, x, true => .post l (min lo x) (max hi x) r
  | .post l lo hi r, x, false =>
      if x < lo then .post (max l (x + 1)) lo hi r
      else if hi < x then .post l lo hi (min r (x - 1)) else .post l lo hi r

def st {m : ℕ} : List (Fin m × Bool) → CState
  | [] => .pre (if m = 0 then [] else [(0, m)])
  | (x, y) :: h => upd (st h) x.val y

def sortL (l : List ℕ) : List ℕ := l.foldr DP.ins []

inductive AState | pre (g : List ℕ) | post (kL kR : ℕ)
deriving DecidableEq

def absC : CState → AState
  | .pre gaps => .pre (sortL (gaps.map Prod.snd))
  | .post l lo hi r => .post (lo - l) (r - hi)

def uncertain : CState → ℕ → Prop
  | .pre gaps, x => ∃ g ∈ gaps, g.1 ≤ x ∧ x < g.1 + g.2
  | .post l lo hi r, x => (l ≤ x ∧ x < lo) ∨ (hi < x ∧ x ≤ r)

instance instDecUncertain (c : CState) (x : ℕ) : Decidable (uncertain c x) := by
  cases c <;> unfold uncertain <;> infer_instance

def sizeA : AState → ℕ
  | .pre g => DP.vPre g
  | .post kL kR => (kL + 1) * (kR + 1)

end LearnerMean

namespace LearnerMean.Conc

open Finset

/-! ## Invariant -/

def Dj (g g' : ℕ × ℕ) : Prop := g.1 + g.2 ≤ g'.1 ∨ g'.1 + g'.2 ≤ g.1

def Good (m : ℕ) (hist : List (Fin m × Bool)) : CState → Prop
  | .pre gaps =>
      (∀ e ∈ hist, e.2 = false) ∧
      (∀ g ∈ gaps, 0 < g.2 ∧ g.1 + g.2 ≤ m) ∧
      gaps.Pairwise Dj ∧
      (∀ x : Fin m, x ∈ unseen hist ↔ ∃ g ∈ gaps, g.1 ≤ x.val ∧ x.val < g.1 + g.2) ∧
      (∀ g ∈ gaps, (g.1 = 0 ∨ ∃ e ∈ hist, e.1.val + 1 = g.1) ∧
                   (g.1 + g.2 = m ∨ ∃ e ∈ hist, e.1.val = g.1 + g.2)) ∧
      (gaps.map (fun g => g.2 + 1)).sum ≤ m + 1
  | .post l lo hi r =>
      l ≤ lo ∧ lo ≤ hi ∧ hi ≤ r ∧ r < m ∧
      (l = 0 ∨ ∃ e ∈ hist, e.2 = false ∧ e.1.val + 1 = l) ∧
      (r + 1 = m ∨ ∃ e ∈ hist, e.2 = false ∧ e.1.val = r + 1) ∧
      (∀ e ∈ hist, e.2 = false → e.1.val < l ∨ r < e.1.val) ∧
      (∀ e ∈ hist, e.2 = true → lo ≤ e.1.val ∧ e.1.val ≤ hi) ∧
      (∃ e ∈ hist, e.2 = true ∧ e.1.val = lo) ∧ (∃ e ∈ hist, e.2 = true ∧ e.1.val = hi)

/-- the semantic content of a state -/
def memS (m : ℕ) : CState → Hyp m → Prop
  | .pre gaps, h => h = (fun _ => false) ∨
      ∃ g ∈ gaps, ∃ a b, g.1 ≤ a ∧ a ≤ b ∧ b < g.1 + g.2 ∧ h = interval a b
  | .post l lo hi r, h => ∃ a b, l ≤ a ∧ a ≤ lo ∧ hi ≤ b ∧ b ≤ r ∧ h = interval a b

/-! ## Basic facts -/

theorem mem_unseenC {m : ℕ} {hist : List (Fin m × Bool)} {x : Fin m} :
    x ∈ unseen hist ↔ ∀ e ∈ hist, e.1 ≠ x := by
  simp [unseen]

theorem mem_unseen_consC {m : ℕ} {hist : List (Fin m × Bool)} {x z : Fin m} {y : Bool} :
    z ∈ unseen ((x, y) :: hist) ↔ x ≠ z ∧ z ∈ unseen hist := by
  simp [unseen]

theorem mem_VS_consC {m : ℕ} {H : Finset (Hyp m)} {hist : List (Fin m × Bool)} {x : Fin m}
    {y : Bool} {h : Hyp m} : h ∈ VS H ((x, y) :: hist) ↔ h ∈ VS H hist ∧ h x = y := by
  rw [← restrict_VS]
  simp [restrict]

theorem mem_intervals {m : ℕ} (h : Hyp m) :
    h ∈ intervals m ↔ h = (fun _ => false) ∨ ∃ a b, a ≤ b ∧ b < m ∧ h = interval a b := by
  unfold intervals
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (h0 | ⟨⟨a, b⟩, hab, rfl⟩)
    · exact Or.inl h0
    · exact Or.inr ⟨a.val, b.val, hab, b.isLt, rfl⟩
  · rintro (h0 | ⟨a, b, hab, hb, rfl⟩)
    · exact Or.inl h0
    · exact Or.inr ⟨(⟨a, by omega⟩, ⟨b, hb⟩), hab, rfl⟩

theorem interval_inj {m a b a' b' : ℕ} (h1 : a ≤ b) (h2 : b < m) (h1' : a' ≤ b') (h2' : b' < m)
    (h : (interval a b : Hyp m) = interval a' b') : a = a' ∧ b = b' := by
  have key : ∀ x : Fin m, (a ≤ x.val ∧ x.val ≤ b) ↔ (a' ≤ x.val ∧ x.val ≤ b') := fun x => by
    have := congrFun h x
    simp only [interval] at this
    exact decide_eq_decide.1 this
  have k1 := key ⟨a, by omega⟩
  have k2 := key ⟨a', by omega⟩
  have k3 := key ⟨b, h2⟩
  have k4 := key ⟨b', h2'⟩
  simp only at k1 k2 k3 k4
  omega

theorem interval_ne_empty {m a b : ℕ} (h1 : a ≤ b) (h2 : b < m) :
    (interval a b : Hyp m) ≠ fun _ => false := by
  intro h
  have := congrFun h ⟨a, by omega⟩
  simp [interval] at this <;> omega

theorem card_pairs_le (m : ℕ) :
    ((Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 ≤ p.2)).card = m * (m + 1) / 2 := by
  have h1 : ((Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 ≤ p.2)).card
      = ∑ b : Fin m, (b.val + 1) := by
    rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [← Finset.card_filter, ← Fin.card_Iic]
    congr 1
    ext a
    simp
  have h2 : ∑ b : Fin m, (b.val + 1) = ∑ i ∈ Finset.range m, (i + 1) :=
    Fin.sum_univ_eq_sum_range (fun i => i + 1) m
  have h3 : ∑ i ∈ Finset.range m, (i + 1) = ∑ i ∈ Finset.range (m + 1), i := by
    rw [Finset.sum_range_succ']
    simp
  have h4 := Finset.sum_range_id_mul_two (m + 1)
  rw [h1, h2, h3]
  simp only [Nat.add_sub_cancel] at h4
  rw [Nat.mul_comm m]
  omega

theorem card_intervals (m : ℕ) : (intervals m).card = 1 + m * (m + 1) / 2 := by
  have hinj : Set.InjOn (fun p : Fin m × Fin m => (interval p.1.val p.2.val : Hyp m))
      ↑((Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 ≤ p.2)) := by
    rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hab hab'
    obtain ⟨h1, h2⟩ := interval_inj (m := m) hab b.isLt hab' b'.isLt h
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  have hnot : (fun _ => false : Hyp m) ∉
      ((Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 ≤ p.2)).image
        (fun p => (interval p.1.val p.2.val : Hyp m)) := by
    rw [Finset.mem_image]
    rintro ⟨p, hp, h⟩
    rw [Finset.mem_filter] at hp
    exact interval_ne_empty (m := m) hp.2 p.2.isLt h
  unfold intervals
  rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn hinj, card_pairs_le]
  omega

/-! ## Sorting -/

theorem ins_eq (a : ℕ) (l : List ℕ) : DP.ins a l = l.orderedInsert (· ≤ ·) a := by
  induction l with
  | nil => rfl
  | cons b t ih => simp [DP.ins, List.orderedInsert, ih]

theorem sortL_eq (l : List ℕ) : sortL l = l.insertionSort (· ≤ ·) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    show DP.ins a (sortL t) = _
    rw [ih, ins_eq]
    rfl

theorem eq_of_perm_sorted {l₁ l₂ : List ℕ} (hp : l₁.Perm l₂) (h₁ : l₁.Pairwise (· ≤ ·))
    (h₂ : l₂.Pairwise (· ≤ ·)) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact (List.nil_perm.1 hp).symm
  | cons a t ih =>
    cases l₂ with
    | nil => exact absurd (List.perm_nil.1 hp) (by simp)
    | cons b t' =>
      rw [List.pairwise_cons] at h₁ h₂
      have hab : a = b := by
        have ha : a ∈ b :: t' := hp.subset (by simp)
        have hb : b ∈ a :: t := hp.symm.subset (by simp)
        rcases List.mem_cons.1 ha with h | h
        · exact h
        · rcases List.mem_cons.1 hb with h' | h'
          · exact h'.symm
          · have := h₁.1 b h'
            have := h₂.1 a h
            omega
      subst hab
      rw [ih (List.Perm.cons_inv hp) h₁.2 h₂.2]

theorem sortL_perm (l : List ℕ) : (sortL l).Perm l := by
  rw [sortL_eq]; exact List.perm_insertionSort _ _

theorem sortL_sorted (l : List ℕ) : (sortL l).Pairwise (· ≤ ·) := by
  rw [sortL_eq]; exact List.pairwise_insertionSort _ _

theorem ins_perm (a : ℕ) (l : List ℕ) : (DP.ins a l).Perm (a :: l) := by
  rw [ins_eq]; exact List.perm_orderedInsert _ _ _

theorem ins_sorted (a : ℕ) (l : List ℕ) (h : l.Pairwise (· ≤ ·)) :
    (DP.ins a l).Pairwise (· ≤ ·) := by
  rw [ins_eq]; exact List.Pairwise.orderedInsert a l h

theorem splitGap_perm (g : List ℕ) (L i : ℕ) :
    (DP.splitGap g L i).Perm ((if i - 1 = 0 then [] else [i - 1]) ++
      (if L - i = 0 then [] else [L - i]) ++ g.erase L) := by
  unfold DP.splitGap
  split_ifs with h1 h2 h2
  · simp
  · simpa using ins_perm (L - i) (g.erase L)
  · simpa using ins_perm (i - 1) (g.erase L)
  · simp only [List.singleton_append, List.cons_append, List.nil_append]
    exact (ins_perm _ _).trans ((List.Perm.cons _ (ins_perm _ _)).trans (List.Perm.swap _ _ _))

theorem splitGap_sorted (g : List ℕ) (L i : ℕ) (h : g.Pairwise (· ≤ ·)) :
    (DP.splitGap g L i).Pairwise (· ≤ ·) := by
  have he : (g.erase L).Pairwise (· ≤ ·) := h.erase L
  unfold DP.splitGap
  split_ifs
  · exact he
  · exact ins_sorted _ _ he
  · exact ins_sorted _ _ he
  · exact ins_sorted _ _ (ins_sorted _ _ he)

theorem pieces_snd (s L x : ℕ) : (pieces s L x).map Prod.snd =
    (if x - s = 0 then [] else [x - s]) ++ (if s + L - (x + 1) = 0 then [] else [s + L - (x + 1)]) := by
  unfold pieces; split_ifs <;> simp

theorem sortL_splitG (A B : List (ℕ × ℕ)) (s L x : ℕ) (hx : s ≤ x ∧ x < s + L) :
    sortL ((A ++ pieces s L x ++ B).map Prod.snd) =
      DP.splitGap (sortL ((A ++ (s, L) :: B).map Prod.snd)) L (x - s + 1) := by
  apply eq_of_perm_sorted _ (sortL_sorted _) (splitGap_sorted _ _ _ (sortL_sorted _))
  have e1 : x - s + 1 - 1 = x - s := by omega
  have e2 : L - (x - s + 1) = s + L - (x + 1) := by omega
  refine (sortL_perm _).trans (List.Perm.trans ?_ (splitGap_perm _ _ _).symm)
  rw [e1, e2]
  have h3 : ((sortL ((A ++ (s, L) :: B).map Prod.snd)).erase L).Perm ((A ++ B).map Prod.snd) := by
    have : (sortL ((A ++ (s, L) :: B).map Prod.snd)).Perm (L :: (A ++ B).map Prod.snd) := by
      refine (sortL_perm _).trans ?_
      simp only [List.map_append, List.map_cons]
      exact List.perm_middle
    simpa using this.erase L
  refine List.Perm.trans ?_ (List.Perm.append_left _ h3.symm)
  rw [List.map_append, List.map_append, pieces_snd, List.perm_iff_count]
  intro a
  simp only [List.map_append, List.count_append]
  omega

theorem two_tri (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd

theorem tri_split (j k : ℕ) : (j + k + 1) * (j + k + 1 + 1) / 2 =
    j * (j + 1) / 2 + k * (k + 1) / 2 + (j + 1) * (k + 1) := by
  have h1 := two_tri j
  have h2 := two_tri k
  have h3 : (j + k + 1) * (j + k + 1 + 1) =
      2 * (j * (j + 1) / 2 + k * (k + 1) / 2 + (j + 1) * (k + 1)) := by
    have e : 2 * (j * (j + 1) / 2 + k * (k + 1) / 2 + (j + 1) * (k + 1)) =
        2 * (j * (j + 1) / 2) + 2 * (k * (k + 1) / 2) + 2 * ((j + 1) * (k + 1)) := by ring
    rw [e, h1, h2]; ring
  rw [h3, Nat.mul_div_cancel_left _ (by norm_num)]

theorem vPre_perm {g g' : List ℕ} (h : g.Perm g') : DP.vPre g = DP.vPre g' := by
  unfold DP.vPre; rw [(h.map _).sum_eq]

theorem sum_opt (v : ℕ) :
    ((if v = 0 then [] else [v]).map (fun L => L * (L + 1) / 2)).sum = v * (v + 1) / 2 := by
  split_ifs with h <;> simp [h]

theorem vPre_splitGap (g : List ℕ) (L j : ℕ) (hL : L ∈ g) (hj : j < L) :
    DP.vPre (DP.splitGap g L (j + 1)) + (j + 1) * (L - j) = DP.vPre g := by
  rw [vPre_perm (splitGap_perm g L (j + 1)), vPre_perm (List.perm_cons_erase hL)]
  obtain ⟨k, rfl⟩ : ∃ k, L = j + k + 1 := ⟨L - (j + 1), by omega⟩
  have e1 : j + 1 - 1 = j := by omega
  have e2 : j + k + 1 - (j + 1) = k := by omega
  have e3 : j + k + 1 - j = k + 1 := by omega
  rw [e1, e2, e3]
  unfold DP.vPre
  simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, sum_opt]
  have := tri_split j k
  linarith

/-! ## Gap lists -/

theorem gap_decomp (gaps : List (ℕ × ℕ)) (hpw : gaps.Pairwise Dj) (s L x : ℕ)
    (hmem : (s, L) ∈ gaps) (hx : s ≤ x ∧ x < s + L) :
    ∃ A B, gaps = A ++ (s, L) :: B ∧ ∀ g ∈ A, ¬(g.1 ≤ x ∧ x < g.1 + g.2) := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hmem
  refine ⟨A, B, rfl, fun g hg hgx => ?_⟩
  rw [List.pairwise_append] at hpw
  have := hpw.2.2 g hg (s, L) (by simp)
  simp only [Dj] at this
  omega

theorem splitG_app (A B : List (ℕ × ℕ)) (s L x : ℕ) (hA : ∀ g ∈ A, ¬(g.1 ≤ x ∧ x < g.1 + g.2))
    (hx : s ≤ x ∧ x < s + L) :
    splitG (A ++ (s, L) :: B) x = A ++ pieces s L x ++ B ∧ gapOf (A ++ (s, L) :: B) x = (s, L) := by
  induction A with
  | nil => simp [splitG, gapOf, hx]
  | cons g A ih =>
    have hg := hA g (by simp)
    have ih' := ih (fun g' hg' => hA g' (List.mem_cons_of_mem _ hg'))
    simp only [List.cons_append, splitG, gapOf, if_neg hg, ih'.1, ih'.2]
    simp

theorem mem_pieces {s L x : ℕ} {g : ℕ × ℕ} :
    g ∈ pieces s L x ↔ (g = (s, x - s) ∧ x - s ≠ 0) ∨
      (g = (x + 1, s + L - (x + 1)) ∧ s + L - (x + 1) ≠ 0) := by
  unfold pieces; split_ifs <;> simp_all

theorem pieces_sum (s L x : ℕ) (hx : s ≤ x ∧ x < s + L) :
    ((pieces s L x).map (fun g => g.2 + 1)).sum ≤ L + 1 := by
  unfold pieces; split_ifs <;> simp <;> omega

theorem pieces_pairwise (s L x : ℕ) : (pieces s L x).Pairwise Dj := by
  unfold pieces; split_ifs <;> simp [Dj] <;> omega

theorem pairwise_replace {R : ℕ × ℕ → ℕ × ℕ → Prop} {A B P : List (ℕ × ℕ)} {a : ℕ × ℕ}
    (h : (A ++ a :: B).Pairwise R) (hP : P.Pairwise R)
    (h1 : ∀ p ∈ P, ∀ c, R c a → R c p) (h2 : ∀ p ∈ P, ∀ c, R a c → R p c) :
    (A ++ P ++ B).Pairwise R := by
  rw [List.pairwise_append, List.pairwise_cons] at h
  obtain ⟨hA, ⟨haB, hB⟩, hAB⟩ := h
  rw [List.pairwise_append, List.pairwise_append]
  refine ⟨⟨hA, hP, fun c hc p hp => h1 p hp c (hAB c hc a (by simp))⟩, hB, ?_⟩
  intro c hc d hd
  rcases List.mem_append.1 hc with hc | hc
  · exact hAB c hc d (by simp [hd])
  · exact h2 c hc d (haB d hd)

/-! ## Semantics of Good states -/

theorem mem_VS_iff {m : ℕ} (hist : List (Fin m × Bool)) (c : CState) (hg : Good m hist c)
    (h : Hyp m) : h ∈ VS (intervals m) hist ↔ memS m c h := by
  unfold VS
  rw [Finset.mem_filter, mem_intervals]
  cases c with
  | pre gaps =>
    obtain ⟨hf, hlen, hpw, hun, hmax, -⟩ := hg
    simp only [memS]
    constructor
    · rintro ⟨h0 | ⟨a, b, hab, hb, rfl⟩, hcons⟩
      · exact Or.inl h0
      · right
        have hau : (⟨a, by omega⟩ : Fin m) ∈ unseen hist := by
          rw [mem_unseenC]
          intro e he hea
          have := hcons e he
          rw [hf e he] at this
          have hv : e.1.val = a := by rw [hea]
          simp [interval] at this
          omega
        obtain ⟨g, hg, hga1, hga2⟩ := (hun _).1 hau
        have ha1 : g.1 ≤ a := hga1
        have ha2 : a < g.1 + g.2 := hga2
        refine ⟨g, hg, a, b, hga1, hab, ?_, rfl⟩
        by_contra hlt
        obtain ⟨-, hend⟩ := hmax g hg
        rcases hend with hend | ⟨e, he, he1⟩
        · omega
        · have := hcons e he
          rw [hf e he] at this
          simp [interval] at this
          omega
    · rintro (h0 | ⟨g, hg, a, b, h1, h2, h3, rfl⟩)
      · subst h0
        exact ⟨Or.inl rfl, fun e he => by simp [hf e he]⟩
      · obtain ⟨hpos, hend⟩ := hlen g hg
        refine ⟨Or.inr ⟨a, b, h2, by omega, rfl⟩, fun e he => ?_⟩
        rw [hf e he]
        simp only [interval, decide_eq_false_iff_not]
        intro hae
        have : e.1 ∈ unseen hist := (hun e.1).2 ⟨g, hg, by omega, by omega⟩
        exact (mem_unseenC.1 this) e he rfl
  | post l lo hi r =>
    obtain ⟨g1, g2, g3, g4, hl, hr, hneg, hpos, ⟨elo, elo1, elo2, elo3⟩,
      ⟨ehi, ehi1, ehi2, ehi3⟩⟩ := hg
    simp only [memS]
    constructor
    · rintro ⟨h0 | ⟨a, b, hab, hb, rfl⟩, hcons⟩
      · exfalso
        have := hcons elo elo1
        rw [h0, elo2] at this
        simp at this
      · have c1 := hcons elo elo1
        have c2 := hcons ehi ehi1
        rw [elo2] at c1
        rw [ehi2] at c2
        simp [interval] at c1 c2
        refine ⟨a, b, ?_, by omega, by omega, ?_, rfl⟩
        · rcases hl with hl | ⟨e, he, he2, he1⟩
          · omega
          · by_contra hlt
            have := hcons e he
            rw [he2] at this
            simp [interval] at this
            omega
        · rcases hr with hr | ⟨e, he, he2, he1⟩
          · omega
          · by_contra hlt
            have := hcons e he
            rw [he2] at this
            simp [interval] at this
            omega
    · rintro ⟨a, b, h1, h2, h3, h4, rfl⟩
      refine ⟨Or.inr ⟨a, b, by omega, by omega, rfl⟩, fun e he => ?_⟩
      cases hy : e.2
      · have := hneg e he hy
        simp [interval]
        omega
      · have := hpos e he hy
        simp [interval]
        omega

theorem card_post {m : ℕ} (hist : List (Fin m × Bool)) (l lo hi r : ℕ)
    (hg : Good m hist (.post l lo hi r)) :
    (VS (intervals m) hist).card = (lo - l + 1) * (r - hi + 1) := by
  have hset : VS (intervals m) hist =
      (Finset.Icc l lo ×ˢ Finset.Icc hi r).image (fun p => (interval p.1 p.2 : Hyp m)) := by
    ext h
    rw [mem_VS_iff hist _ hg h, Finset.mem_image]
    simp only [memS, Finset.mem_product, Finset.mem_Icc, Prod.exists]
    constructor
    · rintro ⟨a, b, h1, h2, h3, h4, rfl⟩
      exact ⟨a, b, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
    · rintro ⟨a, b, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
      exact ⟨a, b, h1, h2, h3, h4, rfl⟩
  obtain ⟨g1, g2, g3, g4, -⟩ := hg
  rw [hset, Finset.card_image_of_injOn, Finset.card_product, Nat.card_Icc, Nat.card_Icc]
  · congr 1 <;> omega
  · rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' h
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_Icc, Set.mem_Icc] at hab hab'
    obtain ⟨e1, e2⟩ := interval_inj (m := m) (by omega) (by omega) (by omega) (by omega) h
    exact Prod.ext e1 e2

/-! ## The invariant is preserved -/

theorem good_nil (m : ℕ) : Good m [] (st ([] : List (Fin m × Bool))) := by
  simp only [st]
  split_ifs with hm
  · simp only [Good]
    refine ⟨by simp, by simp, List.Pairwise.nil, fun x => ?_, by simp, by simp⟩
    exact absurd x.isLt (by omega)
  · simp only [Good]
    refine ⟨by simp, ?_, List.pairwise_singleton _ _, fun x => ?_, ?_, ?_⟩
    · simp; omega
    · simp [unseen]
    · simp
    · simp

theorem good_step {m : ℕ} (hist : List (Fin m × Bool)) (c : CState) (hg : Good m hist c)
    (x : Fin m) (y : Bool) (hx : x ∈ unseen hist)
    (hne : (VS (intervals m) ((x, y) :: hist)).Nonempty) :
    Good m ((x, y) :: hist) (upd c x.val y) := by
  obtain ⟨h, hh⟩ := hne
  rw [mem_VS_consC] at hh
  obtain ⟨hhV, hhx⟩ := hh
  rw [mem_VS_iff hist c hg] at hhV
  cases c with
  | pre gaps =>
    obtain ⟨hf, hlen, hpw, hun, hmax, hsum⟩ := hg
    obtain ⟨⟨s, L⟩, hsL, hxs⟩ := (hun x).1 hx
    simp only at hxs
    obtain ⟨A, B, rfl, hA⟩ := gap_decomp _ hpw s L x.val hsL hxs
    obtain ⟨hsplit, hgap⟩ := splitG_app A B s L x.val hA hxs
    obtain ⟨hL0, hLm⟩ := hlen (s, L) hsL
    obtain ⟨hst, hen⟩ := hmax (s, L) hsL
    simp only at hL0 hLm hst hen
    cases y with
    | true =>
      simp only [upd, hgap, Good]
      refine ⟨by omega, le_refl _, by omega, by omega, ?_, ?_, ?_, ?_,
        ⟨(x, true), by simp, rfl, rfl⟩, ⟨(x, true), by simp, rfl, rfl⟩⟩
      · rcases hst with hst | ⟨e, he, he1⟩
        · exact Or.inl hst
        · exact Or.inr ⟨e, List.mem_cons_of_mem _ he, hf e he, he1⟩
      · rcases hen with hen | ⟨e, he, he1⟩
        · left; omega
        · right; exact ⟨e, List.mem_cons_of_mem _ he, hf e he, by omega⟩
      · intro e he he2
        rcases List.mem_cons.1 he with rfl | he
        · simp at he2
        · by_contra hc
          have hin : e.1 ∈ unseen hist := (hun e.1).2 ⟨(s, L), hsL, by simp; omega, by simp; omega⟩
          exact (mem_unseenC.1 hin) e he rfl
      · intro e he he2
        rcases List.mem_cons.1 he with rfl | he
        · simp
        · rw [hf e he] at he2; simp at he2
    | false =>
      simp only [upd, hsplit, Good]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro e he
        rcases List.mem_cons.1 he with rfl | he
        · rfl
        · exact hf e he
      · intro g hg
        rcases List.mem_append.1 hg with hg | hg
        · rcases List.mem_append.1 hg with hg | hg
          · exact hlen g (by simp [hg])
          · rcases mem_pieces.1 hg with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> simp <;> omega
        · exact hlen g (by simp [hg])
      · refine pairwise_replace hpw (pieces_pairwise s L x.val) ?_ ?_
        · intro p hp c hc
          rcases mem_pieces.1 hp with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> simp [Dj] at hc ⊢ <;> omega
        · intro p hp c hc
          rcases mem_pieces.1 hp with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> simp [Dj] at hc ⊢ <;> omega
      · intro z
        rw [mem_unseen_consC, hun z]
        constructor
        · rintro ⟨hxz, g, hg, hz1, hz2⟩
          have hxz' : x.val ≠ z.val := fun h => hxz (Fin.ext h)
          rcases List.mem_append.1 hg with hg | hg
          · exact ⟨g, by simp [hg], hz1, hz2⟩
          · rcases List.mem_cons.1 hg with rfl | hg
            · simp only at hz1 hz2
              by_cases hzx : z.val < x.val
              · exact ⟨(s, x.val - s), by simp [pieces]; omega, by simp; omega, by simp; omega⟩
              · exact ⟨(x.val + 1, s + L - (x.val + 1)), by simp [pieces]; omega,
                  by simp; omega, by simp; omega⟩
            · exact ⟨g, by simp [hg], hz1, hz2⟩
        · rintro ⟨g, hg, hz1, hz2⟩
          rcases List.mem_append.1 hg with hg | hg
          · rcases List.mem_append.1 hg with hg | hg
            · refine ⟨fun hxz => hA g hg ⟨by rw [hxz]; exact hz1, by rw [hxz]; exact hz2⟩, g,
                by simp [hg], hz1, hz2⟩
            · rcases mem_pieces.1 hg with ⟨rfl, h1⟩ | ⟨rfl, h1⟩
              · simp only at hz1 hz2
                exact ⟨fun hxz => by rw [← hxz] at hz2; omega, (s, L), by simp, hz1, by omega⟩
              · simp only at hz1 hz2
                exact ⟨fun hxz => by rw [← hxz] at hz1; omega, (s, L), by simp, by omega, by omega⟩
          · have hD : Dj (s, L) g := by
              rw [List.pairwise_append, List.pairwise_cons] at hpw
              exact hpw.2.1.1 g hg
            refine ⟨fun hxz => ?_, g, by simp [hg], hz1, hz2⟩
            rw [← hxz] at hz1 hz2
            simp only [Dj] at hD
            omega
      · intro g hg
        have hmono : ∀ g ∈ A ++ (s, L) :: B, ((g.1 = 0 ∨ ∃ e ∈ (x, false) :: hist, e.1.val + 1 = g.1) ∧
            (g.1 + g.2 = m ∨ ∃ e ∈ (x, false) :: hist, e.1.val = g.1 + g.2)) := by
          intro g hg
          obtain ⟨h1, h2⟩ := hmax g hg
          refine ⟨?_, ?_⟩
          · rcases h1 with h1 | ⟨e, he, he1⟩
            · exact Or.inl h1
            · exact Or.inr ⟨e, List.mem_cons_of_mem _ he, he1⟩
          · rcases h2 with h2 | ⟨e, he, he1⟩
            · exact Or.inl h2
            · exact Or.inr ⟨e, List.mem_cons_of_mem _ he, he1⟩
        rcases List.mem_append.1 hg with hg | hg
        · rcases List.mem_append.1 hg with hg | hg
          · exact hmono g (by simp [hg])
          · obtain ⟨hs1, hs2⟩ := hmono (s, L) (by simp)
            simp only at hs1 hs2
            rcases mem_pieces.1 hg with ⟨rfl, h1⟩ | ⟨rfl, h1⟩
            · refine ⟨hs1, Or.inr ⟨(x, false), by simp, ?_⟩⟩
              simp; omega
            · refine ⟨Or.inr ⟨(x, false), by simp, rfl⟩, ?_⟩
              simp only
              have : x.val + 1 + (s + L - (x.val + 1)) = s + L := by omega
              rw [this]; exact hs2
        · exact hmono g (by simp [hg])
      · have := pieces_sum s L x.val hxs
        simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hsum ⊢
        omega
  | post l lo hi r =>
    obtain ⟨g1, g2, g3, g4, hl, hr, hneg, hpos, ⟨elo, elo1, elo2, elo3⟩,
      ⟨ehi, ehi1, ehi2, ehi3⟩⟩ := hg
    obtain ⟨a, b, h1, h2, h3, h4, rfl⟩ := hhV
    simp only [interval] at hhx
    have hl' : l = 0 ∨ ∃ e ∈ (x, y) :: hist, e.2 = false ∧ e.1.val + 1 = l := by
      rcases hl with hl | ⟨e, he, he2, he1⟩
      · exact Or.inl hl
      · exact Or.inr ⟨e, List.mem_cons_of_mem _ he, he2, he1⟩
    have hr' : r + 1 = m ∨ ∃ e ∈ (x, y) :: hist, e.2 = false ∧ e.1.val = r + 1 := by
      rcases hr with hr | ⟨e, he, he2, he1⟩
      · exact Or.inl hr
      · exact Or.inr ⟨e, List.mem_cons_of_mem _ he, he2, he1⟩
    cases y with
    | true =>
      simp only [decide_eq_true_eq] at hhx
      simp only [upd, Good]
      refine ⟨by omega, by omega, by omega, g4, hl', hr', ?_, ?_, ?_, ?_⟩
      · intro e he he2
        rcases List.mem_cons.1 he with rfl | he
        · simp at he2
        · exact hneg e he he2
      · intro e he he2
        rcases List.mem_cons.1 he with rfl | he
        · simp <;> omega
        · have := hpos e he he2; omega
      · by_cases hc : x.val ≤ lo
        · exact ⟨(x, true), by simp, rfl, by simp; omega⟩
        · exact ⟨elo, List.mem_cons_of_mem _ elo1, elo2, by omega⟩
      · by_cases hc : hi ≤ x.val
        · exact ⟨(x, true), by simp, rfl, by simp; omega⟩
        · exact ⟨ehi, List.mem_cons_of_mem _ ehi1, ehi2, by omega⟩
    | false =>
      simp only [decide_eq_false_iff_not] at hhx
      have hpos' : ∀ e ∈ (x, false) :: hist, e.2 = true → lo ≤ e.1.val ∧ e.1.val ≤ hi := by
        intro e he he2
        rcases List.mem_cons.1 he with rfl | he
        · simp at he2
        · exact hpos e he he2
      have elo' : ∃ e ∈ (x, false) :: hist, e.2 = true ∧ e.1.val = lo :=
        ⟨elo, List.mem_cons_of_mem _ elo1, elo2, elo3⟩
      have ehi' : ∃ e ∈ (x, false) :: hist, e.2 = true ∧ e.1.val = hi :=
        ⟨ehi, List.mem_cons_of_mem _ ehi1, ehi2, ehi3⟩
      simp only [upd]
      split_ifs with hlt hgt
      · simp only [Good]
        refine ⟨by omega, g2, g3, g4, ?_, hr', ?_, hpos', elo', ehi'⟩
        · by_cases hc : l ≤ x.val + 1
          · exact Or.inr ⟨(x, false), by simp, rfl, by simp; omega⟩
          · rcases hl' with hl' | ⟨e, he, he2, he1⟩
            · left; omega
            · right; exact ⟨e, he, he2, by omega⟩
        · intro e he he2
          rcases List.mem_cons.1 he with rfl | he
          · left; simp <;> omega
          · have := hneg e he he2; omega
      · simp only [Good]
        refine ⟨g1, g2, by omega, by omega, hl', ?_, ?_, hpos', elo', ehi'⟩
        · by_cases hc : x.val ≤ r + 1
          · exact Or.inr ⟨(x, false), by simp, rfl, by simp; omega⟩
          · rcases hr' with hr' | ⟨e, he, he2, he1⟩
            · left; omega
            · right; exact ⟨e, he, he2, by omega⟩
        · intro e he he2
          rcases List.mem_cons.1 he with rfl | he
          · right; simp; omega
          · have := hneg e he he2; omega
      · exfalso; omega

theorem good_st {m : ℕ} (hist : List (Fin m × Bool)) (hnd : (hist.map Prod.fst).Nodup)
    (hne : (VS (intervals m) hist).Nonempty) : Good m hist (st hist) := by
  induction hist with
  | nil => exact good_nil m
  | cons e hist ih =>
    obtain ⟨x, y⟩ := e
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hne' : (VS (intervals m) hist).Nonempty := by
      obtain ⟨h, hh⟩ := hne
      exact ⟨h, (mem_VS_consC.1 hh).1⟩
    have hx : x ∈ unseen hist := mem_unseenC.2 (fun e he hex => hnd.1 (List.mem_map.2 ⟨e, he, hex⟩))
    exact good_step hist (st hist) (ih hnd.2 hne') x y hx hne

/-- the facts needed about the history in the inductive steps -/
theorem cons_facts {m : ℕ} {hist : List (Fin m × Bool)} {x : Fin m} {y : Bool}
    (hnd : (((x, y) :: hist).map Prod.fst).Nodup) (hne : (VS (intervals m) ((x, y) :: hist)).Nonempty) :
    (hist.map Prod.fst).Nodup ∧ (VS (intervals m) hist).Nonempty ∧ x ∈ unseen hist := by
  simp only [List.map_cons, List.nodup_cons] at hnd
  refine ⟨hnd.2, ?_, mem_unseenC.2 (fun e he hex => hnd.1 (List.mem_map.2 ⟨e, he, hex⟩))⟩
  obtain ⟨h, hh⟩ := hne
  exact ⟨h, (mem_VS_consC.1 hh).1⟩

theorem nodup_cons_of_unseen {m : ℕ} {hist : List (Fin m × Bool)} {x : Fin m} (y : Bool)
    (hnd : (hist.map Prod.fst).Nodup) (hx : x ∈ unseen hist) :
    (((x, y) :: hist).map Prod.fst).Nodup := by
  simp only [List.map_cons, List.nodup_cons]
  refine ⟨fun hm => ?_, hnd⟩
  obtain ⟨e, he, hex⟩ := List.mem_map.1 hm
  exact (mem_unseenC.1 hx) e he hex

theorem card_restrict_add {m : ℕ} (H : Finset (Hyp m)) (x : Fin m) :
    (restrict H x true).card + (restrict H x false).card = H.card := by
  have := Finset.card_filter_add_card_filter_not (s := H) (fun h : Hyp m => h x = true)
  have e : H.filter (fun h => ¬ h x = true) = H.filter (fun h => h x = false) := by
    apply Finset.filter_congr; intro h _; simp
  unfold restrict; rw [← e]; exact this

/-! ## The natural learner -/

theorem lookup_none {m : ℕ} (hist : List (Fin m × Bool)) (x : Fin m) (hx : ∀ e ∈ hist, e.1 ≠ x) :
    lookup hist x = none := by
  induction hist with
  | nil => rfl
  | cons e t ih =>
    obtain ⟨z, y⟩ := e
    have hz : z ≠ x := hx (z, y) (by simp)
    simp only [lookup, if_neg hz]
    exact ih (fun e he => hx e (List.mem_cons_of_mem _ he))

theorem len_filter_range (m l u : ℕ) :
    ((List.range m).filter (fun a => decide (l ≤ a ∧ a ≤ u))).length = min m (u + 1) - l := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : l ≤ n ∧ n ≤ u
    · have : [n].filter (fun a => decide (l ≤ a ∧ a ≤ u)) = [n] := by simp [h]
      rw [this, List.length_singleton]; omega
    · have : [n].filter (fun a => decide (l ≤ a ∧ a ≤ u)) = [] := by simp; omega
      rw [this, List.length_nil]; omega

theorem len_filter_range' (m l u : ℕ) (hu : u < m) :
    ((List.range m).filter (fun a => decide (l ≤ a ∧ a ≤ u))).length = u + 1 - l := by
  rw [len_filter_range]; omega

theorem key_left (m l lo x : ℕ) (hlo : lo < m) (hx : x < lo) (p : ℕ → Bool)
    (hp : ∀ a ∈ List.range m, p a = decide (l ≤ a ∧ a ≤ lo)) :
    decide (((List.range m).filter p).length <
      2 * (((List.range m).filter p).filter (fun a => decide (a ≤ x))).length) =
      decide (lo + 1 - l < 2 * (x + 1 - l)) := by
  have e1 : (List.range m).filter p = (List.range m).filter (fun a => decide (l ≤ a ∧ a ≤ lo)) :=
    List.filter_congr hp
  have e2 : ((List.range m).filter (fun a => decide (l ≤ a ∧ a ≤ lo))).filter (fun a => decide (a ≤ x))
      = (List.range m).filter (fun a => decide (l ≤ a ∧ a ≤ x)) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro a _
    rw [← Bool.decide_and, decide_eq_decide]
    constructor <;> intro h <;> omega
  rw [e1, e2, len_filter_range' m l lo hlo, len_filter_range' m l x (by omega)]

theorem key_right (m hi r x : ℕ) (hr : r < m) (hx : hi < x) (p : ℕ → Bool)
    (hp : ∀ b ∈ List.range m, p b = decide (hi ≤ b ∧ b ≤ r)) :
    decide (((List.range m).filter p).length <
      2 * (((List.range m).filter p).filter (fun b => decide (x ≤ b))).length) =
      decide (r + 1 - hi < 2 * (r + 1 - x)) := by
  have e1 : (List.range m).filter p = (List.range m).filter (fun b => decide (hi ≤ b ∧ b ≤ r)) :=
    List.filter_congr hp
  have e2 : ((List.range m).filter (fun b => decide (hi ≤ b ∧ b ≤ r))).filter (fun b => decide (x ≤ b))
      = (List.range m).filter (fun b => decide (x ≤ b ∧ b ≤ r)) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro a _
    rw [← Bool.decide_and, decide_eq_decide]
    constructor <;> intro h <;> omega
  rw [e1, e2, len_filter_range' m hi r hr, len_filter_range' m x r hr]

theorem natural_pre {m : ℕ} (hist : List (Fin m × Bool)) (hall : ∀ e ∈ hist, e.2 = false)
    (x : Fin m) (hx : ∀ e ∈ hist, e.1 ≠ x) : natural m hist x = false := by
  have hl := lookup_none hist x hx
  have hpos : hist.filter (fun e => e.2) = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he
    simp [hall e he]
  simp [natural, hl, hpos]

theorem natural_post {m : ℕ} (hist : List (Fin m × Bool)) (l lo hi r : ℕ)
    (g1 : l ≤ lo) (g2 : lo ≤ hi) (g3 : hi ≤ r) (g4 : r < m)
    (hl : l = 0 ∨ ∃ e ∈ hist, e.2 = false ∧ e.1.val + 1 = l)
    (hr : r + 1 = m ∨ ∃ e ∈ hist, e.2 = false ∧ e.1.val = r + 1)
    (hneg : ∀ e ∈ hist, e.2 = false → e.1.val < l ∨ r < e.1.val)
    (hpos : ∀ e ∈ hist, e.2 = true → lo ≤ e.1.val ∧ e.1.val ≤ hi)
    (elo : ∃ e ∈ hist, e.2 = true ∧ e.1.val = lo) (ehi : ∃ e ∈ hist, e.2 = true ∧ e.1.val = hi)
    (x : Fin m) (hx : ∀ e ∈ hist, e.1 ≠ x) :
    natural m hist x = if lo ≤ x.val ∧ x.val ≤ hi then true
      else if x.val < lo then decide (lo + 1 - l < 2 * (x.val + 1 - l))
      else decide (r + 1 - hi < 2 * (r + 1 - x.val)) := by
  have hl0 := lookup_none hist x hx
  have hmemp : ∀ n, n ∈ (hist.filter (fun e => e.2)).map (fun e => e.1.val) ↔
      ∃ e ∈ hist, e.2 = true ∧ e.1.val = n := by
    intro n
    rw [List.mem_map]
    constructor
    · rintro ⟨e, he, rfl⟩
      rw [List.mem_filter] at he
      exact ⟨e, he.1, he.2, rfl⟩
    · rintro ⟨e, he, he2, rfl⟩
      exact ⟨e, List.mem_filter.2 ⟨he, he2⟩, rfl⟩
  have hmemn : ∀ n, n ∈ (hist.filter (fun e => !e.2)).map (fun e => e.1.val) ↔
      ∃ e ∈ hist, e.2 = false ∧ e.1.val = n := by
    intro n
    rw [List.mem_map]
    constructor
    · rintro ⟨e, he, rfl⟩
      rw [List.mem_filter] at he
      exact ⟨e, he.1, by simpa using he.2, rfl⟩
    · rintro ⟨e, he, he2, rfl⟩
      exact ⟨e, List.mem_filter.2 ⟨he, by simp [he2]⟩, rfl⟩
  have hmin : ((hist.filter (fun e => e.2)).map (fun e => e.1.val)).min? = some lo := by
    rw [List.min?_eq_some_iff]
    refine ⟨(hmemp lo).2 elo, fun b hb => ?_⟩
    obtain ⟨e, he, he2, rfl⟩ := (hmemp b).1 hb
    exact (hpos e he he2).1
  have hmax : ((hist.filter (fun e => e.2)).map (fun e => e.1.val)).max? = some hi := by
    rw [List.max?_eq_some_iff]
    refine ⟨(hmemp hi).2 ehi, fun b hb => ?_⟩
    obtain ⟨e, he, he2, rfl⟩ := (hmemp b).1 hb
    exact (hpos e he he2).2
  have hcl : ∀ a, (a ≤ lo ∧ ((hist.filter (fun e => !e.2)).map (fun e => e.1.val)).all
      (fun n => !decide (a ≤ n ∧ n ≤ lo)) = true) ↔ (l ≤ a ∧ a ≤ lo) := by
    intro a
    rw [List.all_eq_true]
    constructor
    · rintro ⟨ha, hall⟩
      refine ⟨?_, ha⟩
      rcases hl with hl | ⟨e, he, he2, he1⟩
      · omega
      · by_contra hlt
        have := hall e.1.val ((hmemn _).2 ⟨e, he, he2, rfl⟩)
        try dsimp only at this
        rw [decide_eq_true (by omega)] at this
        simp at this
    · rintro ⟨hla, halo⟩
      refine ⟨halo, fun n hn => ?_⟩
      obtain ⟨e, he, he2, rfl⟩ := (hmemn n).1 hn
      have := hneg e he he2
      try dsimp only
      simp only [decide_eq_false (show ¬(a ≤ e.1.val ∧ e.1.val ≤ lo) by omega), Bool.not_false]
  have hcr : ∀ b, b < m → ((hi ≤ b ∧ ((hist.filter (fun e => !e.2)).map (fun e => e.1.val)).all
      (fun n => !decide (hi ≤ n ∧ n ≤ b)) = true) ↔ (hi ≤ b ∧ b ≤ r)) := by
    intro b hbm
    rw [List.all_eq_true]
    constructor
    · rintro ⟨hb, hall⟩
      refine ⟨hb, ?_⟩
      rcases hr with hr | ⟨e, he, he2, he1⟩
      · omega
      · by_contra hlt
        have := hall e.1.val ((hmemn _).2 ⟨e, he, he2, rfl⟩)
        try dsimp only at this
        rw [decide_eq_true (by omega)] at this
        simp at this
    · rintro ⟨hhb, hbr⟩
      refine ⟨hhb, fun n hn => ?_⟩
      obtain ⟨e, he, he2, rfl⟩ := (hmemn n).1 hn
      have := hneg e he he2
      try dsimp only
      simp only [decide_eq_false (show ¬(hi ≤ e.1.val ∧ e.1.val ≤ b) by omega), Bool.not_false]
  unfold natural
  try dsimp only
  rw [hl0]
  try dsimp only
  rw [hmin, hmax]
  try dsimp only
  by_cases h1 : lo ≤ x.val ∧ x.val ≤ hi
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : x.val < lo
    · rw [if_pos h2, if_pos h2]
      exact key_left m l lo x.val (by omega) h2 _
        (fun a _ => by rw [decide_eq_decide]; exact hcl a)
    · rw [if_neg h2, if_neg h2]
      exact key_right m hi r x.val g4 (by omega) _
        (fun b hb => by rw [decide_eq_decide]; exact hcr b (List.mem_range.1 hb))

theorem natural_good_post {m : ℕ} (hist : List (Fin m × Bool)) (l lo hi r : ℕ)
    (hg : Good m hist (.post l lo hi r)) (x : Fin m) (hx : x ∈ unseen hist) :
    natural m hist x = if lo ≤ x.val ∧ x.val ≤ hi then true
      else if x.val < lo then decide (lo + 1 - l < 2 * (x.val + 1 - l))
      else decide (r + 1 - hi < 2 * (r + 1 - x.val)) := by
  obtain ⟨g1, g2, g3, g4, hl, hr, hneg, hpos, elo, ehi⟩ := hg
  exact natural_post hist l lo hi r g1 g2 g3 g4 hl hr hneg hpos elo ehi x (mem_unseenC.1 hx)

/-! ## Multisets of points -/

theorem filter_val_map {α : Type*} (m : ℕ) (P : ℕ → Prop) [DecidablePred P] (Lst : List ℕ)
    (hnd : Lst.Nodup) (hL : ∀ n, n ∈ Lst ↔ n < m ∧ P n) (F : ℕ → α) :
    (Finset.univ.filter (fun x : Fin m => P x.val)).val.map (fun x => F x.val) =
      (Lst.map F : Multiset α) := by
  have h1 : (Finset.univ.filter (fun x : Fin m => P x.val)).val.map Fin.val = (Lst : Multiset ℕ) := by
    refine (Multiset.Nodup.ext (Multiset.Nodup.map Fin.val_injective (Finset.nodup _))
      (Multiset.coe_nodup.2 hnd)).2 ?_
    · intro n
      simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and,
        Multiset.mem_coe, hL]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x.isLt, hx⟩
      · rintro ⟨hn, hp⟩; exact ⟨⟨n, hn⟩, hp, rfl⟩
  calc (Finset.univ.filter (fun x : Fin m => P x.val)).val.map (fun x => F x.val)
      = ((Finset.univ.filter (fun x : Fin m => P x.val)).val.map Fin.val).map F := by
        rw [Multiset.map_map]; rfl
    _ = (Lst.map F : Multiset α) := by rw [h1, Multiset.map_coe]

/-! ## The DP tuples -/

def preT (g : List ℕ) (L j : ℕ) : ℕ × ℕ × (ℕ × ℕ) × List ℕ :=
  ((j + 1) * (L - j), DP.vPre g - (j + 1) * (L - j), (j, L - (j + 1)), DP.splitGap g L (j + 1))

theorem preMoves_eq (g : List ℕ) :
    DP.preMoves g = g.flatMap (fun L => (List.range L).map (preT g L)) := rfl

def preF (gaps : List (ℕ × ℕ)) (g : List ℕ) (n : ℕ) : ℕ × ℕ × (ℕ × ℕ) × List ℕ :=
  preT g (gapOf gaps n).2 (n - (gapOf gaps n).1)

def leftT (kL kR j : ℕ) : ℕ × ℕ × Bool × (ℕ × ℕ) × (ℕ × ℕ) :=
  ((j + 1) * (kR + 1), (kL - j) * (kR + 1), decide (kL + 1 < 2 * (j + 1)), (j, kR), (kL - (j + 1), kR))

def rightT (kL kR j : ℕ) : ℕ × ℕ × Bool × (ℕ × ℕ) × (ℕ × ℕ) :=
  ((j + 1) * (kL + 1), (kR - j) * (kL + 1), decide (kR + 1 < 2 * (j + 1)), (kL, j), (kL, kR - (j + 1)))

theorem postMoves_eq (kL kR : ℕ) :
    DP.postMoves kL kR = (List.range kL).map (leftT kL kR) ++ (List.range kR).map (rightT kL kR) :=
  rfl

def postF (l lo hi r n : ℕ) : ℕ × ℕ × Bool × (ℕ × ℕ) × (ℕ × ℕ) :=
  if n < lo then leftT (lo - l) (r - hi) (n - l) else rightT (lo - l) (r - hi) (r - n)

end LearnerMean.Conc

namespace LearnerMean

open Finset Conc

/-! ## Main theorems -/

theorem st_cons {m : ℕ} (hist : List (Fin m × Bool)) (x : Fin m) (y : Bool) :
    st ((x, y) :: hist) = upd (st hist) x.val y := rfl

theorem absC_st_nil {m : ℕ} (hm : 0 < m) : absC (st ([] : List (Fin m × Bool))) = .pre [m] := by
  simp [st, absC, sortL, DP.ins, Nat.pos_iff_ne_zero.1 hm]

/-- per-point facts for a pre state (given the count of the current version space) -/
theorem pre_point {m : ℕ} (hist : List (Fin m × Bool)) (hnd : (hist.map Prod.fst).Nodup)
    (hne : (VS (intervals m) hist).Nonempty) (gaps : List (ℕ × ℕ)) (hs : st hist = .pre gaps)
    (hcard : (VS (intervals m) hist).card = DP.vPre (sortL (gaps.map Prod.snd)))
    (s L : ℕ) (hsL : (s, L) ∈ gaps) (x : Fin m) (hx : s ≤ x.val ∧ x.val < s + L) :
    gapOf gaps x.val = (s, L) ∧ L ∈ sortL (gaps.map Prod.snd) ∧
    absC (upd (.pre gaps) x.val true) = .post (x.val - s) (L - (x.val - s + 1)) ∧
    absC (upd (.pre gaps) x.val false) =
      .pre (DP.splitGap (sortL (gaps.map Prod.snd)) L (x.val - s + 1)) ∧
    (restrict (VS (intervals m) hist) x true).card = (x.val - s + 1) * (L - (x.val - s)) ∧
    (restrict (VS (intervals m) hist) x false).card =
      DP.vPre (sortL (gaps.map Prod.snd)) - (x.val - s + 1) * (L - (x.val - s)) := by
  have hg := good_st hist hnd hne
  rw [hs] at hg
  have hg' := hg
  obtain ⟨hf, hlen, hpw, hun, hmax, hsum⟩ := hg'
  have hxu : x ∈ unseen hist := (hun x).2 ⟨(s, L), hsL, hx⟩
  obtain ⟨A, B, hAB, hA⟩ := gap_decomp _ hpw s L x.val hsL hx
  obtain ⟨hsplit, hgap⟩ := splitG_app A B s L x.val hA hx
  rw [← hAB] at hsplit hgap
  have hLmem : L ∈ sortL (gaps.map Prod.snd) :=
    (sortL_perm _).symm.subset (List.mem_map.2 ⟨(s, L), hsL, rfl⟩)
  -- the true child
  have hneT : (VS (intervals m) ((x, true) :: hist)).Nonempty := by
    refine ⟨interval x.val x.val, mem_VS_consC.2 ⟨?_, by simp [interval]⟩⟩
    rw [mem_VS_iff hist _ hg]
    exact Or.inr ⟨(s, L), hsL, x.val, x.val, hx.1, le_refl _, hx.2, rfl⟩
  have hgT := good_step hist _ hg x true hxu hneT
  simp only [upd, hgap] at hgT
  have hcT := card_post _ _ _ _ _ hgT
  rw [← restrict_VS] at hcT
  have hT : (restrict (VS (intervals m) hist) x true).card = (x.val - s + 1) * (L - (x.val - s)) := by
    rw [hcT]; congr 1 <;> omega
  have hsum2 := card_restrict_add (VS (intervals m) hist) x
  refine ⟨hgap, hLmem, ?_, ?_, hT, by omega⟩
  · simp only [upd, absC, hgap]
    congr 1 <;> omega
  · simp only [upd, absC, hsplit]
    rw [hAB, sortL_splitG A B s L x.val hx]

theorem card_VS {m : ℕ} (hist : List (Fin m × Bool)) (hnd : (hist.map Prod.fst).Nodup)
    (hne : (VS (intervals m) hist).Nonempty) :
    (VS (intervals m) hist).card = sizeA (absC (st hist)) := by
  induction hist with
  | nil =>
    rw [show VS (intervals m) [] = intervals m by simp [VS], card_intervals]
    simp only [st]
    split_ifs with hm
    · subst hm; simp [absC, sizeA, sortL, DP.vPre]
    · simp [absC, sizeA, sortL, DP.ins, DP.vPre]
  | cons e hist ih =>
    obtain ⟨x, y⟩ := e
    obtain ⟨hnd', hne', hx⟩ := cons_facts hnd hne
    have hgood := good_st ((x, y) :: hist) hnd hne
    cases hc : st ((x, y) :: hist) with
    | post l lo hi r =>
      rw [hc] at hgood
      rw [card_post _ l lo hi r hgood]
      rfl
    | pre gaps' =>
      have hg0 := good_st hist hnd' hne'
      rw [st_cons] at hc
      cases hs : st hist with
      | post l lo hi r =>
        rw [hs] at hc
        cases y <;> simp only [upd] at hc <;> (try split_ifs at hc) <;> simp at hc
      | pre gaps =>
        rw [hs] at hc hg0
        cases y with
        | true => simp [upd] at hc
        | false =>
          have hcard := ih hnd' hne'
          rw [hs] at hcard
          obtain ⟨-, -, -, hun, -, -⟩ := hg0
          obtain ⟨⟨s, L⟩, hsL, hxs⟩ := (hun x).1 hx
          obtain ⟨-, hLmem, -, hF, -, hW⟩ :=
            pre_point hist hnd' hne' gaps hs hcard s L hsL x hxs
          rw [← hc, hF, ← restrict_VS, hW]
          have := vPre_splitGap _ L (x.val - s) hLmem (by simp at hxs; omega)
          simp only [sizeA]
          omega

theorem uncertain_unseen {m : ℕ} (hist : List (Fin m × Bool)) (hnd : (hist.map Prod.fst).Nodup)
    (hne : (VS (intervals m) hist).Nonempty) (x : Fin m) (hu : uncertain (st hist) x.val) :
    x ∈ unseen hist := by
  have hg := good_st hist hnd hne
  cases hs : st hist with
  | pre gaps =>
    rw [hs] at hg hu
    exact (hg.2.2.2.1 x).2 hu
  | post l lo hi r =>
    rw [hs] at hg hu
    obtain ⟨g1, g2, g3, g4, -, -, hneg, hpos, -⟩ := hg
    simp only [uncertain] at hu
    rw [mem_unseenC]
    intro e he hex
    have hv : e.1.val = x.val := by rw [hex]
    cases hy : e.2
    · have := hneg e he hy
      clear hneg hpos
      omega
    · have := hpos e he hy
      clear hneg hpos
      omega

theorem known_point {m : ℕ} (hist : List (Fin m × Bool)) (hnd : (hist.map Prod.fst).Nodup)
    (hne : (VS (intervals m) hist).Nonempty) (x : Fin m) (hx : x ∈ unseen hist)
    (hu : ¬ uncertain (st hist) x.val) :
    ∃ y : Bool, restrict (VS (intervals m) hist) x y = VS (intervals m) hist ∧
      restrict (VS (intervals m) hist) x (!y) = ∅ ∧
      absC (upd (st hist) x.val y) = absC (st hist) ∧ natural m hist x = y := by
  have hg := good_st hist hnd hne
  cases hs : st hist with
  | pre gaps =>
    rw [hs] at hg hu
    exact absurd ((hg.2.2.2.1 x).1 hx) hu
  | post l lo hi r =>
    rw [hs] at hg hu
    have hnat := natural_good_post hist l lo hi r hg x hx
    have hmem := mem_VS_iff hist _ hg
    obtain ⟨g1, g2, g3, g4, -⟩ := hg
    simp only [uncertain] at hu
    -- the forced label
    have key : ∀ h ∈ VS (intervals m) hist, h x = decide (lo ≤ x.val ∧ x.val ≤ hi) := by
      intro h hh
      obtain ⟨a, b, h1, h2, h3, h4, rfl⟩ := (hmem h).1 hh
      simp only [interval, decide_eq_decide]
      omega
    refine ⟨decide (lo ≤ x.val ∧ x.val ≤ hi), ?_, ?_, ?_, ?_⟩
    · unfold restrict
      exact Finset.filter_true_of_mem (fun h hh => key h hh)
    · unfold restrict
      apply Finset.filter_false_of_mem
      intro h hh
      rw [key h hh]
      cases decide (lo ≤ x.val ∧ x.val ≤ hi) <;> simp
    · by_cases hin : lo ≤ x.val ∧ x.val ≤ hi
      · rw [decide_eq_true hin]
        simp only [upd, absC]
        congr 1 <;> omega
      · rw [decide_eq_false hin]
        have hx2 : x.val < l ∨ r < x.val := by omega
        rcases hx2 with hx2 | hx2
        · have hlt : x.val < lo := by omega
          simp only [upd, if_pos hlt, absC, max_eq_left (show x.val + 1 ≤ l by omega)]
        · have hlt : ¬ x.val < lo := by omega
          have hgt : hi < x.val := by omega
          simp only [upd, if_neg hlt, if_pos hgt, absC, min_eq_left (show r ≤ x.val - 1 by omega)]
    · rw [hnat]
      by_cases hin : lo ≤ x.val ∧ x.val ≤ hi
      · simp [hin]
      · simp only [hin, if_false, decide_false]
        split_ifs <;> simp <;> omega

theorem card_child {m : ℕ} (hist : List (Fin m × Bool)) (hnd : (hist.map Prod.fst).Nodup)
    (x : Fin m) (hx : x ∈ unseen hist) (y : Bool)
    (hne : (VS (intervals m) ((x, y) :: hist)).Nonempty) :
    (restrict (VS (intervals m) hist) x y).card = sizeA (absC (upd (st hist) x.val y)) := by
  rw [restrict_VS, card_VS _ (nodup_cons_of_unseen y hnd hx) hne]
  rfl

theorem pre_moves_perm {m : ℕ} (hist : List (Fin m × Bool)) (hnd : (hist.map Prod.fst).Nodup)
    (hne : (VS (intervals m) hist).Nonempty) (g : List ℕ) (hg : absC (st hist) = .pre g) :
    (∃ f : Fin m → ℕ × ℕ × (ℕ × ℕ) × List ℕ,
      (∀ x : Fin m, uncertain (st hist) x.val →
        (restrict (VS (intervals m) hist) x true).card = (f x).1 ∧
        (restrict (VS (intervals m) hist) x false).card = (f x).2.1 ∧
        absC (upd (st hist) x.val true) = .post (f x).2.2.1.1 (f x).2.2.1.2 ∧
        absC (upd (st hist) x.val false) = .pre (f x).2.2.2) ∧
      (Finset.univ.filter (fun x : Fin m => uncertain (st hist) x.val)).val.map f
        = (DP.preMoves g : Multiset _)) ∧
    ∀ x ∈ unseen hist, natural m hist x = false := by
  have hgood := good_st hist hnd hne
  have hcard0 := card_VS hist hnd hne
  cases hs : st hist with
  | post l lo hi r => rw [hs] at hg; simp [absC] at hg
  | pre gaps =>
    rw [hs] at hg hgood hcard0
    simp only [absC, AState.pre.injEq] at hg
    subst hg
    have hcard : (VS (intervals m) hist).card = DP.vPre (sortL (gaps.map Prod.snd)) := hcard0
    obtain ⟨hf, hlen, hpw, hun, hmax, hsum⟩ := hgood
    refine ⟨?_, fun x hx => natural_pre hist hf x (mem_unseenC.1 hx)⟩
    have hF : ∀ gp ∈ gaps, ∀ j < gp.2,
        preF gaps (sortL (gaps.map Prod.snd)) (gp.1 + j) = preT (sortL (gaps.map Prod.snd)) gp.2 j := by
      intro gp hgp j hj
      obtain ⟨A, B, hAB, hA⟩ := gap_decomp _ hpw gp.1 gp.2 (gp.1 + j) hgp (by omega)
      have := (splitG_app A B gp.1 gp.2 (gp.1 + j) hA (by omega)).2
      rw [← hAB] at this
      simp only [preF, this]
      congr 1
      omega
    refine ⟨fun x => preF gaps (sortL (gaps.map Prod.snd)) x.val, ?_, ?_⟩
    · intro x hu
      simp only [uncertain] at hu
      obtain ⟨⟨s, L⟩, hsL, hxs⟩ := hu
      simp only at hxs
      obtain ⟨hgap, -, hT, hFa, hW1, hW2⟩ := pre_point hist hnd hne gaps hs hcard s L hsL x hxs
      simp only [preF, hgap, preT]
      exact ⟨hW1, hW2, hT, hFa⟩
    · let Lst := gaps.flatMap (fun gp => (List.range gp.2).map (gp.1 + ·))
      have hLnd : Lst.Nodup := by
        rw [List.nodup_flatMap]
        refine ⟨fun gp _ => List.Nodup.map (fun a b h => by simpa using h) (by first | exact List.nodup_range | exact List.nodup_range _), ?_⟩
        refine hpw.imp (fun {a b} hab => ?_)
        intro n h1 h2
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h1
        obtain ⟨j, hj, hij⟩ := List.mem_map.1 h2
        rw [List.mem_range] at hi hj
        simp only [Dj] at hab
        omega
      have hLmem : ∀ n, n ∈ Lst ↔ n < m ∧ uncertain (.pre gaps) n := by
        intro n
        simp only [Lst, List.mem_flatMap, List.mem_map, List.mem_range, uncertain]
        constructor
        · rintro ⟨gp, hgp, j, hj, rfl⟩
          have := hlen gp hgp
          exact ⟨by omega, gp, hgp, by omega, by omega⟩
        · rintro ⟨-, gp, hgp, h1, h2⟩
          exact ⟨gp, hgp, n - gp.1, by omega, by omega⟩
      rw [filter_val_map m (uncertain (.pre gaps)) Lst hLnd hLmem]
      rw [Multiset.coe_eq_coe, preMoves_eq]
      have e1 : Lst.map (preF gaps (sortL (gaps.map Prod.snd))) =
          gaps.flatMap (fun gp => (List.range gp.2).map (preT (sortL (gaps.map Prod.snd)) gp.2)) := by
        simp only [Lst, List.map_flatMap, List.map_map]
        apply List.flatMap_congr
        intro gp hgp
        apply List.map_congr_left
        intro j hj
        rw [List.mem_range] at hj
        exact hF gp hgp j hj
      rw [e1]
      have e2 : gaps.flatMap (fun gp => (List.range gp.2).map (preT (sortL (gaps.map Prod.snd)) gp.2)) =
          (gaps.map Prod.snd).flatMap
            (fun L => (List.range L).map (preT (sortL (gaps.map Prod.snd)) L)) := by
        simp [List.flatMap_map]
      rw [e2]
      exact ((sortL_perm _).flatMap_right _).symm

theorem post_moves_perm {m : ℕ} (hist : List (Fin m × Bool)) (hnd : (hist.map Prod.fst).Nodup)
    (hne : (VS (intervals m) hist).Nonempty) (kL kR : ℕ) (hg : absC (st hist) = .post kL kR) :
    ∃ f : Fin m → ℕ × ℕ × Bool × (ℕ × ℕ) × (ℕ × ℕ),
      (∀ x : Fin m, uncertain (st hist) x.val →
        (restrict (VS (intervals m) hist) x true).card = (f x).1 ∧
        (restrict (VS (intervals m) hist) x false).card = (f x).2.1 ∧
        natural m hist x = (f x).2.2.1 ∧
        absC (upd (st hist) x.val true) = .post (f x).2.2.2.1.1 (f x).2.2.2.1.2 ∧
        absC (upd (st hist) x.val false) = .post (f x).2.2.2.2.1 (f x).2.2.2.2.2) ∧
      (Finset.univ.filter (fun x : Fin m => uncertain (st hist) x.val)).val.map f
        = (DP.postMoves kL kR : Multiset _) := by
  have hgood := good_st hist hnd hne
  have hunc : ∀ x : Fin m, uncertain (st hist) x.val → x ∈ unseen hist :=
    fun x hu => uncertain_unseen hist hnd hne x hu
  have hchild := card_child hist hnd
  cases hs : st hist with
  | pre gaps => rw [hs] at hg; simp [absC] at hg
  | post l lo hi r =>
    rw [hs] at hg hgood hunc hchild
    simp only [absC, AState.post.injEq] at hg
    obtain ⟨rfl, rfl⟩ := hg
    have hmem := mem_VS_iff hist _ hgood
    have hnat := natural_good_post hist l lo hi r hgood
    obtain ⟨g1, g2, g3, g4, -⟩ := hgood
    refine ⟨fun x => postF l lo hi r x.val, ?_, ?_⟩
    · intro x hu
      have hxu := hunc x hu
      simp only [uncertain] at hu
      have hW : ∀ a b, l ≤ a → a ≤ lo → hi ≤ b → b ≤ r → ∀ y,
          (interval a b : Hyp m) x = y → (VS (intervals m) ((x, y) :: hist)).Nonempty :=
        fun a b h1 h2 h3 h4 y hy =>
          ⟨interval a b, mem_VS_consC.2 ⟨(hmem _).2 ⟨a, b, h1, h2, h3, h4, rfl⟩, hy⟩⟩
      try dsimp only
      by_cases hxl : x.val < lo
      · have hT := hchild x hxu true (hW x.val hi (by omega) (by omega) le_rfl g3 true
          (by simp only [interval, decide_eq_true_eq]; omega))
        have hFl := hchild x hxu false (hW lo hi g1 le_rfl le_rfl g3 false
          (by simp only [interval, decide_eq_false_iff_not]; omega))
        have u1 : upd (.post l lo hi r) x.val true = .post l x.val hi r := by
          simp only [upd]; congr 1 <;> omega
        have u2 : upd (.post l lo hi r) x.val false = .post (x.val + 1) lo hi r := by
          simp only [upd, if_pos hxl]; congr 1; omega
        rw [u1] at hT
        rw [u2] at hFl
        simp only [absC, sizeA] at hT hFl
        have hpF : postF l lo hi r x.val = leftT (lo - l) (r - hi) (x.val - l) := by
          rw [postF, if_pos hxl]
        rw [hpF]
        dsimp only [leftT]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hT]
        · rw [hFl]; congr 1; omega
        · rw [hnat x hxu, if_neg (by omega), if_pos hxl]
          simp only [decide_eq_decide]; omega
        · simp only [u1, absC]
        · simp only [u2, absC]; congr 1; omega
      · have hxr : hi < x.val ∧ x.val ≤ r := by omega
        have hT := hchild x hxu true (hW lo x.val g1 le_rfl (by omega) hxr.2 true
          (by simp only [interval, decide_eq_true_eq]; omega))
        have hFl := hchild x hxu false (hW lo hi g1 le_rfl le_rfl g3 false
          (by simp only [interval, decide_eq_false_iff_not]; omega))
        have u1 : upd (.post l lo hi r) x.val true = .post l lo x.val r := by
          simp only [upd]; congr 1 <;> omega
        have u2 : upd (.post l lo hi r) x.val false = .post l lo hi (x.val - 1) := by
          simp only [upd, if_neg hxl, if_pos hxr.1]; congr 1; omega
        rw [u1] at hT
        rw [u2] at hFl
        simp only [absC, sizeA] at hT hFl
        have hpF : postF l lo hi r x.val = rightT (lo - l) (r - hi) (r - x.val) := by
          rw [postF, if_neg hxl]
        rw [hpF]
        dsimp only [rightT]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hT, Nat.mul_comm]
        · rw [hFl, Nat.mul_comm]; congr 1; omega
        · rw [hnat x hxu, if_neg (by omega), if_neg hxl]
          simp only [decide_eq_decide]; omega
        · simp only [u1, absC]
        · simp only [u2, absC]; congr 1; omega
    · let Lst := (List.range (lo - l)).map (l + ·) ++ (List.range (r - hi)).map (r - ·)
      have hLnd : Lst.Nodup := by
        rw [List.nodup_append]
        refine ⟨List.Nodup.map (fun a b h => by simpa using h) (by first | exact List.nodup_range | exact List.nodup_range _),
          List.Nodup.map_on (fun a ha b hb h => ?_) (by first | exact List.nodup_range | exact List.nodup_range _), ?_⟩
        · simp only [List.mem_range] at ha hb
          try dsimp only at h
          omega
        · intro a ha b hb hab
          obtain ⟨i, hi', rfl⟩ := List.mem_map.1 ha
          obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hb
          rw [List.mem_range] at hi' hj
          try dsimp only at hab
          omega
      have hLmem : ∀ n, n ∈ Lst ↔ n < m ∧ uncertain (.post l lo hi r) n := by
        intro n
        simp only [Lst, List.mem_append, List.mem_map, List.mem_range, uncertain]
        constructor
        · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) <;> omega
        · rintro ⟨hn, h | h⟩
          · exact Or.inl ⟨n - l, by omega, by omega⟩
          · exact Or.inr ⟨r - n, by omega, by omega⟩
      rw [filter_val_map m (uncertain (.post l lo hi r)) Lst hLnd hLmem]
      rw [Multiset.coe_eq_coe, postMoves_eq]
      have e1 : Lst.map (postF l lo hi r) =
          (List.range (lo - l)).map (leftT (lo - l) (r - hi)) ++
            (List.range (r - hi)).map (rightT (lo - l) (r - hi)) := by
        simp only [Lst, List.map_append, List.map_map]
        congr 1
        · apply List.map_congr_left
          intro j hj
          rw [List.mem_range] at hj
          simp only [Function.comp, postF]
          rw [if_pos (by omega)]
          congr 1
          omega
        · apply List.map_congr_left
          intro j hj
          rw [List.mem_range] at hj
          simp only [Function.comp, postF]
          rw [if_neg (by omega)]
          congr 1
          omega
      rw [e1]

/-- both children of an uncertain point are consistent (non-empty version spaces) -/
theorem uncertain_child_nonempty {m : ℕ} (hist : List (Fin m × Bool))
    (hnd : (hist.map Prod.fst).Nodup) (hne : (VS (intervals m) hist).Nonempty) (x : Fin m)
    (hu : uncertain (st hist) x.val) (y : Bool) :
    (VS (intervals m) ((x, y) :: hist)).Nonempty := by
  have hg := good_st hist hnd hne
  cases hs : st hist with
  | pre gaps =>
    rw [hs] at hg hu
    have hmem := mem_VS_iff hist _ hg
    obtain ⟨⟨s, L⟩, hsL, hxs⟩ := hu
    cases y
    · exact ⟨fun _ => false, mem_VS_consC.2 ⟨(hmem _).2 (Or.inl rfl), rfl⟩⟩
    · exact ⟨interval x.val x.val, mem_VS_consC.2 ⟨(hmem _).2
        (Or.inr ⟨(s, L), hsL, x.val, x.val, hxs.1, le_refl _, hxs.2, rfl⟩),
        by simp only [interval, decide_eq_true_eq]; omega⟩⟩
  | post l lo hi r =>
    rw [hs] at hg hu
    have hmem := mem_VS_iff hist _ hg
    obtain ⟨g1, g2, g3, g4, -⟩ := hg
    simp only [uncertain] at hu
    rcases hu with hu | hu <;> cases y
    · exact ⟨interval lo hi, mem_VS_consC.2 ⟨(hmem _).2 ⟨lo, hi, g1, le_rfl, le_rfl, g3, rfl⟩,
        by simp only [interval, decide_eq_false_iff_not]; omega⟩⟩
    · exact ⟨interval x.val hi, mem_VS_consC.2 ⟨(hmem _).2
        ⟨x.val, hi, by omega, by omega, le_rfl, g3, rfl⟩,
        by simp only [interval, decide_eq_true_eq]; omega⟩⟩
    · exact ⟨interval lo hi, mem_VS_consC.2 ⟨(hmem _).2 ⟨lo, hi, g1, le_rfl, le_rfl, g3, rfl⟩,
        by simp only [interval, decide_eq_false_iff_not]; omega⟩⟩
    · exact ⟨interval lo x.val, mem_VS_consC.2 ⟨(hmem _).2
        ⟨lo, x.val, g1, le_rfl, by omega, by omega, rfl⟩,
        by simp only [interval, decide_eq_true_eq]; omega⟩⟩

theorem st_reach {m : ℕ} (hist : List (Fin m × Bool)) (hnd : (hist.map Prod.fst).Nodup)
    (hne : (VS (intervals m) hist).Nonempty) :
    (∀ g, absC (st hist) = .pre g →
      g.sum + g.length ≤ m + 1 ∧ g.Pairwise (· ≤ ·) ∧ ∀ L ∈ g, 0 < L) ∧
    (∀ kL kR, absC (st hist) = .post kL kR → kL + kR + 1 ≤ m) := by
  have hgood := good_st hist hnd hne
  cases hs : st hist with
  | pre gaps =>
    rw [hs] at hgood
    obtain ⟨hf, hlen, hpw, hun, hmax, hsum⟩ := hgood
    refine ⟨fun g hg => ?_, fun kL kR hk => by simp [absC] at hk⟩
    simp only [absC, AState.pre.injEq] at hg
    subst hg
    have hp := sortL_perm (gaps.map Prod.snd)
    refine ⟨?_, sortL_sorted _, fun L hL => ?_⟩
    · rw [hp.sum_eq, hp.length_eq]
      have : (gaps.map (fun g => g.2 + 1)).sum = (gaps.map Prod.snd).sum + (gaps.map Prod.snd).length := by
        clear hlen hpw hun hmax hsum hp
        induction gaps with
        | nil => simp
        | cons a t ih => simp [ih]; omega
      omega
    · obtain ⟨gp, hgp, rfl⟩ := List.mem_map.1 (hp.subset hL)
      exact (hlen gp hgp).1
  | post l lo hi r =>
    rw [hs] at hgood
    obtain ⟨g1, g2, g3, g4, -⟩ := hgood
    refine ⟨fun g hg => by simp [absC] at hg, fun kL kR hk => ?_⟩
    simp only [absC, AState.post.injEq] at hk
    omega

end LearnerMean


/-! # Glue: potentials from the abstract DP, and the main theorem (m = 24) -/

namespace LearnerMean

open Finset DP

/-! ## general helpers -/

theorem gl_fact (n : ℕ) : fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ← ih]; rfl

theorem gl_fact_pos (n : ℕ) : 0 < fact n := by
  rw [gl_fact]; exact Nat.factorial_pos n

theorem gl_foldl_none (l : List (Option ℕ)) : l.foldl addOpt none = none := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have e : addOpt none a = none := by cases a <;> rfl
    rw [List.foldl_cons, e, ih]

theorem gl_foldl_none_iff : ∀ (l : List (Option ℕ)) (a : ℕ),
    (l.foldl addOpt (some a) = none ↔ none ∈ l)
  | [], a => by simp
  | o :: t, a => by
    cases o with
    | none =>
      have e : addOpt (some a) none = none := rfl
      rw [List.foldl_cons, e, gl_foldl_none]
      simp
    | some c =>
      have e : addOpt (some a) (some c) = some (a + c) := rfl
      rw [List.foldl_cons, e, gl_foldl_none_iff t (a + c)]
      simp

theorem gl_foldl_sum : ∀ (l : List (Option ℕ)) (a T : ℕ), l.foldl addOpt (some a) = some T →
    T = a + (l.map (fun o => o.getD 0)).sum
  | [], a, T, h => by
    simp only [List.foldl_nil, Option.some.injEq] at h
    simp [h]
  | o :: t, a, T, h => by
    cases o with
    | none =>
      have e : addOpt (some a) none = none := rfl
      rw [List.foldl_cons, e, gl_foldl_none] at h
      exact absurd h (by simp)
    | some c =>
      have e : addOpt (some a) (some c) = some (a + c) := rfl
      rw [List.foldl_cons, e] at h
      rw [gl_foldl_sum t (a + c) T h]
      simp only [List.map_cons, List.sum_cons, Option.getD_some]
      ring

theorem gl_minOpt_none (p q : Option ℕ) : minOpt p q = none ↔ p = none ∧ q = none := by
  cases p <;> cases q <;> simp [minOpt]

theorem gl_entry_zero (k wIn wOut : ℕ) (fIn fOut : ℕ → Option ℕ) (sIn sOut : ℕ) :
    moveEntry 0 k wIn wOut fIn fOut sIn sOut = none := by
  simp [moveEntry]

theorem gl_entry_none (b k wIn wOut : ℕ) (fIn fOut : ℕ → Option ℕ) (sIn sOut : ℕ) (hb : 1 ≤ b) :
    moveEntry b k wIn wOut fIn fOut sIn sOut = none ↔
      ((fIn (b - 1) = none ∨ fOut b = none) ∧ (fIn b = none ∨ fOut (b - 1) = none)) := by
  unfold moveEntry
  rw [if_neg (by omega), gl_minOpt_none]
  rcases fIn (b - 1) with _ | x1 <;> rcases fOut b with _ | y1 <;>
    rcases fIn b with _ | x2 <;> rcases fOut (b - 1) with _ | y2 <;> simp

theorem gl_entry_le0 (b k wIn wOut : ℕ) (fIn fOut : ℕ → Option ℕ) (sIn sOut x y : ℕ) (hb : 1 ≤ b)
    (hx : fIn (b - 1) = some x) (hy : fOut b = some y) :
    (moveEntry b k wIn wOut fIn fOut sIn sOut).getD 0 ≤ wIn * fact (k - 1) + x * sIn + y * sOut := by
  unfold moveEntry
  rw [if_neg (by omega), hx, hy]
  rcases fIn b with _ | x2 <;> rcases fOut (b - 1) with _ | y2 <;> simp [minOpt]

theorem gl_entry_le1 (b k wIn wOut : ℕ) (fIn fOut : ℕ → Option ℕ) (sIn sOut x y : ℕ) (hb : 1 ≤ b)
    (hx : fIn b = some x) (hy : fOut (b - 1) = some y) :
    (moveEntry b k wIn wOut fIn fOut sIn sOut).getD 0 ≤ wOut * fact (k - 1) + x * sIn + y * sOut := by
  unfold moveEntry
  rw [if_neg (by omega), hx, hy]
  rcases fIn (b - 1) with _ | x2 <;> rcases fOut b with _ | y2 <;> simp [minOpt]

theorem gl_shatters_mono {m : ℕ} : ∀ (d : ℕ) {H H' : Finset (Hyp m)}, H ⊆ H' →
    Shatters H d → Shatters H' d
  | 0, _, _, h, hs => Finset.Nonempty.mono h hs
  | d + 1, _, _, h, hs => by
    obtain ⟨x, h0, h1⟩ := hs
    exact ⟨x, gl_shatters_mono d (Finset.filter_subset_filter _ h) h0,
      gl_shatters_mono d (Finset.filter_subset_filter _ h) h1⟩

theorem gl_shatters_succ {m : ℕ} : ∀ (d : ℕ) {H : Finset (Hyp m)}, Shatters H (d + 1) → Shatters H d
  | 0, H, hs => by
    obtain ⟨x, h0, _⟩ := hs
    exact Finset.Nonempty.mono (restrict_subset H x false) h0
  | d + 1, _, hs => by
    obtain ⟨x, h0, h1⟩ := hs
    exact ⟨x, gl_shatters_succ d h0, gl_shatters_succ d h1⟩

theorem gl_shatters_le {m : ℕ} {H : Finset (Hyp m)} (d : ℕ) : ∀ e, d ≤ e → Shatters H e → Shatters H d
  | 0, hde, hs => by rwa [Nat.le_zero.1 hde]
  | e + 1, hde, hs => by
    rcases Nat.eq_or_lt_of_le hde with h | h
    · rw [h]; exact hs
    · exact gl_shatters_le d e (by omega) (gl_shatters_succ e hs)

theorem gl_div_mul (n a : ℕ) (h : a ≤ n) : n.factorial / a.factorial * a.factorial = n.factorial :=
  Nat.div_mul_cancel (Nat.factorial_dvd_factorial h)

theorem gl_div_div (n a c : ℕ) (hca : c ≤ a) (han : a ≤ n) :
    n.factorial / a.factorial * (a.factorial / c.factorial) = n.factorial / c.factorial := by
  obtain ⟨A, hA⟩ := Nat.factorial_dvd_factorial han
  obtain ⟨B, hB⟩ := Nat.factorial_dvd_factorial hca
  have ha := Nat.factorial_pos a
  have hc := Nat.factorial_pos c
  have e1 : n.factorial / a.factorial = A := by rw [hA, Nat.mul_div_cancel_left _ ha]
  have e2 : a.factorial / c.factorial = B := by rw [hB, Nat.mul_div_cancel_left _ hc]
  have e3 : n.factorial / c.factorial = B * A := by
    rw [hA, hB, mul_assoc, Nat.mul_div_cancel_left _ hc]
  rw [e1, e2, e3, mul_comm]

theorem gl_scale (n k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ n + 1) :
    (n + 1 - k) * (n.factorial / k.factorial) + n.factorial / (k - 1).factorial
      = (n + 1).factorial / k.factorial := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  rcases Nat.eq_or_lt_of_le hk with h | h
  · have hj : j = n := by omega
    subst hj
    rw [Nat.sub_self, zero_mul, zero_add, Nat.div_self (Nat.factorial_pos _),
      Nat.div_self (Nat.factorial_pos _)]
  · have hjn : j + 1 ≤ n := by omega
    obtain ⟨A, hA⟩ := Nat.factorial_dvd_factorial hjn
    have e1 : n.factorial / (j + 1).factorial = A := by
      rw [hA, Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]
    have e2 : n.factorial / j.factorial = (j + 1) * A := by
      rw [hA, Nat.factorial_succ, show (j + 1) * j.factorial * A = j.factorial * ((j + 1) * A) by ring,
        Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]
    have e3 : (n + 1).factorial / (j + 1).factorial = (n + 1) * A := by
      rw [Nat.factorial_succ n, hA,
        show (n + 1) * ((j + 1).factorial * A) = (j + 1).factorial * ((n + 1) * A) by ring,
        Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]
    rw [e1, e2, e3, ← add_mul]
    congr 1
    omega

/-! ## the concrete side and the DP, side by side -/

/-- number of uncertain points of an abstract state -/
def kA : AState → ℕ
  | .pre g => g.sum
  | .post kL kR => kL + kR

def natA : AState → ℕ
  | .pre g => natPre g
  | .post kL kR => natPost kL kR

def optA : AState → ℕ → Option ℕ
  | .pre g => optPre g
  | .post kL kR => optPost kL kR

theorem gl_kA_pre (g : List ℕ) : kA (.pre g) = g.sum := rfl

theorem gl_natA_pre (g : List ℕ) : natA (.pre g) = natPre g := rfl

theorem gl_optA_pre (g : List ℕ) : optA (.pre g) = optPre g := rfl

/-- histories reached by presenting unseen points one at a time -/
def Good (hist : List (Fin 24 × Bool)) : Prop := (hist.map Prod.fst).Nodup

theorem good_cons (hist : List (Fin 24 × Bool)) (x : Fin 24) (y : Bool) (h : Good hist)
    (hx : x ∈ unseen hist) : Good ((x, y) :: hist) := by
  unfold Good at *
  rw [List.map_cons, List.nodup_cons]
  refine ⟨?_, h⟩
  intro hm
  obtain ⟨e, he, hex⟩ := List.mem_map.1 hm
  exact mem_unseen.1 hx e he hex

theorem gl_good_nil : Good ([] : List (Fin 24 × Bool)) := List.nodup_nil

theorem gl_card_nil : (unseen ([] : List (Fin 24 × Bool))).card = 24 := by
  simp [unseen]

theorem gl_ne_nil : (VS (intervals 24) ([] : List (Fin 24 × Bool))).Nonempty := by
  rw [VS_nil]; exact ⟨_, Finset.mem_insert_self _ _⟩

/-- the uncertain points -/
def UncS (hist : List (Fin 24 × Bool)) : Finset (Fin 24) :=
  Finset.univ.filter (fun x : Fin 24 => uncertain (st hist) x.val)

theorem gl_mem_unc {hist : List (Fin 24 × Bool)} {x : Fin 24} :
    x ∈ UncS hist ↔ uncertain (st hist) x.val := by
  simp [UncS]

theorem gl_len_preMoves (g : List ℕ) : (preMoves g).length = g.sum := by
  simp [preMoves, List.length_flatMap]

theorem gl_len_postMoves (kL kR : ℕ) : (postMoves kL kR).length = kL + kR := by
  simp [postMoves]

theorem gl_card_of_perm {α : Type} (s : Finset (Fin 24)) (f : Fin 24 → α) (l : List α)
    (h : s.val.map f = (l : Multiset α)) : s.card = l.length := by
  have := congrArg Multiset.card h
  simpa using this

theorem gl_sum_of_perm {α : Type} (s : Finset (Fin 24)) (f : Fin 24 → α) (l : List α)
    (h : s.val.map f = (l : Multiset α)) (F : α → ℕ) : (l.map F).sum = ∑ x ∈ s, F (f x) := by
  rw [Finset.sum_eq_multiset_sum]
  have e : s.val.map (fun x => F (f x)) = (s.val.map f).map F := by rw [Multiset.map_map]; rfl
  rw [e, h]
  simp

theorem gl_mem_of_perm {α : Type} (s : Finset (Fin 24)) (f : Fin 24 → α) (l : List α)
    (h : s.val.map f = (l : Multiset α)) (a : α) : a ∈ l ↔ ∃ x ∈ s, f x = a := by
  rw [← Multiset.mem_coe, ← h, Multiset.mem_map]
  simp

theorem gl_fold_bridge {α : Type} (s : Finset (Fin 24)) (f : Fin 24 → α) (l : List α)
    (h : s.val.map f = (l : Multiset α)) (E : α → Option ℕ) (G : Fin 24 → Option ℕ)
    (hEG : ∀ x ∈ s, E (f x) = G x) (o : Option ℕ) (ho : o = (l.map E).foldl addOpt (some 0)) :
    (o = none ↔ ∃ x ∈ s, G x = none) ∧ (∀ T, o = some T → T = ∑ x ∈ s, (G x).getD 0) := by
  constructor
  · rw [ho, gl_foldl_none_iff, List.mem_map]
    constructor
    · rintro ⟨mv, hmv, hE⟩
      obtain ⟨x, hx, rfl⟩ := (gl_mem_of_perm s f l h mv).1 hmv
      exact ⟨x, hx, (hEG x hx) ▸ hE⟩
    · rintro ⟨x, hx, hG⟩
      exact ⟨f x, (gl_mem_of_perm s f l h (f x)).2 ⟨x, hx, rfl⟩, by rw [hEG x hx, hG]⟩
  · intro T hT
    rw [ho] at hT
    rw [gl_foldl_sum _ 0 T hT, zero_add, List.map_map, gl_sum_of_perm s f l h]
    exact Finset.sum_congr rfl (fun x hx => by simp only [Function.comp_apply, hEG x hx])

theorem gl_preMoves_mem {g : List ℕ} {mv : ℕ × ℕ × (ℕ × ℕ) × List ℕ} (h : mv ∈ preMoves g) :
    mv.2.2.1.1 + mv.2.2.1.2 + 1 ≤ g.sum ∧ (mv.2.2.2).sum + 1 = g.sum := by
  simp only [preMoves, List.mem_flatMap, List.mem_map, List.mem_range] at h
  obtain ⟨L, hL, j, hj, rfl⟩ := h
  have herase := (List.perm_cons_erase hL).sum_eq
  have hsplit := (Conc.splitGap_perm g L (j + 1)).sum_eq
  rw [List.sum_cons] at herase
  simp only [List.sum_append] at hsplit
  constructor
  · dsimp only; omega
  · dsimp only
    rw [hsplit]
    split_ifs <;> simp <;> omega

theorem gl_postMoves_mem {kL kR : ℕ} {mv : ℕ × ℕ × Bool × (ℕ × ℕ) × (ℕ × ℕ)}
    (h : mv ∈ postMoves kL kR) :
    mv.2.2.2.1.1 + mv.2.2.2.1.2 + 1 ≤ kL + kR ∧ mv.2.2.2.2.1 + mv.2.2.2.2.2 + 1 ≤ kL + kR := by
  simp only [postMoves, List.mem_append, List.mem_map, List.mem_range] at h
  rcases h with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ <;> (dsimp only; omega)

section bridge

variable (hist : List (Fin 24 × Bool)) (hg : Good hist) (hne : (VS (intervals 24) hist).Nonempty)

include hg hne

theorem gl_validPre (g : List ℕ) (hs : absC (st hist) = .pre g) : ValidPre g := by
  obtain ⟨h1, h2, h3⟩ := (st_reach hist hg hne).1 g hs
  exact ⟨h2, h3, by omega⟩

theorem gl_validPost (kL kR : ℕ) (hs : absC (st hist) = .post kL kR) : ValidPost kL kR := by
  have := (st_reach hist hg hne).2 kL kR hs
  show kL + kR ≤ 23
  omega

theorem gl_card_unc : (UncS hist).card = kA (absC (st hist)) := by
  rcases hs : absC (st hist) with g | ⟨kL, kR⟩
  · obtain ⟨⟨f, -, hperm⟩, -⟩ := pre_moves_perm hist hg hne g hs
    exact (gl_card_of_perm (UncS hist) f _ hperm).trans (gl_len_preMoves g)
  · obtain ⟨f, -, hperm⟩ := post_moves_perm hist hg hne kL kR hs
    exact (gl_card_of_perm (UncS hist) f _ hperm).trans (gl_len_postMoves kL kR)

theorem gl_unc_sub : UncS hist ⊆ unseen hist := fun x hx =>
  uncertain_unseen hist hg hne x (gl_mem_unc.1 hx)

theorem gl_filter_unc :
    (unseen hist).filter (fun x => uncertain (st hist) x.val) = UncS hist := by
  ext x
  simp only [Finset.mem_filter]
  exact ⟨fun h => gl_mem_unc.2 h.2, fun h => ⟨gl_unc_sub hist hg hne h, gl_mem_unc.1 h⟩⟩

theorem gl_k_le (n : ℕ) (hn : (unseen hist).card = n) : kA (absC (st hist)) ≤ n := by
  rw [← gl_card_unc hist hg hne, ← hn]
  exact Finset.card_le_card (gl_unc_sub hist hg hne)

theorem gl_card_known (n : ℕ) (hn : (unseen hist).card = n) :
    ((unseen hist).filter (fun x => ¬ uncertain (st hist) x.val)).card
      = n - kA (absC (st hist)) := by
  have := Finset.sum_filter_add_sum_filter_not (unseen hist) (fun x => uncertain (st hist) x.val)
    (fun _ => (1 : ℕ))
  rw [← Finset.card_eq_sum_ones, ← Finset.card_eq_sum_ones, ← Finset.card_eq_sum_ones] at this
  rw [gl_filter_unc hist hg hne, gl_card_unc hist hg hne, hn] at this
  omega

theorem gl_child_k (x : Fin 24) (hx : uncertain (st hist) x.val) (y : Bool) :
    kA (absC (upd (st hist) x.val y)) + 1 ≤ kA (absC (st hist)) := by
  have hxs : x ∈ UncS hist := gl_mem_unc.2 hx
  rcases hs : absC (st hist) with g | ⟨kL, kR⟩
  · obtain ⟨⟨f, hf, hperm⟩, -⟩ := pre_moves_perm hist hg hne g hs
    obtain ⟨-, -, h3, h4⟩ := hf x hx
    have hmem : f x ∈ preMoves g := (gl_mem_of_perm _ f _ hperm (f x)).2 ⟨x, hxs, rfl⟩
    have hm := gl_preMoves_mem hmem
    cases y
    · rw [h4]; show (f x).2.2.2.sum + 1 ≤ g.sum; omega
    · rw [h3]; show (f x).2.2.1.1 + (f x).2.2.1.2 + 1 ≤ g.sum; omega
  · obtain ⟨f, hf, hperm⟩ := post_moves_perm hist hg hne kL kR hs
    obtain ⟨-, -, -, h4, h5⟩ := hf x hx
    have hmem : f x ∈ postMoves kL kR := (gl_mem_of_perm _ f _ hperm (f x)).2 ⟨x, hxs, rfl⟩
    have hm := gl_postMoves_mem hmem
    cases y
    · rw [h5]; show (f x).2.2.2.2.1 + (f x).2.2.2.2.2 + 1 ≤ kL + kR; omega
    · rw [h4]; show (f x).2.2.2.1.1 + (f x).2.2.2.1.2 + 1 ≤ kL + kR; omega

theorem gl_unc_of_split (x : Fin 24)
    (h0 : (restrict (VS (intervals 24) hist) x false).Nonempty)
    (h1 : (restrict (VS (intervals 24) hist) x true).Nonempty) : uncertain (st hist) x.val := by
  by_contra hu
  by_cases hx : x ∈ unseen hist
  · obtain ⟨y, -, hy, -, -⟩ := known_point hist hg hne x hx hu
    cases y
    · rw [Bool.not_false] at hy; rw [hy] at h1; exact Finset.not_nonempty_empty h1
    · rw [Bool.not_true] at hy; rw [hy] at h0; exact Finset.not_nonempty_empty h0
  · rw [mem_unseen] at hx
    push_neg at hx
    obtain ⟨e, he, hex⟩ := hx
    obtain ⟨g0, hg0⟩ := h0
    obtain ⟨g1, hg1⟩ := h1
    have a0 := Finset.mem_filter.1 hg0
    have a1 := Finset.mem_filter.1 hg1
    have b0 := (mem_VS.1 a0.1).2 e he
    have b1 := (mem_VS.1 a1.1).2 e he
    rw [hex, a0.2] at b0
    rw [hex, a1.2] at b1
    rw [← b0] at b1
    exact Bool.noConfusion b1

theorem gl_k0_noshatter (hk : kA (absC (st hist)) = 0) (b : ℕ) :
    ¬ Shatters (VS (intervals 24) hist) (b + 1) := by
  intro hS
  obtain ⟨x, h0, h1⟩ := hS
  have hu := gl_unc_of_split hist hg hne x h0.nonempty h1.nonempty
  have : 0 < (UncS hist).card := Finset.card_pos.2 ⟨x, gl_mem_unc.2 hu⟩
  rw [gl_card_unc hist hg hne, hk] at this
  exact absurd this (lt_irrefl 0)

theorem gl_k0_opt (hk : kA (absC (st hist)) = 0) (b : ℕ) (hb : b ≤ 7) :
    optA (absC (st hist)) b = some 0 := by
  rcases hs : absC (st hist) with g | ⟨kL, kR⟩
  · rw [hs] at hk
    have hpos := (st_reach hist hg hne).1 g hs
    cases g with
    | nil => exact O1_pre_nil hb
    | cons a t =>
      exfalso
      have ha := hpos.2.2 a (by simp)
      have hk' : a + t.sum = 0 := by simpa [kA] using hk
      omega
  · rw [hs] at hk
    have hk' : kL + kR = 0 := hk
    obtain ⟨rfl, rfl⟩ : kL = 0 ∧ kR = 0 := by omega
    exact O1_post_zero hb

theorem gl_optA_anti (b : ℕ) (hb : b < 7) (T T' : ℕ) (h1 : optA (absC (st hist)) b = some T)
    (h2 : optA (absC (st hist)) (b + 1) = some T') : T' ≤ T := by
  rcases hs : absC (st hist) with g | ⟨kL, kR⟩
  · rw [hs] at h1 h2
    exact O2'_pre (gl_validPre hist hg hne g hs) hb h1 h2
  · rw [hs] at h1 h2
    exact O2'_post (gl_validPost hist hg hne kL kR hs) hb h1 h2

end bridge

/-- the per-point DP term for the natural learner -/
def natTerm (hist : List (Fin 24 × Bool)) (x : Fin 24) : ℕ :=
  (if natural 24 hist x then (restrict (VS (intervals 24) hist) x false).card
     else (restrict (VS (intervals 24) hist) x true).card) * fact (kA (absC (st hist)) - 1)
  + natA (absC (upd (st hist) x.val true)) *
      (fact (kA (absC (st hist)) - 1) / fact (kA (absC (upd (st hist) x.val true))))
  + natA (absC (upd (st hist) x.val false)) *
      (fact (kA (absC (st hist)) - 1) / fact (kA (absC (upd (st hist) x.val false))))

/-- the per-point DP entry for the constrained optimum -/
def optTerm (hist : List (Fin 24 × Bool)) (b : ℕ) (x : Fin 24) : Option ℕ :=
  moveEntry b (kA (absC (st hist))) (restrict (VS (intervals 24) hist) x true).card
    (restrict (VS (intervals 24) hist) x false).card
    (optA (absC (upd (st hist) x.val true))) (optA (absC (upd (st hist) x.val false)))
    (fact (kA (absC (st hist)) - 1) / fact (kA (absC (upd (st hist) x.val true))))
    (fact (kA (absC (st hist)) - 1) / fact (kA (absC (upd (st hist) x.val false))))

theorem gl_natA_rec (hist : List (Fin 24 × Bool)) (hg : Good hist)
    (hne : (VS (intervals 24) hist).Nonempty) (hk : 1 ≤ kA (absC (st hist))) :
    natA (absC (st hist)) = ∑ x ∈ UncS hist, natTerm hist x := by
  have hnt : ∀ x, natTerm hist x = natTerm hist x := fun _ => rfl
  rcases hs : absC (st hist) with g | ⟨kL, kR⟩
  · rw [hs] at hk
    obtain ⟨⟨f, hf, hperm⟩, hnat⟩ := pre_moves_perm hist hg hne g hs
    have hv := gl_validPre hist hg hne g hs
    show natPre g = _
    rw [N2 hv hk, gl_sum_of_perm _ f _ hperm]
    apply Finset.sum_congr rfl
    intro x hx
    have hu := gl_mem_unc.1 hx
    obtain ⟨h1, h2, h3, h4⟩ := hf x hu
    have hn := hnat x (gl_unc_sub hist hg hne hx)
    have hmem : f x ∈ preMoves g := (gl_mem_of_perm _ f _ hperm (f x)).2 ⟨x, hx, rfl⟩
    have hsum := (gl_preMoves_mem hmem).2
    unfold natTerm
    rw [hs, h3, h4, hn, h1]
    simp only [kA, natA, Bool.false_eq_true, if_false]
    rw [show (f x).2.2.2.sum = g.sum - 1 by omega, Nat.div_self (gl_fact_pos _), mul_one]
  · rw [hs] at hk
    obtain ⟨f, hf, hperm⟩ := post_moves_perm hist hg hne kL kR hs
    have hv := gl_validPost hist hg hne kL kR hs
    show natPost kL kR = _
    rw [N1 hv hk, gl_sum_of_perm _ f _ hperm]
    apply Finset.sum_congr rfl
    intro x hx
    have hu := gl_mem_unc.1 hx
    obtain ⟨h1, h2, h3, h4, h5⟩ := hf x hu
    unfold natTerm
    rw [hs, h3, h4, h5, h1, h2]
    simp only [kA, natA]

theorem gl_optA_rec (hist : List (Fin 24 × Bool)) (hg : Good hist)
    (hne : (VS (intervals 24) hist).Nonempty) (hk : 1 ≤ kA (absC (st hist))) (b : ℕ) (hb : b ≤ 7) :
    (optA (absC (st hist)) b = none ↔ ∃ x ∈ UncS hist, optTerm hist b x = none) ∧
    (∀ T, optA (absC (st hist)) b = some T → T = ∑ x ∈ UncS hist, (optTerm hist b x).getD 0) := by
  rcases hs : absC (st hist) with g | ⟨kL, kR⟩
  · rw [hs] at hk
    obtain ⟨⟨f, hf, hperm⟩, -⟩ := pre_moves_perm hist hg hne g hs
    have hv := gl_validPre hist hg hne g hs
    refine gl_fold_bridge (UncS hist) f (preMoves g) hperm
      (fun mv => moveEntry b g.sum mv.1 mv.2.1 (optPost mv.2.2.1.1 mv.2.2.1.2) (optPre mv.2.2.2)
        (fact (g.sum - 1) / fact (mv.2.2.1.1 + mv.2.2.1.2)) 1)
      (optTerm hist b) ?_ _ (O1_pre hv hk hb)
    intro x hx
    have hu := gl_mem_unc.1 hx
    obtain ⟨h1, h2, h3, h4⟩ := hf x hu
    have hmem : f x ∈ preMoves g := (gl_mem_of_perm _ f _ hperm (f x)).2 ⟨x, hx, rfl⟩
    have hsum := (gl_preMoves_mem hmem).2
    unfold optTerm
    rw [hs, h1, h2, h3, h4]
    simp only [kA, optA]
    rw [show (f x).2.2.2.sum = g.sum - 1 by omega, Nat.div_self (gl_fact_pos _)]
  · rw [hs] at hk
    obtain ⟨f, hf, hperm⟩ := post_moves_perm hist hg hne kL kR hs
    have hv := gl_validPost hist hg hne kL kR hs
    refine gl_fold_bridge (UncS hist) f (postMoves kL kR) hperm
      (fun mv => moveEntry b (kL + kR) mv.1 mv.2.1 (optPost mv.2.2.2.1.1 mv.2.2.2.1.2)
        (optPost mv.2.2.2.2.1 mv.2.2.2.2.2)
        (fact (kL + kR - 1) / fact (mv.2.2.2.1.1 + mv.2.2.2.1.2))
        (fact (kL + kR - 1) / fact (mv.2.2.2.2.1 + mv.2.2.2.2.2)))
      (optTerm hist b) ?_ _ (O1_post hv hk hb)
    intro x hx
    have hu := gl_mem_unc.1 hx
    obtain ⟨h1, h2, -, h4, h5⟩ := hf x hu
    unfold optTerm
    rw [hs, h1, h2, h4, h5]
    simp only [kA, optA]

/-- none in the DP means the version space has Littlestone dimension > b, and conversely -/
theorem gl_link : ∀ (n : ℕ) (hist : List (Fin 24 × Bool)), Good hist → (unseen hist).card = n →
    (VS (intervals 24) hist).Nonempty → ∀ b, b ≤ 7 →
      (optA (absC (st hist)) b = none ↔ Shatters (VS (intervals 24) hist) (b + 1)) := by
  intro n
  induction n with
  | zero =>
    intro hist hg hn hne b hb
    have hk : kA (absC (st hist)) = 0 := by
      have := gl_k_le hist hg hne 0 hn; omega
    rw [gl_k0_opt hist hg hne hk b hb]
    exact ⟨fun h => by simp at h, fun h => absurd h (gl_k0_noshatter hist hg hne hk b)⟩
  | succ n ih =>
    intro hist hg hn hne b hb
    by_cases hk0 : kA (absC (st hist)) = 0
    · rw [gl_k0_opt hist hg hne hk0 b hb]
      exact ⟨fun h => by simp at h, fun h => absurd h (gl_k0_noshatter hist hg hne hk0 b)⟩
    have hk : 1 ≤ kA (absC (st hist)) := by omega
    rw [(gl_optA_rec hist hg hne hk b hb).1]
    have hc : ∀ x ∈ UncS hist, ∀ y : Bool, ∀ b', b' ≤ 7 →
        (optA (absC (upd (st hist) x.val y)) b' = none ↔
          Shatters (restrict (VS (intervals 24) hist) x y) (b' + 1)) := by
      intro x hx y b' hb'
      have hxU := gl_unc_sub hist hg hne hx
      rw [restrict_VS]
      exact ih ((x, y) :: hist) (good_cons hist x y hg hxU)
        (by rw [unseen_cons, Finset.card_erase_of_mem hxU, hn]; rfl)
        (uncertain_child_nonempty hist hg hne x (gl_mem_unc.1 hx) y) b' hb'
    have hUne : (UncS hist).Nonempty :=
      Finset.card_pos.1 (by rw [gl_card_unc hist hg hne]; omega)
    rcases b with _ | b'
    · constructor
      · intro _
        obtain ⟨x, hx⟩ := hUne
        have hxu := gl_mem_unc.1 hx
        refine ⟨x, ?_, ?_⟩
        · show (restrict (VS (intervals 24) hist) x false).Nonempty
          rw [restrict_VS]; exact uncertain_child_nonempty hist hg hne x hxu false
        · show (restrict (VS (intervals 24) hist) x true).Nonempty
          rw [restrict_VS]; exact uncertain_child_nonempty hist hg hne x hxu true
      · intro _
        obtain ⟨x, hx⟩ := hUne
        exact ⟨x, hx, gl_entry_zero _ _ _ _ _ _ _⟩
    · have hb' : b' ≤ 7 := by omega
      constructor
      · rintro ⟨x, hx, hE⟩
        unfold optTerm at hE
        rw [gl_entry_none _ _ _ _ _ _ _ _ (by omega)] at hE
        simp only [Nat.add_sub_cancel] at hE
        have e1 := hc x hx true b' hb'
        have e2 := hc x hx false (b' + 1) hb
        have e3 := hc x hx true (b' + 1) hb
        have e4 := hc x hx false b' hb'
        rcases hE with ⟨h1 | h1, h2 | h2⟩
        · exact gl_shatters_mono _ (restrict_subset _ x true) (e3.1 h2)
        · exact ⟨x, e4.1 h2, e1.1 h1⟩
        · exact gl_shatters_mono _ (restrict_subset _ x false) (e2.1 h1)
        · exact gl_shatters_mono _ (restrict_subset _ x false) (e2.1 h1)
      · intro hS
        obtain ⟨x, h0, h1⟩ := hS
        have hxu := gl_unc_of_split hist hg hne x h0.nonempty h1.nonempty
        have hx := gl_mem_unc.2 hxu
        refine ⟨x, hx, ?_⟩
        unfold optTerm
        rw [gl_entry_none _ _ _ _ _ _ _ _ (by omega)]
        simp only [Nat.add_sub_cancel]
        exact ⟨Or.inl ((hc x hx true b' hb').2 h1), Or.inr ((hc x hx false b' hb').2 h0)⟩

/-! ## potentials -/

/-- scale from orders of the uncertain points to orders of all unseen points -/
def scale (hist : List (Fin 24 × Bool)) : ℕ :=
  (unseen hist).card.factorial / (kA (absC (st hist))).factorial

noncomputable def ΨN (hist : List (Fin 24 × Bool)) : ℕ :=
  if (VS (intervals 24) hist).Nonempty then scale hist * natA (absC (st hist)) else 0

noncomputable def ΨO (hist : List (Fin 24 × Bool)) (b : ℕ) : ℕ :=
  if (hist.map Prod.fst).Nodup ∧ (VS (intervals 24) hist).Nonempty ∧ b ≤ 7 then
    scale hist * (optA (absC (st hist)) b).getD 0 else 0

theorem gl_ΨN_child (hist : List (Fin 24 × Bool)) (n : ℕ) (hn : (unseen hist).card = n + 1)
    (x : Fin 24) (hx : x ∈ unseen hist) (y : Bool)
    (hne : (restrict (VS (intervals 24) hist) x y).Nonempty) :
    ΨN ((x, y) :: hist) = n.factorial / (kA (absC (upd (st hist) x.val y))).factorial *
      natA (absC (upd (st hist) x.val y)) := by
  unfold ΨN scale
  rw [← restrict_VS, if_pos hne, unseen_cons, Finset.card_erase_of_mem hx, hn, Nat.add_sub_cancel,
    st_cons]

theorem gl_ΨN_empty (hist : List (Fin 24 × Bool)) (x : Fin 24) (y : Bool)
    (he : restrict (VS (intervals 24) hist) x y = ∅) : ΨN ((x, y) :: hist) = 0 := by
  unfold ΨN
  rw [← restrict_VS, he]
  simp

theorem gl_ΨO_child (hist : List (Fin 24 × Bool)) (hg : Good hist) (n : ℕ)
    (hn : (unseen hist).card = n + 1) (x : Fin 24) (hx : x ∈ unseen hist) (y : Bool)
    (hne : (restrict (VS (intervals 24) hist) x y).Nonempty) (b : ℕ) (hb : b ≤ 7) :
    ΨO ((x, y) :: hist) b = n.factorial / (kA (absC (upd (st hist) x.val y))).factorial *
      (optA (absC (upd (st hist) x.val y)) b).getD 0 := by
  have hg' := good_cons hist x y hg hx
  unfold ΨO scale
  rw [← restrict_VS, if_pos ⟨hg', hne, hb⟩, unseen_cons, Finset.card_erase_of_mem hx, hn,
    Nat.add_sub_cancel, st_cons]

theorem gl_ΨO_empty (hist : List (Fin 24 × Bool)) (b : ℕ) (he : VS (intervals 24) hist = ∅) :
    ΨO hist b = 0 := by
  unfold ΨO
  rw [he]
  simp

theorem gl_ΨO_base (hist : List (Fin 24 × Bool)) (b : ℕ) (h0 : (unseen hist).card = 0) :
    ΨO hist b = 0 := by
  unfold ΨO
  split_ifs with h
  · obtain ⟨hg, hne, hb⟩ := h
    have hk : kA (absC (st hist)) = 0 := by
      have := gl_k_le hist hg hne 0 h0; omega
    rw [gl_k0_opt hist hg hne hk b hb]
    simp
  · rfl

/-! ## the natural learner -/

theorem gl_nat_step (hist : List (Fin 24 × Bool)) (n : ℕ) (hg : Good hist)
    (hn : (unseen hist).card = n + 1) (hne : (VS (intervals 24) hist).Nonempty) :
    ∑ x ∈ unseen hist, (n.factorial * (restrict (VS (intervals 24) hist) x (!natural 24 hist x)).card
        + ΨN ((x, false) :: hist) + ΨN ((x, true) :: hist)) ≤ ΨN hist := by
  have hkU := gl_k_le hist hg hne (n + 1) hn
  have hknown : ∀ x ∈ (unseen hist).filter (fun x => ¬ uncertain (st hist) x.val),
      n.factorial * (restrict (VS (intervals 24) hist) x (!natural 24 hist x)).card
        + ΨN ((x, false) :: hist) + ΨN ((x, true) :: hist)
        = n.factorial / (kA (absC (st hist))).factorial * natA (absC (st hist)) := by
    intro x hx
    obtain ⟨hxU, hxu⟩ := Finset.mem_filter.1 hx
    obtain ⟨y, hVy, hVny, habs, hnat⟩ := known_point hist hg hne x hxU hxu
    have hney : (restrict (VS (intervals 24) hist) x y).Nonempty := by rw [hVy]; exact hne
    rw [hnat]
    cases y
    · rw [hVny, gl_ΨN_child hist n hn x hxU false hney, gl_ΨN_empty hist x true hVny, habs]
      simp
    · rw [hVny, gl_ΨN_child hist n hn x hxU true hney, gl_ΨN_empty hist x false hVny, habs]
      simp
  have hunc : ∀ x ∈ UncS hist,
      n.factorial * (restrict (VS (intervals 24) hist) x (!natural 24 hist x)).card
        + ΨN ((x, false) :: hist) + ΨN ((x, true) :: hist)
        = n.factorial / (kA (absC (st hist)) - 1).factorial * natTerm hist x := by
    intro x hx
    have hxu := gl_mem_unc.1 hx
    have hxU := gl_unc_sub hist hg hne hx
    have hkT := gl_child_k hist hg hne x hxu true
    have hkF := gl_child_k hist hg hne x hxu false
    have hneT : (restrict (VS (intervals 24) hist) x true).Nonempty := by
      rw [restrict_VS]; exact uncertain_child_nonempty hist hg hne x hxu true
    have hneF : (restrict (VS (intervals 24) hist) x false).Nonempty := by
      rw [restrict_VS]; exact uncertain_child_nonempty hist hg hne x hxu false
    have e1 := gl_div_mul n (kA (absC (st hist)) - 1) (by omega)
    have eT := gl_div_div n (kA (absC (st hist)) - 1) (kA (absC (upd (st hist) x.val true)))
      (by omega) (by omega)
    have eF := gl_div_div n (kA (absC (st hist)) - 1) (kA (absC (upd (st hist) x.val false)))
      (by omega) (by omega)
    rw [gl_ΨN_child hist n hn x hxU false hneF, gl_ΨN_child hist n hn x hxU true hneT]
    unfold natTerm
    simp only [gl_fact]
    rw [← eT, ← eF]
    generalize n.factorial / (kA (absC (st hist)) - 1).factorial = D at e1 ⊢
    rw [← e1]
    cases natural 24 hist x <;> simp <;> ring
  rw [← Finset.sum_filter_add_sum_filter_not (unseen hist) (fun x => uncertain (st hist) x.val),
    gl_filter_unc hist hg hne, Finset.sum_congr rfl hunc, Finset.sum_congr rfl hknown,
    ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, gl_card_known hist hg hne (n + 1) hn]
  unfold ΨN scale
  rw [if_pos hne, hn]
  rcases Nat.eq_zero_or_pos (kA (absC (st hist))) with hk0 | hk1
  · have hU0 : UncS hist = ∅ :=
      Finset.card_eq_zero.1 (by rw [gl_card_unc hist hg hne]; exact hk0)
    rw [hU0, Finset.sum_empty, hk0]
    simp [Nat.factorial_succ]
    apply le_of_eq
    ring
  · rw [← gl_natA_rec hist hg hne hk1, ← gl_scale n _ hk1 hkU]
    apply le_of_eq
    ring

theorem natural_total : tot (natural 24) (intervals 24) [] ≤ 579635631078424015011840000 := by
  have h := upper_bound (natural 24) (intervals 24) ΨN Good good_cons
    (fun hist n hg hn hne => gl_nat_step hist n hg hn hne) 24 [] gl_good_nil gl_card_nil
  have e : ΨN [] = natPre [24] := by
    unfold ΨN scale
    rw [if_pos gl_ne_nil, gl_card_nil, absC_st_nil (by norm_num),
      gl_kA_pre, gl_natA_pre, List.sum_singleton, Nat.div_self (Nat.factorial_pos 24), one_mul]
  rw [e, N3] at h
  exact h

/-! ## the constrained optimum -/

theorem gl_opt_step (hist : List (Fin 24 × Bool)) (b n : ℕ) (hg : Good hist)
    (hn : (unseen hist).card = n + 1) (hne : (VS (intervals 24) hist).Nonempty)
    (hS : ¬ Shatters (VS (intervals 24) hist) (b + 1)) (p : Fin 24 → Bool)
    (hp : ∀ x ∈ unseen hist, ¬ Shatters (restrict (VS (intervals 24) hist) x (!p x)) b) :
    ΨO hist b ≤ ∑ x ∈ unseen hist, (n.factorial * (restrict (VS (intervals 24) hist) x (!p x)).card
      + ΨO ((x, p x) :: hist) b + ΨO ((x, !p x) :: hist) (b - 1)) := by
  by_cases hb : b ≤ 7
  swap
  · have h0 : ΨO hist b = 0 := by
      unfold ΨO; rw [if_neg (fun h => hb h.2.2)]
    rw [h0]; exact Nat.zero_le _
  rcases hT : optA (absC (st hist)) b with _ | T
  · have h0 : ΨO hist b = 0 := by
      unfold ΨO; rw [hT]; simp
    rw [h0]; exact Nat.zero_le _
  have hkU := gl_k_le hist hg hne (n + 1) hn
  have hval : ΨO hist b = (n + 1).factorial / (kA (absC (st hist))).factorial * T := by
    unfold ΨO scale; rw [if_pos ⟨hg, hne, hb⟩, hn, hT]; rfl
  have hknown : ∀ x ∈ (unseen hist).filter (fun x => ¬ uncertain (st hist) x.val),
      n.factorial / (kA (absC (st hist))).factorial * T ≤
        n.factorial * (restrict (VS (intervals 24) hist) x (!p x)).card
          + ΨO ((x, p x) :: hist) b + ΨO ((x, !p x) :: hist) (b - 1) := by
    intro x hx
    obtain ⟨hxU, hxu⟩ := Finset.mem_filter.1 hx
    obtain ⟨y, hVy, hVny, habs, -⟩ := known_point hist hg hne x hxU hxu
    have hney : (restrict (VS (intervals 24) hist) x y).Nonempty := by rw [hVy]; exact hne
    by_cases hpy : p x = y
    · rw [hpy, gl_ΨO_child hist hg n hn x hxU y hney b hb, habs, hT, Option.getD_some]
      exact le_add_right (le_add_left le_rfl)
    · have hpy' : p x = !y := by cases h : p x <;> cases y <;> simp_all
      have hns := hp x hxU
      rw [hpy', Bool.not_not, hVy] at hns
      rw [hpy', Bool.not_not]
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := by
        rcases Nat.eq_zero_or_pos b with h | h
        · subst h; exact absurd hne hns
        · exact ⟨b - 1, by omega⟩
      have hl := gl_link (n + 1) hist hg hn hne b' (by omega)
      rcases hT' : optA (absC (st hist)) b' with _ | T'
      · exact absurd (hl.1 hT') hns
      · have hle := gl_optA_anti hist hg hne b' (by omega) T' T hT' hT
        rw [Nat.add_sub_cancel, gl_ΨO_child hist hg n hn x hxU y hney b' (by omega), habs, hT',
          Option.getD_some]
        have := Nat.mul_le_mul_left (n.factorial / (kA (absC (st hist))).factorial) hle
        exact this.trans (le_add_left le_rfl)
  have hunc : ∀ x ∈ UncS hist,
      n.factorial / (kA (absC (st hist)) - 1).factorial * (optTerm hist b x).getD 0 ≤
        n.factorial * (restrict (VS (intervals 24) hist) x (!p x)).card
          + ΨO ((x, p x) :: hist) b + ΨO ((x, !p x) :: hist) (b - 1) := by
    intro x hx
    have hxu := gl_mem_unc.1 hx
    have hxU := gl_unc_sub hist hg hne hx
    have hk1 : 1 ≤ kA (absC (st hist)) := by
      rw [← gl_card_unc hist hg hne]; exact Finset.card_pos.2 ⟨x, hx⟩
    have hkT := gl_child_k hist hg hne x hxu true
    have hkF := gl_child_k hist hg hne x hxu false
    have hneT : (restrict (VS (intervals 24) hist) x true).Nonempty := by
      rw [restrict_VS]; exact uncertain_child_nonempty hist hg hne x hxu true
    have hneF : (restrict (VS (intervals 24) hist) x false).Nonempty := by
      rw [restrict_VS]; exact uncertain_child_nonempty hist hg hne x hxu false
    have hcard : ∀ y : Bool, (unseen ((x, y) :: hist)).card = n := by
      intro y; rw [unseen_cons, Finset.card_erase_of_mem hxU, hn]; rfl
    have lk : ∀ y : Bool, ∀ c, c ≤ 7 → (optA (absC (upd (st hist) x.val y)) c = none ↔
        Shatters (restrict (VS (intervals 24) hist) x y) (c + 1)) := by
      intro y c hc
      rw [restrict_VS]
      exact gl_link n ((x, y) :: hist) (good_cons hist x y hg hxU) (hcard y)
        (uncertain_child_nonempty hist hg hne x hxu y) c hc
    have hb0 : b ≠ 0 := by
      rintro rfl
      have h0 : optA (absC (st hist)) 0 = none :=
        (gl_optA_rec hist hg hne hk1 0 (by omega)).1.2 ⟨x, hx, gl_entry_zero _ _ _ _ _ _ _⟩
      rw [hT] at h0; simp at h0
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    have e1 := gl_div_mul n (kA (absC (st hist)) - 1) (by omega)
    have eT := gl_div_div n (kA (absC (st hist)) - 1) (kA (absC (upd (st hist) x.val true)))
      (by omega) (by omega)
    have eF := gl_div_div n (kA (absC (st hist)) - 1) (kA (absC (upd (st hist) x.val false)))
      (by omega) (by omega)
    have hpx := hp x hxU
    cases hpv : p x
    · rw [hpv, Bool.not_false] at hpx
      simp only [Bool.not_false]
      obtain ⟨xT, hxT⟩ : ∃ v, optA (absC (upd (st hist) x.val true)) b' = some v := by
        rcases h : optA (absC (upd (st hist) x.val true)) b' with _ | v
        · exact absurd ((lk true b' (by omega)).1 h) hpx
        · exact ⟨v, rfl⟩
      obtain ⟨yF, hyF⟩ : ∃ v, optA (absC (upd (st hist) x.val false)) (b' + 1) = some v := by
        rcases h : optA (absC (upd (st hist) x.val false)) (b' + 1) with _ | v
        · exact absurd (gl_shatters_mono _ (restrict_subset _ x false) ((lk false (b' + 1) hb).1 h)) hS
        · exact ⟨v, rfl⟩
      have hle : (optTerm hist (b' + 1) x).getD 0 ≤
          (restrict (VS (intervals 24) hist) x true).card * fact (kA (absC (st hist)) - 1)
          + xT * (fact (kA (absC (st hist)) - 1) / fact (kA (absC (upd (st hist) x.val true))))
          + yF * (fact (kA (absC (st hist)) - 1) / fact (kA (absC (upd (st hist) x.val false)))) :=
        gl_entry_le0 _ _ _ _ _ _ _ _ _ _ (by omega) (by rw [Nat.add_sub_cancel]; exact hxT) hyF
      rw [gl_ΨO_child hist hg n hn x hxU false hneF (b' + 1) hb,
        gl_ΨO_child hist hg n hn x hxU true hneT b' (by omega), hxT, hyF]
      simp only [Option.getD_some]
      have hm := Nat.mul_le_mul_left (n.factorial / (kA (absC (st hist)) - 1).factorial) hle
      simp only [gl_fact] at hm
      rw [← eT, ← eF]
      generalize n.factorial / (kA (absC (st hist)) - 1).factorial = D at e1 hm ⊢
      rw [← e1]
      refine hm.trans (le_of_eq ?_)
      ring
    · rw [hpv, Bool.not_true] at hpx
      simp only [Bool.not_true]
      obtain ⟨xT, hxT⟩ : ∃ v, optA (absC (upd (st hist) x.val true)) (b' + 1) = some v := by
        rcases h : optA (absC (upd (st hist) x.val true)) (b' + 1) with _ | v
        · exact absurd (gl_shatters_mono _ (restrict_subset _ x true) ((lk true (b' + 1) hb).1 h)) hS
        · exact ⟨v, rfl⟩
      obtain ⟨yF, hyF⟩ : ∃ v, optA (absC (upd (st hist) x.val false)) b' = some v := by
        rcases h : optA (absC (upd (st hist) x.val false)) b' with _ | v
        · exact absurd ((lk false b' (by omega)).1 h) hpx
        · exact ⟨v, rfl⟩
      have hle : (optTerm hist (b' + 1) x).getD 0 ≤
          (restrict (VS (intervals 24) hist) x false).card * fact (kA (absC (st hist)) - 1)
          + xT * (fact (kA (absC (st hist)) - 1) / fact (kA (absC (upd (st hist) x.val true))))
          + yF * (fact (kA (absC (st hist)) - 1) / fact (kA (absC (upd (st hist) x.val false)))) :=
        gl_entry_le1 _ _ _ _ _ _ _ _ _ _ (by omega) hxT (by rw [Nat.add_sub_cancel]; exact hyF)
      rw [gl_ΨO_child hist hg n hn x hxU true hneT (b' + 1) hb,
        gl_ΨO_child hist hg n hn x hxU false hneF b' (by omega), hxT, hyF]
      simp only [Option.getD_some]
      have hm := Nat.mul_le_mul_left (n.factorial / (kA (absC (st hist)) - 1).factorial) hle
      simp only [gl_fact] at hm
      rw [← eT, ← eF]
      generalize n.factorial / (kA (absC (st hist)) - 1).factorial = D at e1 hm ⊢
      rw [← e1]
      refine hm.trans (le_of_eq ?_)
      ring
  rw [hval, ← Finset.sum_filter_add_sum_filter_not (unseen hist) (fun x => uncertain (st hist) x.val),
    gl_filter_unc hist hg hne]
  have h1 := Finset.sum_le_sum hunc
  have h2 := Finset.sum_le_sum hknown
  rw [← Finset.mul_sum] at h1
  rw [Finset.sum_const, smul_eq_mul, gl_card_known hist hg hne (n + 1) hn] at h2
  rcases Nat.eq_zero_or_pos (kA (absC (st hist))) with hk0 | hk1
  · rw [hk0] at h2 ⊢
    simp only [Nat.factorial_zero, Nat.div_one, Nat.sub_zero] at h2 ⊢
    rw [Nat.factorial_succ, show (n + 1) * n.factorial * T = (n + 1) * (n.factorial * T) by ring]
    exact le_add_left h2
  · have hTs := (gl_optA_rec hist hg hne hk1 b hb).2 T hT
    rw [← hTs] at h1
    rw [← gl_scale n _ hk1 hkU]
    nlinarith [h1, h2]

theorem optimal_total (L : Learner 24) (hL : MistakeBound L 7) :
    580887626057296656924672000 ≤ tot L (intervals 24) [] := by
  have hF : Feasible L (intervals 24) [] 7 := by
    intro h hh xs hnd _
    rw [VS_nil] at hh
    exact hL h hh xs hnd
  have h := lower_bound L (intervals 24) ΨO Good good_cons gl_ΨO_empty gl_ΨO_base
    (fun hist b n hg hn hne hS p hp => gl_opt_step hist b n hg hn hne hS p hp)
    24 [] 7 gl_good_nil gl_card_nil hF
  have e : ΨO [] 7 = (optPre [24] 7).getD 0 := by
    unfold ΨO scale
    rw [if_pos ⟨gl_good_nil, gl_ne_nil, le_rfl⟩, gl_card_nil, absC_st_nil (by norm_num),
      gl_kA_pre, gl_optA_pre, List.sum_singleton, Nat.div_self (Nat.factorial_pos 24), one_mul]
  rw [e, O3, Option.getD_some] at h
  exact h

/-! ## Littlestone dimension -/

theorem ldim_le : ldim (intervals 24) ≤ 7 := by
  have hroot : ¬ Shatters (intervals 24) 8 := by
    intro hS
    have h := (gl_link 24 [] gl_good_nil gl_card_nil gl_ne_nil 7 le_rfl).2 (by rw [VS_nil]; exact hS)
    rw [absC_st_nil (by norm_num)] at h
    simp only [optA] at h
    rw [O3] at h
    simp at h
  obtain ⟨d, hd⟩ : ∃ d, ldim (intervals 24) = d := ⟨_, rfl⟩
  have hd' : Nat.findGreatest (fun d => Shatters (intervals 24) d) 24 = d := hd
  rw [hd]
  rcases Nat.lt_or_ge 7 d with hlt | hle
  · exfalso
    have hsp : Shatters (intervals 24) d := Nat.findGreatest_of_ne_zero hd' (by omega)
    exact hroot (gl_shatters_le 8 d hlt hsp)
  · exact hle

/-- **Problem (4) of Daga and Ramu fails at m = 24**: no learner for Int₂₄ makes at most
Ldim(Int₂₄) mistakes against every adversary and averages no more mistakes than the natural
learner on a uniformly random target presented in uniformly random order. -/
theorem not_problem4At_24 : ¬ Problem4At 24 := by
  rintro ⟨L, hL, hmean⟩
  have hL7 : MistakeBound L 7 := fun h hh xs hxs => (hL h hh xs hxs).trans ldim_le
  have h1 := optimal_total L hL7
  have h2 := natural_total
  have hden : (0 : ℚ) < ((intervals 24).card * (Nat.factorial 24) : ℚ) := by
    have c1 : 0 < (intervals 24).card := Finset.card_pos.2 ⟨_, Finset.mem_insert_self _ _⟩
    have q1 : (0 : ℚ) < ((intervals 24).card : ℚ) := by exact_mod_cast c1
    have q2 : (0 : ℚ) < ((Nat.factorial 24 : ℕ) : ℚ) := by exact_mod_cast Nat.factorial_pos 24
    exact mul_pos q1 q2
  unfold mean at hmean
  rw [div_le_div_iff_of_pos_right hden] at hmean
  have e1 := tot_nil L
  have e2 := tot_nil (natural 24)
  have hq : ((tot L (intervals 24) [] : ℕ) : ℚ) ≤ ((tot (natural 24) (intervals 24) [] : ℕ) : ℚ) := by
    rw [e1, e2]
    push_cast
    exact hmean
  have hn : tot L (intervals 24) [] ≤ tot (natural 24) (intervals 24) [] := by exact_mod_cast hq
  omega

theorem not_problem4 : ¬ Problem4 := fun h => not_problem4At_24 (h 24)

end LearnerMean


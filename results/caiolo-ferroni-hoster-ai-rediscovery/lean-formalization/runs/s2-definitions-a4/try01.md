```lean
import Mathlib

noncomputable section

open Polynomial
open scoped BigOperators

namespace DualChow

universe u

structure Grading (P : Type u) [PartialOrder P] [BoundedOrder P] where
  rk : P → ℕ
  bot_rank : rk ⊥ = 0
  strict : StrictMono rk
  cover_rank : ∀ {s t : P}, CovBy s t → rk t = rk s + 1

abbrev V (P : Type u) := P → Polynomial ℤ

def scalar (P : Type u) (a : Polynomial ℤ) : V P := fun _ => a

variable {P : Type u} [Fintype P] [PartialOrder P] [BoundedOrder P]

def fiber (g : Grading P) (i : ℕ) (t : P) : Finset P := by
  classical
  exact Finset.univ.filter (fun w => g.rk w = i ∧ w ≤ t)

def layer {A : Type*} [AddCommMonoid A] (g : Grading P)
    (i : ℕ) (v : P → A) (t : P) : A :=
  ∑ w ∈ fiber g i t, v w

private def layerHom {A : Type*} [AddCommMonoid A] (g : Grading P)
    (i : ℕ) : (P → A) →+ (P → A) where
  toFun := layer g i
  map_zero' := by funext t; simp [layer]
  map_add' := by
    intro v w
    funext t
    simp [layer, Finset.sum_add_distrib]

private theorem fiber_zero (g : Grading P) (t : P) :
    fiber g 0 t = {⊥} := by
  classical
  ext w
  simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hw, _⟩
    by_contra h
    have hl : (⊥ : P) < w := lt_of_le_of_ne bot_le (Ne.symm h)
    exact (ne_of_lt (g.strict hl)) (g.bot_rank.trans hw.symm)
  · rintro rfl
    exact ⟨g.bot_rank, bot_le⟩

/- Rank sets are stored in decreasing order. For proper selected ranks,
   peeling off the largest one counts each strict flag exactly once. -/
def flagCount (g : Grading P) : List ℕ → P → ℕ
  | [], _ => 1
  | j :: s, t => layer g j (flagCount g s) t

/-- Subset inclusion-exclusion: keeping the head has sign +, dropping it sign -. -/
def ie {A : Type*} [AddCommGroup A] : List ℕ → (List ℕ → A) → A
  | [], f => f []
  | j :: s, f => ie s (fun t => f (j :: t)) - ie s f

def flagH (g : Grading P) (s : List ℕ) : P → ℤ :=
  ie s (fun t p => (flagCount g t p : ℤ))

private theorem ie_map {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (φ : A →+ B) (s : List ℕ) (f : List ℕ → A) :
    ie s (fun t => φ (f t)) = φ (ie s f) := by
  induction s generalizing f with
  | nil => rfl
  | cons j s ih =>
    change ie s (fun t => φ (f (j :: t))) - ie s (fun t => φ (f t)) =
      φ (ie s (fun t => f (j :: t)) - ie s f)
    rw [map_sub]
    exact congrArg₂ (· - ·) (ih (fun t => f (j :: t))) (ih f)

theorem flagH_cons (g : Grading P) (j : ℕ) (s : List ℕ) :
    flagH g (j :: s) = layer g j (flagH g s) - flagH g s := by
  let f : List ℕ → P → ℤ := fun t p => (flagCount g t p : ℤ)
  let L : (P → ℤ) →+ (P → ℤ) := layerHom g j
  have hf (t : List ℕ) : f (j :: t) = L (f t) := by
    funext p
    simp [f, L, flagCount, layerHom, layer]
  change ie s (fun t => f (j :: t)) - ie s f = L (ie s f) - ie s f
  simp_rw [hf]
  rw [ie_map]

/- Incidence rows are indexed by rank and endpoint. Only entries at the
   endpoint's actual rank are read by a layer. `zeta g a` multiplies a row
   on the right by the zeta kernel weighted by a^(rank difference), for
   constant a. The separate diagonal term has weight one. -/
def prior (g : Grading P) (a : V P) (h : ℕ → V P) : ℕ → V P
  | 0 => 0
  | i + 1 => a * (prior g a h i + layer g i (h i))

theorem prior_eq_sum (g : Grading P) (a : V P) (h : ℕ → V P) (n : ℕ) :
    prior g a h n = ∑ i ∈ Finset.range n, a ^ (n - i) * layer g i (h i) := by
  induction n with
  | zero => simp [prior]
  | succ n ih =>
    rw [prior, ih, mul_add, Finset.mul_sum, Finset.sum_range_succ]
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [show n + 1 - i = (n - i) + 1 by omega, pow_succ]
      ring
    · simp

def zeta (g : Grading P) (a : V P) (h : ℕ → V P) (i : ℕ) : V P :=
  h i + prior g a h i

private def before (g : Grading P) (a : V P) (h : ℕ → V P) : ℕ → V P
  | 0 => 0
  | i + 1 => a * (before g a h i + layer g i (h i - before g a h i))

def unZeta (g : Grading P) (a : V P) (h : ℕ → V P) (i : ℕ) : V P :=
  h i - before g a h i

private theorem prior_unZeta (g : Grading P) (a : V P) (h : ℕ → V P) (n : ℕ) :
    prior g a (unZeta g a h) n = before g a h n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    change a * (prior g a (unZeta g a h) i + layer g i (h i - before g a h i)) = _
    rw [ih]
    rfl

theorem zeta_inverse (g : Grading P) (a : V P) (h : ℕ → V P) :
    zeta g a (unZeta g a h) = h ∧ unZeta g a (zeta g a h) = h := by
  constructor
  · funext i
    change h i - before g a h i + prior g a (unZeta g a h) i = h i
    rw [prior_unZeta, sub_add_cancel]
  · have hb (i : ℕ) : before g a (zeta g a h) i = prior g a h i := by
      induction i with
      | zero => rfl
      | succ j ih =>
        change a * (before g a (zeta g a h) j +
          layer g j ((h j + prior g a h j) - before g a (zeta g a h) j)) = _
        rw [ih]
        simp [prior]
    funext i
    change (h i + prior g a h i) - before g a (zeta g a h) i = h i
    simp [hb]

/-- Signed reverse of χ = ζ⁻¹ ζʳᵉᵛ: the two zeta weights are -X and -1,
    respectively. No inversion of the order on P is involved. -/
def revKernel (g : Grading P) (h : ℕ → V P) : ℕ → V P :=
  zeta g (-1) (unZeta g (-(scalar P X)) h)

/- The first register is the strict-prefix part of the -X zeta transform.
   The second register keeps the exact divided difference; this avoids
   polynomial division even on zero or degenerate intervals. -/
private def advance (g : Grading P) (i : ℕ) (z : V P × V P) (v : V P) :
    V P × V P :=
  let u := z.1 + layer g i (v - z.1)
  (-(scalar P X) * u, u - z.2)

private def history (g : Grading P) (h : ℕ → V P) : ℕ → V P × V P
  | 0 => (0, 0)
  | i + 1 => advance g i (history g h i) (h i)

private theorem history_spec (g : Grading P) (h : ℕ → V P) (n : ℕ) :
    (history g h n).1 = before g (-(scalar P X)) h n ∧
    prior g (-1) (unZeta g (-(scalar P X)) h) n =
      (history g h n).1 + (scalar P X - 1) * (history g h n).2 := by
  induction n with
  | zero => simp [history, before, prior]
  | succ i ih =>
    constructor
    · simp only [history, advance, before, ih.1]
    · let z := history g h i
      let x := scalar P X
      let u := z.1 + layer g i (h i - z.1)
      change (-1 : V P) * (prior g (-1) (unZeta g (-x) h) i +
        layer g i (unZeta g (-x) h i)) = -x * u + (x - 1) * (u - z.2)
      rw [ih.2]
      change (-1 : V P) * ((z.1 + (x - 1) * z.2) +
        layer g i (h i - before g (-x) h i)) = _
      rw [← ih.1]
      dsimp only [u, z, x]
      ring

/-- Row multiplication by the reduced kernel, including its diagonal -1. -/
def reduced (g : Grading P) (h : ℕ → V P) (i : ℕ) : V P :=
  (history g h i).2 - h i

theorem reduced_spec (g : Grading P) (h : ℕ → V P) (i : ℕ) :
    (scalar P X - 1) * reduced g h i =
      revKernel g h i - scalar P X * h i := by
  obtain ⟨hb, hc⟩ := history_spec g h i
  change (scalar P X - 1) * ((history g h i).2 - h i) =
    (h i - before g (-(scalar P X)) h i +
      prior g (-1) (unZeta g (-(scalar P X)) h) i) - scalar P X * h i
  rw [← hb, hc]
  ring

/-- The bottom row of the convolution identity (on valid endpoints). -/
def seed (P : Type u) : ℕ → V P
  | 0 => 1
  | _ + 1 => 0

private def dualState (g : Grading P) : ℕ → V P × V P
  | 0 => (0, 0)
  | i + 1 =>
    let z := dualState g i
    advance g i z (seed P i + z.2)

def dualRow (g : Grading P) (i : ℕ) : V P :=
  seed P i + (dualState g i).2

def dualChow (g : Grading P) : Polynomial ℤ :=
  dualRow g (g.rk ⊤) ⊤

/-- CFH Definitions 2.4 and 3.1: the row is the negative convolution
    inverse of the reduced signed reverse characteristic kernel. -/
theorem dualRow_inverse (g : Grading P) (i : ℕ) :
    reduced g (dualRow g) i = -seed P i := by
  have hs (j : ℕ) : history g (dualRow g) j = dualState g j := by
    induction j with
    | zero => rfl
    | succ k ih =>
      change advance g k (history g (dualRow g) k) (dualRow g k) = _
      rw [ih]
      rfl
  rw [reduced, hs, dualRow]
  abel

theorem dualRow_unique (g : Grading P) (h : ℕ → V P)
    (hh : ∀ i, reduced g h i = -seed P i) : h = dualRow g := by
  have he (i : ℕ) : h i = seed P i + (history g h i).2 := by
    have e := hh i
    unfold reduced at e
    linear_combination -e
  have hs (i : ℕ) : history g h i = dualState g i := by
    induction i with
    | zero => rfl
    | succ j ih =>
      change advance g j (history g h j) (h j) = _
      rw [he j, ih]
      rfl
  funext i
  simpa only [dualRow, hs i] using he i

theorem dualChow_rank_zero (g : Grading P) (hr : g.rk ⊤ = 0) :
    dualChow g = 1 := by
  simp [dualChow, hr, dualRow, dualState, seed]

/- A tiling by b and ab encodes a stable set S of omitted ranks: omit the
   first position of every ab. Conversely each omitted rank must pair with
   its successor. Thus the last rank is never omitted. The arguments of w
   are the complement of S, the number of singletons, and |S|. -/
def tileSum {A : Type*} [AddCommMonoid A] :
    ℕ → (List ℕ → ℕ → ℕ → A) → A
  | 0, w => w [] 0 0
  | 1, w => w [1] 1 0
  | n + 2, w =>
    tileSum (n + 1) (fun s m d => w ((n + 2) :: s) (m + 1) d) +
    tileSum n (fun s m d => w ((n + 2) :: s) m (d + 1))

private theorem tileSum_map {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    (φ : A →+ B) : ∀ (n : ℕ) (w : List ℕ → ℕ → ℕ → A),
    tileSum n (fun s m d => φ (w s m d)) = φ (tileSum n w)
  | 0, _ => rfl
  | 1, _ => rfl
  | n + 2, w => by
    simp only [tileSum, map_add]
    exact congrArg₂ (· + ·)
      (tileSum_map φ (n + 1) (fun s m d => w ((n + 2) :: s) (m + 1) d))
      (tileSum_map φ n (fun s m d => w ((n + 2) :: s) m (d + 1)))

private def mark (g : Grading P) (i : ℕ) : V P →+ V P :=
  layerHom g i - AddMonoidHom.id (V P)

private theorem mark_scalar (g : Grading P) (i : ℕ) (a : Polynomial ℤ)
    (v : V P) : mark g i (scalar P a * v) = scalar P a * mark g i v := by
  funext t
  change (∑ p ∈ fiber g i t, a * v p) - a * v t =
    a * ((∑ p ∈ fiber g i t, v p) - v t)
  rw [mul_sub, Finset.mul_sum]

private def betaP (g : Grading P) (s : List ℕ) : V P :=
  fun t => C (flagH g s t)

private theorem betaP_cons (g : Grading P) (i : ℕ) (s : List ℕ) :
    betaP g (i :: s) = mark g i (betaP g s) := by
  funext t
  change C (flagH g (i :: s) t) =
    (∑ p ∈ fiber g i t, C (flagH g s p)) - C (flagH g s t)
  rw [flagH_cons]
  simp [layer]

private def term (g : Grading P) (s : List ℕ) (m d : ℕ) : V P :=
  scalar P ((1 + X) ^ m * X ^ d) * betaP g s

private def terms (g : Grading P) (n : ℕ) : V P := tileSum n (term g)

private def scaleMap (P : Type u) (a : Polynomial ℤ) : V P →+ V P where
  toFun v := scalar P a * v
  map_zero' := mul_zero _
  map_add' := fun _ _ => mul_add _ _ _

private def stepMap (g : Grading P) (i : ℕ) (a : Polynomial ℤ) : V P →+ V P :=
  (mark g i).comp (scaleMap P a)

private theorem term_single (g : Grading P) (i : ℕ) (s : List ℕ) (m d : ℕ) :
    term g (i :: s) (m + 1) d = stepMap g i (1 + X) (term g s m d) := by
  change scalar P _ * betaP g (i :: s) =
    mark g i (scalar P (1 + X) * (scalar P _ * betaP g s))
  rw [mark_scalar, mark_scalar, betaP_cons]
  funext t
  simp only [Pi.mul_apply, scalar, pow_succ]
  ring

private theorem term_double (g : Grading P) (i : ℕ) (s : List ℕ) (m d : ℕ) :
    term g (i :: s) m (d + 1) = stepMap g i X (term g s m d) := by
  change scalar P _ * betaP g (i :: s) =
    mark g i (scalar P X * (scalar P _ * betaP g s))
  rw [mark_scalar, mark_scalar, betaP_cons]
  funext t
  simp only [Pi.mul_apply, scalar, pow_succ]
  ring

private theorem terms_zero (g : Grading P) : terms g 0 = 1 := by
  funext t
  simp [terms, tileSum, term, scalar, betaP, flagH, ie, flagCount]

private theorem terms_two (g : Grading P) (n : ℕ) :
    terms g (n + 2) =
      stepMap g (n + 2) (1 + X) (terms g (n + 1)) +
      stepMap g (n + 2) X (terms g n) := by
  unfold terms
  rw [← tileSum_map (stepMap g (n + 2) (1 + X)) (n + 1) (term g),
      ← tileSum_map (stepMap g (n + 2) X) n (term g)]
  simp only [tileSum, term_single, term_double]

private def prev (g : Grading P) : ℕ → V P
  | 0 => 0
  | n + 1 => terms g n

private theorem terms_next (g : Grading P) (n : ℕ) :
    terms g (n + 1) = mark g (n + 1)
      ((1 + scalar P X) * terms g n + scalar P X * prev g n) := by
  cases n with
  | zero =>
    simp only [prev, mul_zero, add_zero]
    exact term_single g 1 [] 0 0
  | succ n =>
    rw [map_add]
    exact terms_two g n

private theorem state_one (g : Grading P) :
    dualState g 1 = (-(scalar P X), 1) := by
  have hL : layer g 0 (1 : V P) = 1 := by
    funext t
    simp [layer, fiber_zero]
  simp [dualState, advance, seed, hL]

/-- The incidence inversion and the stable-set sum have the same two
    registers after each internal rank. -/
private theorem state_formula (g : Grading P) (n : ℕ) :
    dualState g (n + 1) =
      (-(scalar P X) * (terms g n + prev g n), terms g n) := by
  induction n with
  | zero =>
    simpa only [prev, terms_zero, add_zero, mul_one] using state_one g
  | succ n ih =>
    let p := terms g n
    let q := prev g n
    let x := scalar P X
    let L : V P → V P := layer g (n + 1)
    let v := (1 + x) * p + x * q
    have hv : p - (-x * (p + q)) = v := by dsimp only [v]; ring
    have hp : terms g (n + 1) = L v - v := terms_next g n
    change advance g (n + 1) (dualState g (n + 1))
      (seed P (n + 1) + (dualState g (n + 1)).2) = _
    rw [ih]
    change (-x * (-x * (p + q) + L (0 + p - (-x * (p + q)))),
      (-x * (p + q) + L (0 + p - (-x * (p + q)))) - p) =
      (-x * (terms g (n + 1) + p), terms g (n + 1))
    simp only [zero_add, hv, hp]
    apply Prod.ext <;> dsimp only [v] <;> ring

private def atPoint (t : P) : V P →+ Polynomial ℤ where
  toFun f := f t
  map_zero' := rfl
  map_add' := fun _ _ => rfl

/-- CFH 4.9, with stable subsets enumerated by their unique tilings.
    Here n = r-1, d = |S|, m = n-2d and s lists [n] \ S. -/
theorem dualChow_from_flags (g : Grading P) {n : ℕ} (hr : g.rk ⊤ = n + 1) :
    dualChow g =
      tileSum n (fun s m d => (1 + X) ^ m * X ^ d * C (flagH g s ⊤)) := by
  change dualChow g = tileSum n (fun s m d => atPoint (⊤ : P) (term g s m d))
  rw [tileSum_map]
  change dualRow g (g.rk ⊤) ⊤ = terms g n ⊤
  simp only [hr, dualRow, seed, state_formula, zero_add]

def gamma4 (a b c : ℤ) : Polynomial ℤ :=
  C a * (1 + X) ^ 4 + C b * X * (1 + X) ^ 2 + C c * X ^ 2

theorem rankFive (g : Grading P) (hr : g.rk ⊤ = 5) :
    dualChow g = gamma4
      (flagH g [4, 3, 2, 1] ⊤)
      (flagH g [4, 3, 2] ⊤ + flagH g [4, 3, 1] ⊤ + flagH g [4, 2, 1] ⊤)
      (flagH g [4, 2] ⊤) := by
  rw [dualChow_from_flags g (n := 4) hr]
  norm_num [tileSum, gamma4, map_add] <;> ring

private theorem gamma4_inj {a b c a' b' c' : ℤ}
    (h : gamma4 a b c = gamma4 a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  have h0 := congrArg (Polynomial.eval (0 : ℤ)) h
  have hm := congrArg (Polynomial.eval (-1 : ℤ)) h
  have h1 := congrArg (Polynomial.eval (1 : ℤ)) h
  norm_num [gamma4] at h0 hm h1
  omega

theorem rankFive_gamma (g : Grading P) (hr : g.rk ⊤ = 5) (a b c : ℤ) :
    dualChow g = gamma4 a b c ↔
      a = flagH g [4, 3, 2, 1] ⊤ ∧
      b = flagH g [4, 3, 2] ⊤ + flagH g [4, 3, 1] ⊤ + flagH g [4, 2, 1] ⊤ ∧
      c = flagH g [4, 2] ⊤ := by
  rw [rankFive g hr]
  constructor
  · intro h
    exact gamma4_inj h.symm
  · rintro ⟨ha, hb, hc⟩
    rw [ha, hb, hc]

end DualChow

#print axioms DualChow.flagH_cons
#print axioms DualChow.prior_eq_sum
#print axioms DualChow.zeta_inverse
#print axioms DualChow.reduced_spec
#print axioms DualChow.dualRow_inverse
#print axioms DualChow.dualRow_unique
#print axioms DualChow.dualChow_rank_zero
#print axioms DualChow.dualChow_from_flags
#print axioms DualChow.rankFive
#print axioms DualChow.rankFive_gamma
```

The file derives the stable-set flag expansion from incidence inversion for finite bounded graded posets and identifies all three rank-five gamma coefficients; I could not run `lake env lean` here.

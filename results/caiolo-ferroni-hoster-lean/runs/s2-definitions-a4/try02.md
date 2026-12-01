```lean
import Mathlib

noncomputable section

open Polynomial
open scoped BigOperators

namespace CFHFlags

structure Grading (P : Type*) [PartialOrder P] [BoundedOrder P] where
  rk : P → ℕ
  bot_rank : rk ⊥ = 0
  strict : StrictMono rk
  cover_rank : ∀ {s t : P}, CovBy s t → rk t = rk s + 1

section Flags

variable {P : Type*} [Fintype P] [PartialOrder P] [BoundedOrder P]

def fiber (g : Grading P) (i : ℕ) (t : P) : Finset P := by
  classical
  exact Finset.univ.filter (fun w => g.rk w = i ∧ w ≤ t)

def layer {A : Type*} [AddCommMonoid A] (g : Grading P)
    (i : ℕ) (v : P → A) (t : P) : A :=
  ∑ w ∈ fiber g i t, v w

def layerHom {A : Type*} [AddCommMonoid A] (g : Grading P)
    (i : ℕ) : (P → A) →+ (P → A) where
  toFun := layer g i
  map_zero' := by funext t; simp [layer]
  map_add' := by
    intro f h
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
    by_contra hn
    have hl : (⊥ : P) < w := lt_of_le_of_ne bot_le (Ne.symm hn)
    exact (ne_of_lt (g.strict hl)) (g.bot_rank.trans hw.symm)
  · rintro rfl
    exact ⟨g.bot_rank, bot_le⟩

/-- Selected ranks are listed in decreasing order. Choosing the largest
selected element first counts flags below `t`; the empty flag occurs once.
For distinct decreasing ranks, consecutive choices are necessarily strict. -/
def flagCount (g : Grading P) : List ℕ → P → ℕ
  | [], _ => 1
  | j :: s, t => layer g j (flagCount g s) t

/-- Inclusion-exclusion over all sublists: keeping a rank has sign `+`,
and omitting it has sign `-`. -/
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
  have hf : (fun t => f (j :: t)) = (fun t => L (f t)) := by
    funext t p
    simp [f, L, flagCount, layerHom, layer]
  change ie s (fun t => f (j :: t)) - ie s f = L (ie s f) - ie s f
  rw [hf, ie_map L s f]

end Flags

/- These row operations are proved over an abstract ring. In the poset
application A is the ring of polynomial-valued functions on endpoints,
and L i sums over the rank-i elements below the endpoint. -/
section Rows

variable {A : Type*} [CommRing A]

def prefixPart (L : ℕ → A →+ A) (a : A) (f : ℕ → A) : ℕ → A
  | 0 => 0
  | i + 1 => a * (prefixPart L a f i + L i (f i))

theorem prefixPart_sum (L : ℕ → A →+ A) (a : A) (f : ℕ → A) (n : ℕ) :
    prefixPart L a f n =
      ∑ i ∈ Finset.range n, a ^ (n - i) * L i (f i) := by
  induction n with
  | zero => simp [prefixPart]
  | succ n ih =>
    rw [prefixPart, ih, mul_add, Finset.mul_sum, Finset.sum_range_succ]
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [show n + 1 - i = (n - i) + 1 by omega, pow_succ] <;> ring
    · simp

/-- Right convolution with the zeta function weighted by `a` to the
interval rank. The separate diagonal term has weight one. -/
def zeta (L : ℕ → A →+ A) (a : A) (f : ℕ → A) (i : ℕ) : A :=
  f i + prefixPart L a f i

private def advance (a : A) (l : A →+ A) (z : A × A) (b : A) : A × A :=
  let u := z.1 + l (b - z.1)
  (a * u, u - z.2)

private def scan (L : ℕ → A →+ A) (a : A) (h : ℕ → A) : ℕ → A × A
  | 0 => (0, 0)
  | i + 1 => advance a (L i) (scan L a h i) (h i)

def unZeta (L : ℕ → A →+ A) (a : A) (h : ℕ → A) (i : ℕ) : A :=
  h i - (scan L a h i).1

private theorem prefix_unZeta (L : ℕ → A →+ A) (a : A) (h : ℕ → A) (n : ℕ) :
    prefixPart L a (unZeta L a h) n = (scan L a h n).1 := by
  induction n with
  | zero => rfl
  | succ i ih =>
    change a * (prefixPart L a (unZeta L a h) i + L i (unZeta L a h i)) =
      a * ((scan L a h i).1 + L i (h i - (scan L a h i).1))
    rw [ih] <;> rfl

theorem zeta_inverse (L : ℕ → A →+ A) (a : A) (h : ℕ → A) :
    zeta L a (unZeta L a h) = h ∧ unZeta L a (zeta L a h) = h := by
  constructor
  · funext i
    change h i - (scan L a h i).1 + prefixPart L a (unZeta L a h) i = h i
    simp [prefix_unZeta]
  · have hs (i : ℕ) : (scan L a (zeta L a h) i).1 = prefixPart L a h i := by
      induction i with
      | zero => rfl
      | succ j ih =>
        change a * ((scan L a (zeta L a h) j).1 +
            L j ((h j + prefixPart L a h j) - (scan L a (zeta L a h) j).1)) =
          a * (prefixPart L a h j + L j (h j))
        simp [ih]
    funext i
    change (h i + prefixPart L a h i) - (scan L a (zeta L a h) i).1 = h i
    simp [hs]

/-- For χ = ζ⁻¹ ζʳᵉᵛ, its signed reverse is the convolution product
of the inverse of the `-x` weighted zeta and the `-1` weighted zeta,
in that order. -/
def signedReverse (L : ℕ → A →+ A) (x : A) (h : ℕ → A) : ℕ → A :=
  zeta L (-1) (unZeta L (-x) h)

private theorem scan_second (L : ℕ → A →+ A) (x : A) (h : ℕ → A) (n : ℕ) :
    prefixPart L (-1) (unZeta L (-x) h) n =
      (scan L (-x) h n).1 + (x - 1) * (scan L (-x) h n).2 := by
  induction n with
  | zero => simp [prefixPart, scan]
  | succ i ih =>
    let z := scan L (-x) h i
    let y := L i (h i - z.1)
    change (-1 : A) * (prefixPart L (-1) (unZeta L (-x) h) i + y) =
      -x * (z.1 + y) + (x - 1) * ((z.1 + y) - z.2)
    rw [ih]
    change (-1 : A) * ((z.1 + (x - 1) * z.2) + y) = _
    ring

/-- The second register gives the strict divided difference. Subtracting
the input row supplies the paper's diagonal entry `-1`. -/
def reduced (L : ℕ → A →+ A) (x : A) (h : ℕ → A) (i : ℕ) : A :=
  (scan L (-x) h i).2 - h i

theorem reduced_spec (L : ℕ → A →+ A) (x : A) (h : ℕ → A) (i : ℕ) :
    (x - 1) * reduced L x h i = signedReverse L x h i - x * h i := by
  change (x - 1) * ((scan L (-x) h i).2 - h i) =
    (h i - (scan L (-x) h i).1 + prefixPart L (-1) (unZeta L (-x) h) i) -
      x * h i
  rw [scan_second]
  ring

private def feedback (L : ℕ → A →+ A) (x : A) (b : ℕ → A) : ℕ → A × A
  | 0 => (0, 0)
  | i + 1 =>
    let z := feedback L x b i
    advance (-x) (L i) z (b i + z.2)

def solve (L : ℕ → A →+ A) (x : A) (b : ℕ → A) (i : ℕ) : A :=
  b i + (feedback L x b i).2

theorem solve_inverse (L : ℕ → A →+ A) (x : A) (b : ℕ → A) (i : ℕ) :
    reduced L x (solve L x b) i = -b i := by
  have hs (j : ℕ) : scan L (-x) (solve L x b) j = feedback L x b j := by
    induction j with
    | zero => rfl
    | succ k ih =>
      change advance (-x) (L k) (scan L (-x) (solve L x b) k) (solve L x b k) = _
      rw [ih] <;> rfl
  change (scan L (-x) (solve L x b) i).2 - (b i + (feedback L x b i).2) = -b i
  rw [hs]
  abel

theorem solve_unique (L : ℕ → A →+ A) (x : A) (b h : ℕ → A)
    (hh : ∀ i, reduced L x h i = -b i) : h = solve L x b := by
  have he (i : ℕ) : h i = b i + (scan L (-x) h i).2 := by
    have e := hh i
    change (scan L (-x) h i).2 - h i = -b i at e
    linear_combination -e
  have hs (i : ℕ) : scan L (-x) h i = feedback L x b i := by
    induction i with
    | zero => rfl
    | succ j ih =>
      change advance (-x) (L j) (scan L (-x) h j) (h j) = _
      rw [he j, ih] <;> rfl
  funext i
  simpa only [solve, hs i] using he i

def seed (R : Type*) [Zero R] [One R] : ℕ → R
  | 0 => 1
  | _ + 1 => 0

private def lag (T : ℕ → A) : ℕ → A
  | 0 => 0
  | n + 1 => T n

/-- A two-term recurrence suffices for identifying the negative inverse
on the bottom row. -/
private theorem solve_transfer (L : ℕ → A →+ A) (x : A) (T : ℕ → A)
    (hL : L 0 1 = 1) (h0 : T 0 = 1)
    (hn : ∀ n, let v := (1 + x) * T n + x * lag T n
               T (n + 1) = L (n + 1) v - v) (n : ℕ) :
    solve L x (seed A) (n + 1) = T n := by
  have hs (i : ℕ) : feedback L x (seed A) (i + 1) =
      (-x * (T i + lag T i), T i) := by
    induction i with
    | zero => simp [feedback, advance, seed, lag, h0, hL]
    | succ i ih =>
      let p := T i
      let q := lag T i
      let v := (1 + x) * p + x * q
      have hv : p - (-x * (p + q)) = v := by dsimp only [v]; ring
      have ht : T (i + 1) = L (i + 1) v - v := hn i
      change advance (-x) (L (i + 1)) (feedback L x (seed A) (i + 1))
        (seed A (i + 1) + (feedback L x (seed A) (i + 1)).2) = _
      rw [ih]
      change
        (-x * (-x * (p + q) + L (i + 1) ((0 + p) - (-x * (p + q)))),
          (-x * (p + q) + L (i + 1) ((0 + p) - (-x * (p + q)))) - p) =
        (-x * (T (i + 1) + p), T (i + 1))
      simp only [zero_add, hv, ht]
      apply Prod.ext <;> dsimp only [v] <;> ring
  change (0 : A) + (feedback L x (seed A) (n + 1)).2 = T n
  simp only [hs n, zero_add]

end Rows

abbrev V (P : Type*) := P → Polynomial ℤ

def scalar (P : Type*) (a : Polynomial ℤ) : V P := fun _ => a

variable {P : Type*} [Fintype P] [PartialOrder P] [BoundedOrder P]

def polyLayers (g : Grading P) (i : ℕ) : V P →+ V P := layerHom g i

def dualRow (g : Grading P) : ℕ → V P :=
  solve (polyLayers g) (scalar P X) (seed (V P))

def dualChow (g : Grading P) : Polynomial ℤ :=
  dualRow g (g.rk ⊤) ⊤

/-- CFH Definitions 2.4 and 3.1: negative inversion of the reduced
signed reverse characteristic kernel, with the bottom identity row. -/
theorem dualRow_spec (g : Grading P) (h : ℕ → V P) :
    h = dualRow g ↔
      ∀ i, reduced (polyLayers g) (scalar P X) h i = -seed (V P) i := by
  constructor
  · rintro rfl
    exact solve_inverse (polyLayers g) (scalar P X) (seed (V P))
  · exact solve_unique (polyLayers g) (scalar P X) (seed (V P)) h

theorem dualChow_rank_zero (g : Grading P) (hr : g.rk ⊤ = 0) :
    dualChow g = 1 := by
  rw [dualChow, hr]
  change (1 : Polynomial ℤ) + 0 = 1
  simp

/-- Sum over tilings of positions `1,...,n` by `b` and `ab`, peeling
from the right. The positions of `a` are precisely a stable subset S
not containing n: each such position must pair with its successor.
The arguments of `w` are the decreasing complement of S, the number
of single tiles, and the number of double tiles. -/
def tiles {A : Type*} [AddCommMonoid A] :
    ℕ → (List ℕ → ℕ → ℕ → A) → A
  | 0, w => w [] 0 0
  | 1, w => w [1] 1 0
  | n + 2, w =>
    tiles (n + 1) (fun s m d => w ((n + 2) :: s) (m + 1) d) +
    tiles n (fun s m d => w ((n + 2) :: s) m (d + 1))

private theorem tiles_map {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    (φ : A →+ B) : ∀ (n : ℕ) (w : List ℕ → ℕ → ℕ → A),
    tiles n (fun s m d => φ (w s m d)) = φ (tiles n w)
  | 0, _ => rfl
  | 1, _ => rfl
  | n + 2, w => by
    simp only [tiles, map_add]
    exact congrArg₂ (· + ·)
      (tiles_map φ (n + 1) (fun s m d => w ((n + 2) :: s) (m + 1) d))
      (tiles_map φ n (fun s m d => w ((n + 2) :: s) m (d + 1)))

private def mark (g : Grading P) (i : ℕ) : V P →+ V P :=
  polyLayers g i - AddMonoidHom.id (V P)

private theorem mark_scalar (g : Grading P) (i : ℕ) (a : Polynomial ℤ)
    (v : V P) :
    mark g i (scalar P a * v) = scalar P a * mark g i v := by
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

private def total (g : Grading P) (n : ℕ) : V P := tiles n (term g)

private def scaleMap (P : Type*) (a : Polynomial ℤ) : V P →+ V P where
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

private theorem total_zero (g : Grading P) : total g 0 = 1 := by
  funext t
  change (((1 + X : Polynomial ℤ) ^ 0 * X ^ 0) * C (1 : ℤ)) = 1
  simp

private theorem total_two (g : Grading P) (n : ℕ) :
    total g (n + 2) =
      stepMap g (n + 2) (1 + X) (total g (n + 1)) +
      stepMap g (n + 2) X (total g n) := by
  change
    tiles (n + 1) (fun s m d => term g ((n + 2) :: s) (m + 1) d) +
      tiles n (fun s m d => term g ((n + 2) :: s) m (d + 1)) = _
  simp only [term_single, term_double]
  exact congrArg₂ (· + ·)
    (tiles_map (stepMap g (n + 2) (1 + X)) (n + 1) (term g))
    (tiles_map (stepMap g (n + 2) X) n (term g))

private theorem total_next (g : Grading P) (n : ℕ) :
    total g (n + 1) = mark g (n + 1)
      ((1 + scalar P X) * total g n + scalar P X * lag (total g) n) := by
  cases n with
  | zero =>
    simp only [lag, mul_zero, add_zero]
    exact term_single g 1 [] 0 0
  | succ n =>
    rw [map_add]
    exact total_two g n

private def atPoint (t : P) : V P →+ Polynomial ℤ where
  toFun f := f t
  map_zero' := rfl
  map_add' := fun _ _ => rfl

/-- CFH Theorem 4.9 for H*: if the rank is n+1, a stable subset S
contributes β([n] \ S) times X^d (1+X)^m, with d=|S| and m=n-2d. -/
theorem dualChow_from_flags (g : Grading P) {n : ℕ} (hr : g.rk ⊤ = n + 1) :
    dualChow g =
      tiles n (fun s m d => (1 + X) ^ m * X ^ d * C (flagH g s ⊤)) := by
  have hL : polyLayers g 0 1 = 1 := by
    funext t
    change (∑ _w ∈ fiber g 0 t, (1 : Polynomial ℤ)) = 1
    simp [fiber_zero]
  have h := solve_transfer (polyLayers g) (scalar P X) (total g)
    hL (total_zero g) (fun i => total_next g i) n
  calc
    dualChow g = dualRow g (n + 1) ⊤ := by rw [dualChow, hr]
    _ = total g n ⊤ := congrFun h ⊤
    _ = _ := (tiles_map (atPoint (⊤ : P)) n (term g)).symm

def gamma4 (a b c : ℤ) : Polynomial ℤ :=
  C a * (1 + X) ^ 4 + C b * X * (1 + X) ^ 2 + C c * X ^ 2

private theorem tiles_four (b : List ℕ → ℤ) :
    tiles 4 (fun s m d => (1 + X) ^ m * X ^ d * C (b s)) =
      gamma4 (b [4, 3, 2, 1]) (b [4, 3, 2] + b [4, 3, 1] + b [4, 2, 1])
        (b [4, 2]) := by
  let f (s : List ℕ) (m d : ℕ) : Polynomial ℤ := (1 + X) ^ m * X ^ d * C (b s)
  change ((f [4, 3, 2, 1] 4 0 + f [4, 3, 2] 2 1) + f [4, 3, 1] 2 1) +
    (f [4, 2, 1] 2 1 + f [4, 2] 0 2) = _
  simp only [f, gamma4, map_add]
  ring

theorem rankFive (g : Grading P) (hr : g.rk ⊤ = 5) :
    dualChow g = gamma4
      (flagH g [4, 3, 2, 1] ⊤)
      (flagH g [4, 3, 2] ⊤ + flagH g [4, 3, 1] ⊤ + flagH g [4, 2, 1] ⊤)
      (flagH g [4, 2] ⊤) := by
  rw [dualChow_from_flags g (n := 4) hr]
  exact tiles_four (fun s => flagH g s ⊤)

private theorem gamma4_inj {a b c a' b' c' : ℤ}
    (h : gamma4 a b c = gamma4 a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  have h0 := congrArg (Polynomial.eval (0 : ℤ)) h
  have hm := congrArg (Polynomial.eval (-1 : ℤ)) h
  have h1 := congrArg (Polynomial.eval (1 : ℤ)) h
  norm_num [gamma4, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow]
    at h0 hm h1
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

end CFHFlags

#print axioms CFHFlags.flagH_cons
#print axioms CFHFlags.prefixPart_sum
#print axioms CFHFlags.zeta_inverse
#print axioms CFHFlags.reduced_spec
#print axioms CFHFlags.solve_inverse
#print axioms CFHFlags.solve_unique
#print axioms CFHFlags.dualRow_spec
#print axioms CFHFlags.dualChow_rank_zero
#print axioms CFHFlags.dualChow_from_flags
#print axioms CFHFlags.rankFive
#print axioms CFHFlags.rankFive_gamma
```

The file derives the stable-set flag expansion from reduced-kernel inversion and identifies the three rank-five gamma coefficients uniquely; compilation was not verified here.

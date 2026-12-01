```lean
import Mathlib

noncomputable section

open Polynomial

namespace DualChow

abbrev Poly := Polynomial ℤ
abbrev Row (P : Type*) := P → Poly

variable {P : Type*} [Fintype P] [PartialOrder P]

/-- A weak rank suffices; in particular one can use the rank of a graded poset. -/
structure WeakRank (P : Type*) [PartialOrder P] [BoundedOrder P] where
  rank : P → ℕ
  rank_bot : rank ⊥ = 0
  strictMono : StrictMono rank

def slice (r : P → ℕ) (n : ℕ) (t : P) : Finset P := by
  classical
  exact Finset.univ.filter (fun p => r p = n ∧ p ≤ t)

def layer (r : P → ℕ) (K : Type*) [CommRing K] (n : ℕ) :
    (P → K) →ₗ[K] (P → K) where
  toFun f t := ∑ p ∈ slice r n t, f p
  map_add' := by
    intro f g
    funext t
    simp [Finset.sum_add_distrib]
  map_smul' := by
    intro a f
    funext t
    simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

private theorem layer_congr (r : P → ℕ) (K : Type*) [CommRing K]
    (n : ℕ) {f g : P → K} (h : ∀ p, r p = n → f p = g p) :
    layer r K n f = layer r K n g := by
  classical
  funext t
  apply Finset.sum_congr rfl
  intro p hp
  exact h p (Finset.mem_filter.mp (show p ∈ Finset.univ.filter
    (fun q : P => r q = n ∧ q ≤ t) from hp)).2.1

/- A triangular row operation is invertible: in layer n its offset is
   already known before the input at layer n is read. -/

variable {S : Type*}

private def scan (r : P → ℕ) (step : ℕ → S → Row P → S)
    (s : S) (b : Row P) : ℕ → S
  | 0 => s
  | n + 1 => step n (scan r step s b n) (layer r Poly n b)

private def emit (r : P → ℕ) (out : S → Row P) (v : ℕ → S) : Row P :=
  fun t => out (v (r t)) t

private theorem layer_emit (r : P → ℕ) (out : S → Row P) (v : ℕ → S) (n : ℕ) :
    layer r Poly n (emit r out v) = layer r Poly n (out (v n)) := by
  apply layer_congr
  intro p hp
  simp [emit, hp]

private def undoStep (r : P → ℕ) (step : ℕ → S → Row P → S)
    (out : S → Row P) (n : ℕ) (s : S) (u : Row P) : S :=
  step n s (u - layer r Poly n (out s))

private theorem scan_undo (r : P → ℕ) (step : ℕ → S → Row P → S)
    (out : S → Row P) (s : S) (b : Row P) :
    scan r (undoStep r step out) s (b + emit r out (scan r step s b)) =
      scan r step s b := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => simp [scan, undoStep, ih, layer_emit]

private theorem scan_redo (r : P → ℕ) (step : ℕ → S → Row P → S)
    (out : S → Row P) (s : S) (h : Row P) :
    scan r step s (h - emit r out (scan r (undoStep r step out) s h)) =
      scan r (undoStep r step out) s h := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => simp only [scan, ih, map_sub, layer_emit, undoStep]

private def sweep (r : P → ℕ) (step : ℕ → S → Row P → S)
    (out : S → Row P) (s : S) : Row P ≃ Row P where
  toFun b := b + emit r out (scan r step s b)
  invFun h := h - emit r out (scan r (undoStep r step out) s h)
  left_inv b := by simp [scan_undo]
  right_inv h := by simp [scan_redo]

/-- Right convolution by the weighted zeta function with entries
`a ^ (r t - r p)` on comparable pairs. Its inverse is weighted Möbius inversion. -/
def weightedZeta (r : P → ℕ) (a : Poly) : Row P ≃ Row P :=
  sweep r (fun _ s u => a • (s + u)) id 0

private def history (r : P → ℕ) (a : Poly) (f : Row P) : ℕ → Row P :=
  scan r (fun _ s u => a • (s + u)) 0 f

open Classical in
private theorem history_sum (r : P → ℕ) (a : Poly) (f : Row P) (t : P) (n : ℕ) :
    history r a f n t =
      ∑ p : P, if r p < n ∧ p ≤ t then a ^ (n - r p) * f p else 0 := by
  classical
  induction n with
  | zero => simp [history, scan]
  | succ n ih =>
    change a * (history r a f n t + ∑ p ∈ slice r n t, f p) = _
    rw [ih, slice, Finset.sum_filter, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : r p < n
    · have hs : n + 1 - r p = (n - r p) + 1 := by omega
      have hn : r p ≠ n := by omega
      by_cases ht : p ≤ t <;>
        simp [hp, hn, ht, Nat.lt_succ_of_lt hp, hs, pow_succ] <;> ring
    · by_cases he : r p = n
      · by_cases ht : p ≤ t <;> simp [he, ht]
      · have hn : ¬ r p < n + 1 := by omega
        simp [hp, he, hn]

open Classical in
theorem weightedZeta_apply (r : P → ℕ) (a : Poly) (f : Row P) (t : P) :
    weightedZeta r a f t = f t +
      ∑ p : P, if r p < r t ∧ p ≤ t then a ^ (r t - r p) * f p else 0 := by
  change f t + history r a f (r t) t = _
  rw [history_sum]

/-- Since `χ = ζ⁻¹ ζʳᵉᵛ`, right multiplication by `(χʳᵉᵛ)ˢᵍⁿ`
first undoes `ζ(-X)` and then applies `ζ(-1)`. -/
def dualKernel (r : P → ℕ) (h : Row P) : Row P :=
  weightedZeta r (-1) ((weightedZeta r (-X)).symm h)

private def exactQuot (p : Poly) : Poly :=
  Function.invFun (fun q : Poly => (1 - X) * q) p

private theorem exactQuot_mul (q : Poly) : exactQuot ((1 - X) * q) = q := by
  have hn : (1 - X : Poly) ≠ 0 := by
    intro h
    have he := congrArg (fun p : Poly => p.eval 0) h
    simpa using he
  exact Function.leftInverse_invFun
    (show Function.Injective (fun p : Poly => (1 - X) * p) from
      fun _ _ h => mul_left_cancel₀ hn h) q

/-- Right multiplication by the negative reduced kernel. Its diagonal is `1`;
off the diagonal its entries are the kernel entries divided by `1-X`. -/
def negReduced (r : P → ℕ) (h : Row P) : Row P :=
  fun t => exactQuot (dualKernel r h t - X * h t)

def bottomRow (P : Type*) [PartialOrder P] [BoundedOrder P] : Row P := by
  classical
  exact fun p => if p = ⊥ then 1 else 0

/-- The bottom-to-top entry of the inverse of the negative reduced kernel,
i.e. CFH Definitions 2.4 and 3.1 for the characteristic kernel. -/
def dualChow [BoundedOrder P] (r : P → ℕ) : Poly :=
  Function.invFun (negReduced r) (bottomRow P) ⊤

/- Invert the reduced kernel, keeping two rows of partial results.
   The two identities in `histories` independently track the two zeta
   convolutions in the definition of the kernel. -/

private def pairStep (r : P → ℕ) (n : ℕ) (s : Row P × Row P) (u : Row P) :
    Row P × Row P :=
  let v := u + layer r Poly n s.2 - s.2
  (v, (1 + X : Poly) • v + (X : Poly) • s.1)

private def states (r : P → ℕ) (b : Row P) : ℕ → Row P × Row P :=
  scan r (pairStep r) (0, 0) b

private def transfer (r : P → ℕ) : Row P ≃ Row P :=
  sweep r (pairStep r) Prod.fst (0, 0)

private def auxRow (r : P → ℕ) (b : Row P) : Row P :=
  b + emit r Prod.snd (states r b)

private theorem histories (r : P → ℕ) (b : Row P) (n : ℕ) :
    history r (-X) (auxRow r b) n = (states r b n).1 - (states r b n).2 ∧
    history r (-1) (auxRow r b) n =
      (X : Poly) • (states r b n).1 - (states r b n).2 := by
  induction n with
  | zero => simp [history, states, scan]
  | succ n ih =>
    have hl : layer r Poly n (auxRow r b) =
        layer r Poly n b + layer r Poly n (states r b n).2 := by
      simp [auxRow, layer_emit]
    change (-X : Poly) • (history r (-X) (auxRow r b) n +
        layer r Poly n (auxRow r b)) = _ ∧
      (-1 : Poly) • (history r (-1) (auxRow r b) n +
        layer r Poly n (auxRow r b)) = _
    rw [ih.1, ih.2, hl]
    constructor <;> funext t <;>
      simp only [states, scan, pairStep, Pi.smul_apply, smul_eq_mul,
        Pi.add_apply, Pi.sub_apply] <;> ring

private theorem kernel_transfer (r : P → ℕ) (b : Row P) :
    dualKernel r (transfer r b) =
      (X : Poly) • transfer r b + (1 - X : Poly) • b := by
  have hv : weightedZeta r (-X) (auxRow r b) = transfer r b := by
    funext t
    change auxRow r b t + history r (-X) (auxRow r b) (r t) t =
      b t + (states r b (r t)).1 t
    rw [(histories r b (r t)).1]
    change (b t + (states r b (r t)).2 t) +
      ((states r b (r t)).1 t - (states r b (r t)).2 t) = _
    ring
  have hi := (weightedZeta r (-X)).symm_apply_apply (auxRow r b)
  rw [hv] at hi
  unfold dualKernel
  rw [hi]
  funext t
  change auxRow r b t + history r (-1) (auxRow r b) (r t) t =
    X * (b t + (states r b (r t)).1 t) + (1 - X) * b t
  rw [(histories r b (r t)).2]
  change (b t + (states r b (r t)).2 t) +
    (X * (states r b (r t)).1 t - (states r b (r t)).2 t) = _
  ring

private theorem reduced_transfer (r : P → ℕ) (b : Row P) :
    negReduced r (transfer r b) = b := by
  funext t
  have h : dualKernel r (transfer r b) t - X * transfer r b t =
      (1 - X) * b t := by
    rw [kernel_transfer]
    change X * transfer r b t + (1 - X) * b t - X * transfer r b t = _
    ring
  change exactQuot _ = _
  rw [h, exactQuot_mul]

theorem negReduced_exact (r : P → ℕ) (h : Row P) (t : P) :
    (1 - X) * negReduced r h t = dualKernel r h t - X * h t := by
  obtain ⟨b, rfl⟩ := (transfer r).surjective h
  rw [reduced_transfer, kernel_transfer]
  change _ = X * transfer r b t + (1 - X) * b t - X * transfer r b t
  ring

theorem negReduced_bijective (r : P → ℕ) : Function.Bijective (negReduced r) := by
  have h : negReduced r = ⇑(transfer r).symm := by
    funext f
    obtain ⟨b, rfl⟩ := (transfer r).surjective f
    rw [reduced_transfer, Equiv.symm_apply_apply]
  rw [h]
  exact (transfer r).symm.bijective

private theorem dualChow_transfer [BoundedOrder P] (r : P → ℕ) :
    dualChow r = transfer r (bottomRow P) ⊤ := by
  have h := Function.leftInverse_invFun (negReduced_bijective r).1
    (transfer r (bottomRow P))
  rw [reduced_transfer] at h
  exact congrFun h ⊤

/- Rank masks are read from high to low. Selecting rank n chooses the
   largest remaining element; the endpoint for the remaining flag is
   that element. In the whole-poset formula n starts at rank(top)-1. -/

def flagCounts (r : P → ℕ) : List Bool → ℕ → P → ℤ
  | [], _ => 1
  | false :: w, n => flagCounts r w (n - 1)
  | true :: w, n => layer r ℤ n (flagCounts r w (n - 1))

def mask (T : Finset ℕ) : ℕ → List Bool
  | 0 => []
  | n + 1 => decide (n + 1 ∈ T) :: mask T n

def flagCount [BoundedOrder P] (r : P → ℕ) (n : ℕ) (T : Finset ℕ) : ℤ :=
  flagCounts r (mask T n) n ⊤

/-- Inclusion-exclusion over submasks: deleting a selected rank negates
its contribution; an unselected rank has only the skip branch. -/
def inclusionExclusion {A : Type*} [Sub A] : List Bool → (List Bool → A) → A
  | [], f => f []
  | false :: w, f => inclusionExclusion w (fun u => f (false :: u))
  | true :: w, f => inclusionExclusion w (fun u => f (true :: u)) -
      inclusionExclusion w (fun u => f (false :: u))

def beta (r : P → ℕ) (n : ℕ) (w : List Bool) : P → ℤ :=
  inclusionExclusion w (fun u => flagCounts r u n)

def flagH [BoundedOrder P] (r : P → ℕ) (n : ℕ) (T : Finset ℕ) : ℤ :=
  beta r n (mask T n) ⊤

private theorem ie_map {A B : Type*} [Sub A] [Sub B] (g : A → B)
    (hg : ∀ a b, g (a - b) = g a - g b) (w : List Bool) (f : List Bool → A) :
    inclusionExclusion w (fun u => g (f u)) = g (inclusionExclusion w f) := by
  induction w generalizing f with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | false => exact ih (fun u => f (false :: u))
    | true =>
      simp only [inclusionExclusion, hg]
      exact congrArg₂ (· - ·) (ih (fun u => f (true :: u)))
        (ih (fun u => f (false :: u)))

private def diffLayer (r : P → ℕ) (K : Type*) [CommRing K] (n : ℕ) :
    (P → K) →ₗ[K] (P → K) :=
  layer r K n - LinearMap.id

private theorem beta_yes (r : P → ℕ) (n : ℕ) (w : List Bool) :
    beta r (n + 1) (true :: w) = diffLayer r ℤ (n + 1) (beta r n w) := by
  exact congrArg (fun z => z - beta r n w)
    (ie_map (layer r ℤ (n + 1)) (fun a b => map_sub _ a b) w
      (fun u => flagCounts r u n))

private theorem beta_no (r : P → ℕ) (n : ℕ) (w : List Bool) :
    beta r (n + 1) (false :: w) = beta r n w := rfl

private def liftZ (f : P → ℤ) : Row P := fun t => C (f t)

private theorem lift_diff (r : P → ℕ) (n : ℕ) (f : P → ℤ) :
    liftZ (diffLayer r ℤ n f) = diffLayer r Poly n (liftZ f) := by
  funext t
  change C ((∑ p ∈ slice r n t, f p) - f t) =
    (∑ p ∈ slice r n t, C (f p)) - C (f t)
  simp

/- A tiling is the stable-set indexing of CFH 4.9: a monomer is b and
   a domino is ab, so its lower position lies in the omitted set.
   Pairing every omitted position with its successor is the inverse
   encoding. In particular the highest position cannot be omitted. -/

def tilings : ℕ → List (List Bool)
  | 0 => [[]]
  | 1 => [[false]]
  | n + 2 => (tilings (n + 1)).map (fun w => false :: w) ++
      (tilings n).map (fun w => true :: w)

def selected : List Bool → List Bool
  | [] => []
  | false :: v => true :: selected v
  | true :: v => true :: false :: selected v

def number (b : Bool) : List Bool → ℕ
  | [] => 0
  | c :: v => if b = c then number b v + 1 else number b v

def weight (v : List Bool) : Poly :=
  X ^ number true v * (1 + X) ^ number false v

private theorem weight_one (v : List Bool) :
    weight (false :: v) = (1 + X) * weight v := by
  simp [weight, number, pow_succ] <;> ring

private theorem weight_two (v : List Bool) :
    weight (true :: v) = X * weight v := by
  simp [weight, number, pow_succ] <;> ring

private def term (r : P → ℕ) (n : ℕ) (v : List Bool) : Row P :=
  weight v • liftZ (beta r n (selected v))

private def extendRow (r : P → ℕ) (n : ℕ) (a : Poly) :
    Row P →ₗ[Poly] Row P :=
  a • diffLayer r Poly n

private theorem term_one (r : P → ℕ) (n : ℕ) (v : List Bool) :
    term r (n + 1) (false :: v) = extendRow r (n + 1) (1 + X) (term r n v) := by
  change weight (false :: v) • liftZ (beta r (n + 1) (true :: selected v)) =
    (1 + X : Poly) • diffLayer r Poly (n + 1) (weight v • liftZ (beta r n (selected v)))
  rw [beta_yes, lift_diff, map_smul, smul_smul, weight_one]

private theorem term_two (r : P → ℕ) (n : ℕ) (v : List Bool) :
    term r (n + 2) (true :: v) = extendRow r (n + 2) X (term r n v) := by
  change weight (true :: v) • liftZ (beta r (n + 2) (true :: false :: selected v)) =
    (X : Poly) • diffLayer r Poly (n + 2) (weight v • liftZ (beta r n (selected v)))
  rw [beta_yes, beta_no, lift_diff, map_smul, smul_smul, weight_two]

private theorem term_nil (r : P → ℕ) (n : ℕ) : term r n [] = 1 := by
  funext t
  change (X ^ 0 * (1 + X) ^ 0 : Poly) * C (1 : ℤ) = 1
  simp

private def gammaRow (r : P → ℕ) (n : ℕ) : Row P :=
  ((tilings n).map (term r n)).sum

private theorem sum_linear {A : Type*} (L : Row P →ₗ[Poly] Row P)
    (f : A → Row P) (l : List A) :
    (l.map (fun u => L (f u))).sum = L ((l.map f).sum) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

private theorem gamma_zero (r : P → ℕ) : gammaRow r 0 = 1 := by
  simp [gammaRow, tilings, term_nil]

private theorem gamma_one (r : P → ℕ) :
    gammaRow r 1 = extendRow r 1 (1 + X) 1 := by
  simp only [gammaRow, tilings, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero]
  exact (term_one r 0 []).trans (congrArg _ (term_nil r 0))

private theorem gamma_step (r : P → ℕ) (n : ℕ) :
    gammaRow r (n + 2) =
      extendRow r (n + 2) (1 + X) (gammaRow r (n + 1)) +
      extendRow r (n + 2) X (gammaRow r n) := by
  simp only [gammaRow, tilings, List.map_append, List.sum_append, List.map_map,
    Function.comp_def, term_one, term_two, sum_linear]

variable [BoundedOrder P]

private theorem layer_bottom_zero (r : P → ℕ) (h : r ⊥ = 0) :
    layer r Poly 0 (bottomRow P) = 1 := by
  classical
  funext t
  change (∑ p ∈ slice r 0 t, if p = ⊥ then (1 : Poly) else 0) = 1
  simp [slice, h, Finset.sum_ite_eq']

private theorem layer_bottom_succ (r : P → ℕ) (h : r ⊥ = 0) (n : ℕ) :
    layer r Poly (n + 1) (bottomRow P) = 0 := by
  classical
  funext t
  change (∑ p ∈ slice r (n + 1) t, if p = ⊥ then (1 : Poly) else 0) = 0
  simp [slice, h, Finset.sum_ite_eq']

private theorem first_state (r : P → ℕ) (h : r ⊥ = 0) :
    states r (bottomRow P) 1 = ((1 : Row P), (1 + X : Poly) • (1 : Row P)) := by
  simp [states, scan, pairStep, layer_bottom_zero r h]

private theorem state_a (r : P → ℕ) (h : r ⊥ = 0) (n : ℕ) :
    (states r (bottomRow P) (n + 2)).1 =
      diffLayer r Poly (n + 1) (states r (bottomRow P) (n + 1)).2 := by
  change layer r Poly (n + 1) (bottomRow P) +
    layer r Poly (n + 1) (states r (bottomRow P) (n + 1)).2 -
    (states r (bottomRow P) (n + 1)).2 = _
  rw [layer_bottom_succ r h n, zero_add]
  rfl

private theorem state_b (r : P → ℕ) (b : Row P) (n : ℕ) :
    (states r b (n + 1)).2 = (1 + X : Poly) • (states r b (n + 1)).1 +
      (X : Poly) • (states r b n).1 := rfl

private theorem state_gamma (r : P → ℕ) (h : r ⊥ = 0) :
    (n : ℕ) → (states r (bottomRow P) (n + 1)).1 = gammaRow r n
  | 0 => by rw [first_state r h, gamma_zero]
  | 1 => by
    rw [state_a r h 0, first_state r h, gamma_one]
    change diffLayer r Poly 1 ((1 + X : Poly) • (1 : Row P)) =
      (1 + X : Poly) • diffLayer r Poly 1 1
    exact map_smul _ _ _
  | n + 2 => by
    rw [state_a r h (n + 1), state_b r (bottomRow P) (n + 1),
      state_gamma r h (n + 1), state_gamma r h n, gamma_step]
    simp [extendRow, map_add, map_smul]

private theorem gamma_eval (r : P → ℕ) (n : ℕ) (t : P) :
    gammaRow r n t =
      ((tilings n).map (fun v => weight v * C (beta r n (selected v) t))).sum := by
  unfold gammaRow
  generalize tilings n = l
  induction l with
  | nil => rfl
  | cons v l ih =>
    simp only [List.map_cons, List.sum_cons, Pi.add_apply, ih]
    rfl

theorem dualChow_rank_zero (g : WeakRank P) (hr : g.rank ⊤ = 0) :
    dualChow g.rank = 1 := by
  classical
  have e : (⊥ : P) = ⊤ := by
    by_contra hn
    have h := g.strictMono (lt_of_le_of_ne bot_le hn)
    rw [g.rank_bot, hr] at h
    exact (lt_irrefl _ h)
  rw [dualChow_transfer]
  change bottomRow P ⊤ + (states g.rank (bottomRow P) (g.rank ⊤)).1 ⊤ = 1
  rw [hr]
  simp [bottomRow, e.symm, states, scan]

/-- CFH 4.9 in the equivalent monomer/domino indexing. The exponent of
`X` counts omitted ranks; each domino consumes two rank positions. -/
theorem dualChow_flags (g : WeakRank P) {n : ℕ} (hr : g.rank ⊤ = n + 1) :
    dualChow g.rank =
      ((tilings n).map (fun v => weight v * C (beta g.rank n (selected v) ⊤))).sum := by
  classical
  have ht : (⊤ : P) ≠ ⊥ := by
    intro e
    have he := congrArg g.rank e
    rw [hr, g.rank_bot] at he
    omega
  rw [dualChow_transfer]
  change bottomRow P ⊤ + (states g.rank (bottomRow P) (g.rank ⊤)).1 ⊤ = _
  rw [hr, state_gamma g.rank g.rank_bot, gamma_eval]
  simp [bottomRow, ht]

theorem dualChow_rank_five (g : WeakRank P) (hr : g.rank ⊤ = 5) :
    let B := flagH g.rank 4
    dualChow g.rank =
      C (B {1, 2, 3, 4}) * (1 + X) ^ 4 +
      C (B {2, 3, 4} + B {1, 3, 4} + B {1, 2, 4}) * X * (1 + X) ^ 2 +
      C (B {2, 4}) * X ^ 2 := by
  let B := flagH g.rank 4
  have enumeration : tilings 4 =
      [[false, false, false, false], [false, false, true], [false, true, false],
       [true, false, false], [true, true]] := rfl
  rw [dualChow_flags g (n := 4) hr, enumeration]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  change X ^ 0 * (1 + X) ^ 4 * C (B {1, 2, 3, 4}) +
    (X ^ 1 * (1 + X) ^ 2 * C (B {2, 3, 4}) +
    (X ^ 1 * (1 + X) ^ 2 * C (B {1, 3, 4}) +
    (X ^ 1 * (1 + X) ^ 2 * C (B {1, 2, 4}) +
     X ^ 2 * (1 + X) ^ 0 * C (B {2, 4})))) =
    C (B {1, 2, 3, 4}) * (1 + X) ^ 4 +
    C (B {2, 3, 4} + B {1, 3, 4} + B {1, 2, 4}) * X * (1 + X) ^ 2 +
    C (B {2, 4}) * X ^ 2
  simp only [map_add]
  ring

end DualChow
end

#print axioms DualChow.weightedZeta_apply
#print axioms DualChow.negReduced_exact
#print axioms DualChow.negReduced_bijective
#print axioms DualChow.dualChow_rank_zero
#print axioms DualChow.dualChow_flags
#print axioms DualChow.dualChow_rank_five
```

The file derives the stable-set expansion from the reduced dual kernel and identifies all three rank-five gamma coefficients from flag counts; compilation was not verified here.

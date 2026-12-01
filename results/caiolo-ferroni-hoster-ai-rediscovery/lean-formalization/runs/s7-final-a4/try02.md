```lean
import Mathlib

noncomputable section

open scoped BigOperators Classical

namespace CFHBridge

abbrev Pol := Polynomial ℤ
abbrev Row (P : Type*) := P → Pol
local notation "X₀" => (Polynomial.X : Pol)

variable {P : Type*} [PartialOrder P] [Fintype P]

/-- Right convolution by the weighted zeta function with interval entries
`a ^ (r t - r p)`. The diagonal contribution is written separately. -/
def weightedZeta (r : P → ℕ) (a : Pol) (f : Row P) (t : P) : Pol :=
  f t + ∑ p : P, if p < t then a ^ (r t - r p) * f p else 0

/-- Since χ = ζ⁻¹ ζ.rev, its signed reverse acts on rows by first
undoing convolution by Z(-X), then convolving by Z(-1). -/
def signedReverseCharacteristic (r : P → ℕ) (f : Row P) : Row P :=
  weightedZeta r (-1) (Function.invFun (weightedZeta r (-X₀)) f)

/-- Right convolution by the negative reduced kernel. Including the
diagonal, `(X-1)(-κ̄) = Xδ - κ`. Exactness of the division is proved below. -/
def negativeReduced (r : P → ℕ) (f : Row P) (t : P) : Pol :=
  Function.invFun (fun q : Pol => (X₀ - 1) * q)
    (X₀ * f t - signedReverseCharacteristic r f t)

def unitRow (o : P) (t : P) : Pol := if t = o then 1 else 0

/-- The `(o,t)` entry of `(-κ̄)⁻¹ = -κ̄⁻¹`. This definition uses only
incidence convolution, inversion, and exact polynomial division. -/
def paperDualChow (r : P → ℕ) (o t : P) : Pol :=
  Function.invFun (negativeReduced r) (unitRow o) t

private def layer (r : P → ℕ) (i : ℕ) (f : Row P) (t : P) : Pol :=
  ∑ p ∈ Finset.univ.filter (fun p : P => r p = i ∧ p ≤ t), f p

private theorem layer_congr (r : P → ℕ) (i : ℕ) {f g : Row P}
    (h : ∀ p, r p = i → f p = g p) : layer r i f = layer r i g := by
  funext t
  unfold layer
  apply Finset.sum_congr rfl
  intro p hp
  exact h p (Finset.mem_filter.mp hp).2.1

private def history (r : P → ℕ) (a : Pol) (f : Row P) : ℕ → Row P
  | 0 => 0
  | n + 1 => fun t => a * (history r a f n t + layer r n f t)

private theorem history_sum (r : P → ℕ) (a : Pol) (f : Row P) (t : P) (n : ℕ) :
    history r a f n t =
      ∑ p : P, if r p < n ∧ p ≤ t then a ^ (n - r p) * f p else 0 := by
  induction n with
  | zero => simp [history]
  | succ n ih =>
    change a * (history r a f n t +
      ∑ p ∈ Finset.univ.filter (fun p : P => r p = n ∧ p ≤ t), f p) = _
    rw [ih, Finset.sum_filter, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : r p < n
    · have he : n + 1 - r p = (n - r p) + 1 := by omega
      have hn : r p ≠ n := by omega
      by_cases ht : p ≤ t <;>
        simp [hp, hn, ht, Nat.lt_succ_of_lt hp, he, pow_succ] <;> ring
    · by_cases he : r p = n
      · by_cases ht : p ≤ t <;> simp [he, ht]
      · have hn : ¬ r p < n + 1 := by omega
        simp [hp, he, hn]

private theorem weighted_history (r : P → ℕ) (hr : StrictMono r)
    (a : Pol) (f : Row P) (t : P) :
    weightedZeta r a f t = f t + history r a f (r t) t := by
  have hc (p : P) : (r p < r t ∧ p ≤ t) ↔ p < t :=
    ⟨fun h => lt_of_le_of_ne h.2 (fun e => h.1.ne (congrArg r e)),
     fun h => ⟨hr h, h.le⟩⟩
  simp only [weightedZeta, history_sum, hc]

private theorem weighted_injective (r : P → ℕ) (hr : StrictMono r) (a : Pol) :
    Function.Injective (weightedZeta r a) := by
  intro f g he
  suffices H : ∀ n : ℕ, ∀ t : P, r t = n → f t = g t by
    exact funext fun t => H _ t rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t ht
    have hs :
        (∑ p : P, if p < t then a ^ (r t - r p) * f p else 0) =
        ∑ p : P, if p < t then a ^ (r t - r p) * g p else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : p < t
      · simp only [if_pos hp, ih (r p) ((hr hp).trans_eq ht) p rfl]
      · simp only [if_neg hp]
    have e := congrFun he t
    unfold weightedZeta at e
    rw [hs] at e
    exact add_right_cancel e

private def advance (r : P → ℕ) (n : ℕ) (s : Row P × Row P) (h : Row P) :
    Row P × Row P :=
  let v := s.1 + layer r n (h - s.1)
  ((-X₀) • v, v - s.2)

private theorem advance_congr (r : P → ℕ) (n : ℕ) (s : Row P × Row P)
    {f g : Row P} (h : ∀ p, r p = n → f p = g p) :
    advance r n s f = advance r n s g := by
  have hl : layer r n (f - s.1) = layer r n (g - s.1) :=
    layer_congr r n fun p hp => congrArg (fun a : Pol => a - s.1 p) (h p hp)
  simp only [advance, hl]

private def readState (r : P → ℕ) (h : Row P) : ℕ → Row P × Row P
  | 0 => (0, 0)
  | n + 1 => advance r n (readState r h n) h

private def augmentedRow (r : P → ℕ) (h : Row P) (t : P) : Pol :=
  h t - (readState r h (r t)).1 t

private theorem histories (r : P → ℕ) (h : Row P) (n : ℕ) :
    history r (-X₀) (augmentedRow r h) n = (readState r h n).1 ∧
    history r (-1) (augmentedRow r h) n =
      (readState r h n).1 + (X₀ - 1) • (readState r h n).2 := by
  induction n with
  | zero => simp [history, readState]
  | succ n ih =>
    have hl : layer r n (augmentedRow r h) =
        layer r n (h - (readState r h n).1) := by
      apply layer_congr
      intro p hp
      simp only [augmentedRow, hp, Pi.sub_apply]
    let A := (readState r h n).1
    let B := (readState r h n).2
    let C := layer r n (h - A)
    constructor
    · funext t
      change -X₀ * (history r (-X₀) (augmentedRow r h) n t +
        layer r n (augmentedRow r h) t) = -X₀ * (A t + C t)
      rw [ih.1, hl]
    · funext t
      change (-1 : Pol) * (history r (-1) (augmentedRow r h) n t +
          layer r n (augmentedRow r h) t) =
        -X₀ * (A t + C t) + (X₀ - 1) * ((A t + C t) - B t)
      rw [ih.2, hl]
      change (-1 : Pol) * ((A t + (X₀ - 1) * B t) + C t) = _
      ring

theorem characteristic_readout (r : P → ℕ) (hr : StrictMono r)
    (h : Row P) (t : P) :
    signedReverseCharacteristic r h t =
      h t + (X₀ - 1) * (readState r h (r t)).2 t := by
  have ha : weightedZeta r (-X₀) (augmentedRow r h) = h := by
    funext p
    rw [weighted_history r hr, (histories r h (r p)).1]
    simp only [augmentedRow, sub_add_cancel]
  have hi := Function.leftInverse_invFun (weighted_injective r hr (-X₀))
    (augmentedRow r h)
  rw [ha] at hi
  rw [signedReverseCharacteristic, hi, weighted_history r hr, (histories r h (r t)).2]
  change (h t - (readState r h (r t)).1 t) +
    ((readState r h (r t)).1 t + (X₀ - 1) * (readState r h (r t)).2 t) = _
  ring

private theorem reduced_readout (r : P → ℕ) (hr : StrictMono r)
    (h : Row P) (t : P) :
    negativeReduced r h t = h t - (readState r h (r t)).2 t := by
  have hn : X₀ - 1 ≠ 0 := by
    intro e
    have hc := congrArg (Polynomial.eval (0 : ℤ)) e
    norm_num at hc
  have hm : Function.Injective (fun q : Pol => (X₀ - 1) * q) :=
    fun _ _ e => mul_left_cancel₀ hn e
  have he : X₀ * h t - signedReverseCharacteristic r h t =
      (X₀ - 1) * (h t - (readState r h (r t)).2 t) := by
    rw [characteristic_readout r hr]
    ring
  unfold negativeReduced
  rw [he]
  exact Function.leftInverse_invFun hm _

theorem reduction_exact (r : P → ℕ) (hr : StrictMono r) (h : Row P) (t : P) :
    (X₀ - 1) * negativeReduced r h t =
      X₀ * h t - signedReverseCharacteristic r h t := by
  rw [reduced_readout r hr, characteristic_readout r hr]
  ring

private theorem reduced_injective (r : P → ℕ) (hr : StrictMono r) :
    Function.Injective (negativeReduced r) := by
  intro f g h
  have point {n : ℕ} (e : readState r f n = readState r g n)
      (p : P) (hp : r p = n) : f p = g p := by
    have he := congrFun h p
    simp only [reduced_readout r hr, hp, e] at he
    linear_combination he
  have hs (n : ℕ) : readState r f n = readState r g n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change advance r n (readState r f n) f = advance r n (readState r g n) g
      rw [ih]
      exact advance_congr r n _ (point ih)
  exact funext fun p => point (hs _) p rfl

private def writeState (r : P → ℕ) (b : ℕ → Row P) : ℕ → Row P × Row P
  | 0 => (0, 0)
  | n + 1 =>
    let s := writeState r b n
    advance r n s (b n + s.2)

private def outputRow (r : P → ℕ) (b : ℕ → Row P) (p : P) : Pol :=
  b (r p) p + (writeState r b (r p)).2 p

private theorem read_after_write (r : P → ℕ) (b : ℕ → Row P) (n : ℕ) :
    readState r (outputRow r b) n = writeState r b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change advance r n (readState r (outputRow r b) n) (outputRow r b) =
      advance r n (writeState r b n) (b n + (writeState r b n).2)
    rw [ih]
    apply advance_congr
    intro p hp
    simp only [outputRow, hp, Pi.add_apply]

private def input (o : P) : ℕ → Row P
  | 0 => unitRow o
  | _ + 1 => 0

def registerDualChow (r : P → ℕ) (o t : P) : Pol :=
  outputRow r (input o) t

theorem paperDualChow_eq_register (r : P → ℕ) (hr : StrictMono r)
    (o t : P) (ho : r o = 0) :
    paperDualChow r o t = registerDualChow r o t := by
  have he : negativeReduced r (outputRow r (input o)) = unitRow o := by
    funext p
    rw [reduced_readout r hr, read_after_write]
    simp only [outputRow, add_sub_cancel_right]
    by_cases hp : p = o
    · subst p
      rw [ho]
      rfl
    · cases e : r p with
      | zero => rfl
      | succ n => simp [input, unitRow, hp]
  have inv := Function.leftInverse_invFun (reduced_injective r hr)
    (outputRow r (input o))
  rw [he] at inv
  exact congrFun inv t

abbrev Flats {E : Type*} (M : Matroid E) := {S : Set E // M.IsFlat S}

private noncomputable instance flatsEnumeration {E : Type*} [Finite E]
    (M : Matroid E) : Fintype (Flats M) := Fintype.ofFinite _

def bottomFlat {E : Type*} (M : Matroid E) : Flats M :=
  ⟨M.closure ∅, by first | exact M.isFlat_closure _ | exact?⟩

def topFlat {E : Type*} (M : Matroid E) : Flats M :=
  ⟨M.E, by first | exact M.ground_isFlat | exact?⟩

def flatRank {E : Type*} (M : Matroid E) (S : Flats M) : ℕ :=
  (M.eRk S.val).toNat

theorem counterexample_of_register_witness {E : Type*} [Finite E]
    (w : ∃ M : Matroid E,
      flatRank M (topFlat M) = 5 ∧ StrictMono (flatRank M) ∧
      flatRank M (bottomFlat M) = 0 ∧ ∃ z : ℂ, z.im ≠ 0 ∧
        (registerDualChow (flatRank M) (bottomFlat M) (topFlat M)).eval₂
          (Int.castRingHom ℂ) z = 0) :
    ∃ M : Matroid E, M.E.Finite ∧ flatRank M (topFlat M) = 5 ∧
      ∃ z : ℂ, z.im ≠ 0 ∧
        (paperDualChow (flatRank M) (bottomFlat M) (topFlat M)).eval₂
          (Int.castRingHom ℂ) z = 0 := by
  obtain ⟨M, h5, hr, h0, z, hz, hroot⟩ := w
  refine ⟨M, Set.toFinite _, h5, z, hz, ?_⟩
  rw [paperDualChow_eq_register _ hr _ _ h0]
  exact hroot

end CFHBridge

#print axioms CFHBridge.characteristic_readout
#print axioms CFHBridge.reduction_exact
#print axioms CFHBridge.paperDualChow_eq_register
#print axioms CFHBridge.counterexample_of_register_witness
```

This is a conditional root-transfer proof, not `caiolo_ferroni_hoster_7_3_false`: the supplied stage files cut off inside `s4-flags-a1.lean`, before both `s6-roots-a5.lean` and `s6-definition`, so the concrete matroid witness and the requested definition were unavailable for the join.

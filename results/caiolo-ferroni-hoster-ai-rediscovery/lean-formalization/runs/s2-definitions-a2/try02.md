```lean
import Mathlib

namespace CFH

noncomputable section

open scoped BigOperators Classical
open Polynomial

abbrev A := Polynomial ℤ
local notation "X₀" => (Polynomial.X : A)
local notation "Q₀" => (1 + X₀)

/-- On a bounded poset, interval ranks are differences of this rank function. -/
structure Ranking (P : Type*) [PartialOrder P] [OrderBot P] where
  rk : P → ℕ
  bot_eq : rk ⊥ = 0
  strict : StrictMono rk

variable {P : Type*} [PartialOrder P] [BoundedOrder P] [Fintype P]

def below (t : P) : Finset P := Finset.univ.filter (· < t)

omit [BoundedOrder P] in
@[simp] theorem mem_below {p t : P} : p ∈ below t ↔ p < t := by
  simp [below]

def start {R : Type*} [Zero R] [One R] : P → R :=
  fun t => if t = ⊥ then 1 else 0

/-- Right multiplication of a row by the incidence function with diagonal
`1` and strict entries `w (rk t - rk p)`. -/
def act (r : Ranking P) (w : ℕ → A) (v : P → A) (t : P) : A :=
  v t + ∑ p ∈ below t, w (r.rk t - r.rk p) * v p

def solve (r : Ranking P) (w : ℕ → A) (b : P → A) (t : P) : A :=
  b t - ∑ p : P, if _h : p < t then
    w (r.rk t - r.rk p) * solve r w b p else 0
termination_by r.rk t
decreasing_by apply r.strict; assumption

theorem solve_entry (r : Ranking P) (w : ℕ → A) (b : P → A) (t : P) :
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

def z (d : ℕ) : A := (-1) ^ d
def D (d : ℕ) : A := (-X₀) ^ d

/-- `(-1)^d (1 + X + ... + X^d)`, without division. -/
def G : ℕ → A
  | 0 => 1
  | n + 1 => D (n + 1) - G n

private theorem G_reduce (n : ℕ) :
    (1 - X₀) * G n = z n - X₀ * D n := by
  induction n with
  | zero => simp [G, z, D]
  | succ n ih =>
    change (1 - X₀) * (D (n + 1) - G n) = _
    rw [mul_sub, ih]
    simp only [D, z, pow_succ]
    ring

private theorem G_two (n : ℕ) :
    G (n + 2) = -Q₀ * G (n + 1) - X₀ * G n := by
  change D (n + 2) - G (n + 1) = _
  have h : D (n + 2) = (G (n + 1) + G n) * (-X₀) := by
    change (-X₀) ^ (n + 2) = (D (n + 1) - G n + G n) * (-X₀)
    rw [sub_add_cancel]
    exact pow_succ _ _
  rw [h]
  ring

/-- `D⁻¹ z = (χʳᵉᵛ)ˢᵍⁿ`: `D` is the sign-twisted reversed zeta
and `z` is the sign-twisted zeta. Rows act on the right. -/
def signedReverseChi (r : Ranking P) : (P → A) ≃ (P → A) :=
  (tri r D).symm.trans (tri r z)

/-- The negative reduced kernel. The identity below verifies its defining
division on strict intervals and its diagonal value `1`. -/
def negReduced (r : Ranking P) : (P → A) ≃ (P → A) :=
  (tri r D).symm.trans (tri r G)

theorem reduction_identity (r : Ranking P) (b : P → A) (t : P) :
    (1 - X₀) * negReduced r b t = signedReverseChi r b t - X₀ * b t := by
  let v := solve r D b
  have hd : act r D v = b := (tri r D).apply_symm_apply b
  change (1 - X₀) * act r G v t = act r z v t - X₀ * b t
  calc
    _ = act r z v t - X₀ * act r D v t := by
      simp only [act, mul_add, Finset.mul_sum, ← mul_assoc, G_reduce]
      simp only [sub_mul, one_mul, Finset.sum_sub_distrib]
      abel
    _ = _ := by rw [hd]

/-- The `(bottom,top)` entry of the inverse of the negative reduced kernel. -/
def dualChow (r : Ranking P) : A :=
  (negReduced r).symm (start (R := A)) ⊤

private def aug (r : Ranking P) : P → A :=
  solve r G start

/-! Flag enumeration. A mask is written highest rank first. Selecting a rank
extends the chain strictly and records its new last vertex. -/

def lower {R : Type*} [CommRing R] (t : P) : (P → R) →ₗ[R] R where
  toFun v := ∑ p ∈ below t, v p
  map_add' v w := by simp [Finset.sum_add_distrib]
  map_smul' a v := by
    change (∑ p ∈ below t, a * v p) = a * ∑ p ∈ below t, v p
    rw [Finset.mul_sum]

def selectRank {R : Type*} [CommRing R] (r : Ranking P) (i : ℕ) :
    (P → R) →ₗ[R] (P → R) where
  toFun v t := if r.rk t = i then lower t v else 0
  map_add' v w := by
    funext t
    by_cases h : r.rk t = i <;> simp [h]
  map_smul' a v := by
    funext t
    by_cases h : r.rk t = i <;> simp [h]

def flags {R : Type*} [CommRing R] (r : Ranking P) :
    ℕ → List Bool → P → R
  | 0, _ => start
  | _ + 1, [] => start
  | n + 1, b :: w =>
    if b then selectRank r (n + 1) (flags r n w) else flags r n w

/-- Number of strict chains in the proper part with the selected ranks.
In rank zero the empty chain is still counted once. -/
def alpha (r : Ranking P) (n : ℕ) (w : List Bool) : ℤ :=
  if r.rk ⊤ = 0 then flags r n w ⊥ else lower ⊤ (flags r n w)

/-- Boolean inclusion-exclusion. Each selected position branches into retaining
it with sign `+1` or deleting it with sign `-1`. -/
def ie {V : Type*} [Sub V] : List Bool → (List Bool → V) → V
  | [], f => f []
  | false :: u, f => ie u (fun v => f (false :: v))
  | true :: u, f => ie u (fun v => f (true :: v) - f (false :: v))

def beta (r : Ranking P) (n : ℕ) (w : List Bool) : ℤ :=
  ie w (alpha r n)

def rankMask (n : ℕ) (S : Finset ℕ) : List Bool :=
  (List.range n).reverse.map (fun j => decide (j + 1 ∈ S))

def flagCount (r : Ranking P) (S : Finset ℕ) : ℤ :=
  alpha r (r.rk ⊤ - 1) (rankMask (r.rk ⊤ - 1) S)

def flagH (r : Ranking P) (n : ℕ) (S : Finset ℕ) : ℤ :=
  beta r n (rankMask n S)

private theorem flags_cast (r : Ranking P) (n : ℕ) (w : List Bool) (t : P) :
    flags (R := A) r n w t = C (flags (R := ℤ) r n w t) := by
  induction n generalizing w t with
  | zero => by_cases h : t = ⊥ <;> simp [flags, start, h]
  | succ n ih =>
    cases w with
    | nil => by_cases h : t = ⊥ <;> simp [flags, start, h]
    | cons b w =>
      cases b with
      | false => exact ih w t
      | true =>
        by_cases h : r.rk t = n + 1 <;>
          simp [flags, selectRank, lower, h, ih]

private theorem ie_map {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    (L : V →+ W) (u : List Bool) (f : List Bool → V) :
    ie u (fun v => L (f v)) = L (ie u f) := by
  induction u generalizing f with
  | nil => rfl
  | cons b u ih =>
    cases b <;> simp only [ie, ← map_sub, ih]

/-! Each omitted rank is paired with the next higher rank. Thus stable sets
not containing the highest rank correspond to tilings by singletons `b`
and pairs `ab` (letters in increasing rank order). In the tile list `false`
denotes a singleton and `true` a pair. -/

def tiles : ℕ → List (List Bool)
  | 0 => [[]]
  | 1 => [[false]]
  | n + 2 => (tiles (n + 1)).map (false :: ·) ++ (tiles n).map (true :: ·)

def word : List Bool → List Bool
  | [] => []
  | false :: u => true :: word u
  | true :: u => true :: false :: word u

def pairs : List Bool → ℕ
  | [] => 0
  | false :: u => pairs u
  | true :: u => pairs u + 1

def singles : List Bool → ℕ
  | [] => 0
  | false :: u => singles u + 1
  | true :: u => singles u

theorem tile_width : ∀ (n : ℕ) (u : List Bool), u ∈ tiles n →
    singles u + 2 * pairs u = n
  | 0, u, h => by
    simp [tiles] at h
    subst u
    rfl
  | 1, u, h => by
    simp [tiles] at h
    subst u
    rfl
  | n + 2, u, h => by
    simp only [tiles, List.mem_append, List.mem_map] at h
    rcases h with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · have := tile_width (n + 1) v hv
      simp only [singles, pairs]
      omega
    · have := tile_width n v hv
      simp only [singles, pairs]
      omega

def weight (u : List Bool) : A := X₀ ^ pairs u * Q₀ ^ singles u

private theorem wt_one (u : List Bool) :
    weight (false :: u) = Q₀ * weight u := by
  simp only [weight, singles, pairs, pow_succ]
  ring

private theorem wt_two (u : List Bool) :
    weight (true :: u) = X₀ * weight u := by
  simp only [weight, singles, pairs, pow_succ]
  ring

private def expansion {V : Type*} [AddCommGroup V] [Module A V]
    (n : ℕ) (f : List Bool → V) : V :=
  ((tiles n).map (fun u => weight u • ie (word u) f)).sum

private theorem scale_list {I V : Type*} [AddCommGroup V] [Module A V]
    (l : List I) (a : A) (f : I → V) :
    (l.map (fun i => a • f i)).sum = a • (l.map f).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp [ih, smul_add]

private theorem expansion_step {V : Type*} [AddCommGroup V] [Module A V]
    (n : ℕ) (f : List Bool → V) :
    expansion (n + 2) f =
      Q₀ • expansion (n + 1) (fun v => f (true :: v) - f (false :: v)) +
      X₀ • expansion n (fun v => f (true :: false :: v) - f (false :: false :: v)) := by
  simp only [expansion, tiles, List.map_append, List.sum_append, List.map_map,
    Function.comp_def, wt_one, wt_two, word, ie, mul_smul, scale_list]

private theorem expansion_map {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module A V] [Module A W] (L : V →ₗ[A] W) (n : ℕ) (f : List Bool → V) :
    expansion n (fun v => L (f v)) = L (expansion n f) := by
  have he (u : List Bool) : ie u (fun s => L (f s)) = L (ie u f) :=
    ie_map L.toAddMonoidHom u f
  unfold expansion
  induction (tiles n) with
  | nil => simp
  | cons u l ih =>
    simp only [List.map_cons, List.sum_cons, map_add, map_smul]
    rw [ih, he]

private def B (r : Ranking P) (i : ℕ) : (P → A) →ₗ[A] (P → A) :=
  selectRank r i - LinearMap.id

private def vec (r : Ranking P) (n : ℕ) : P → A :=
  expansion n (flags r n)

private theorem vec_zero (r : Ranking P) : vec r 0 = start := by
  simp [vec, expansion, tiles, word, weight, pairs, singles, ie, flags]

private theorem vec_one (r : Ranking P) :
    vec r 1 = B r 1 (Q₀ • vec r 0) := by
  rw [vec_zero, map_smul]
  simp [vec, expansion, tiles, word, weight, pairs, singles, ie, flags, B]

private theorem vec_two (r : Ranking P) (n : ℕ) :
    vec r (n + 2) =
      B r (n + 2) (Q₀ • vec r (n + 1) + X₀ • vec r n) := by
  change expansion (n + 2) _ = _
  rw [expansion_step]
  change Q₀ • expansion (n + 1) (fun v => B r (n + 2) (flags r (n + 1) v)) +
    X₀ • expansion n (fun v => B r (n + 2) (flags r n v)) = _
  rw [expansion_map, expansion_map]
  simp only [vec, map_add, map_smul]

/-! After processing rank `n`, the contribution retained at a vertex of rank
`j ≤ n` is `G (n-j)` times its dual augmented entry. This identifies the
flag calculation with incidence inversion. -/

private def slice (r : Ranking P) (n : ℕ) (p : P) : A :=
  if r.rk p ≤ n then G (n - r.rk p) * aug r p else 0

private def lag {V : Type*} [Zero V] (f : ℕ → V) : ℕ → V
  | 0 => 0
  | n + 1 => f n

private def forceRow (r : Ranking P) (n : ℕ) : P → A :=
  Q₀ • slice r n + X₀ • lag (slice r) n

private theorem force_entry (r : Ranking P) (n : ℕ) (p : P) :
    forceRow r n p =
      if r.rk p ≤ n then -(G (n + 1 - r.rk p) * aug r p) else 0 := by
  cases n with
  | zero =>
    by_cases h : r.rk p = 0 <;>
      simp [forceRow, lag, slice, h, G, D] <;> ring
  | succ n =>
    by_cases h : r.rk p ≤ n
    · have h' : r.rk p ≤ n + 1 := by omega
      have e : n + 1 - r.rk p = (n - r.rk p) + 1 := by omega
      have e' : n + 1 + 1 - r.rk p = (n - r.rk p) + 2 := by omega
      simp only [forceRow, lag, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        slice, if_pos h, if_pos h', e, e', G_two]
      ring
    · by_cases e : r.rk p = n + 1
      · have d : n + 1 + 1 - (n + 1) = 1 := by omega
        simp [forceRow, lag, slice, e, d, G, D] <;> ring
      · have h' : ¬r.rk p ≤ n + 1 := by omega
        simp [forceRow, lag, slice, h, h']

private theorem slice_zero (r : Ranking P) : slice r 0 = start := by
  funext t
  by_cases h : t = ⊥
  · subst t
    have he : below (⊥ : P) = ∅ := by ext p; simp
    simpa [slice, aug, r.bot_eq, G, start, he] using
      (solve_entry r G (start (R := A)) (⊥ : P))
  · have hp := r.strict (bot_lt_iff_ne_bot.mpr h)
    rw [r.bot_eq] at hp
    simp [slice, start, h, Nat.not_le.mpr hp]

private theorem slice_step (r : Ranking P) (n : ℕ) :
    slice r (n + 1) = B r (n + 1) (forceRow r n) := by
  funext t
  change slice r (n + 1) t =
    (if r.rk t = n + 1 then lower t (forceRow r n) else 0) - forceRow r n t
  rw [force_entry]
  by_cases ht : r.rk t = n + 1
  · have hu : ¬r.rk t ≤ n := by omega
    have hn : t ≠ ⊥ := by
      intro e
      rw [e, r.bot_eq] at ht
      omega
    have hs : lower t (forceRow r n) =
        -(∑ p ∈ below t, G (r.rk t - r.rk p) * aug r p) := by
      change (∑ p ∈ below t, forceRow r n p) = _
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro p hp
      have hlt := r.strict (mem_below.mp hp)
      rw [force_entry, if_pos (by omega), ht]
    rw [if_pos ht, if_neg hu, hs, sub_zero]
    have he : n + 1 - r.rk t = 0 := by omega
    simp only [slice, if_pos (show r.rk t ≤ n + 1 by omega), he, G, one_mul]
    simpa only [aug, start, if_neg hn, zero_sub] using
      solve_entry r G (start (R := A)) t
  · rw [if_neg ht, zero_sub]
    by_cases h : r.rk t ≤ n
    · simp [slice, h, show r.rk t ≤ n + 1 by omega]
    · simp [slice, h, show ¬r.rk t ≤ n + 1 by omega]

private theorem vec_slice (r : Ranking P) : ∀ n, vec r n = slice r n
  | 0 => (vec_zero r).trans (slice_zero r).symm
  | 1 => by
    rw [vec_one, slice_step r 0, vec_slice r 0]
    simp [forceRow, lag]
  | n + 2 => by
    rw [vec_two, slice_step r (n + 1), vec_slice r (n + 1), vec_slice r n]
    rfl

theorem dualChow_rank_zero (r : Ranking P) (hr : r.rk ⊤ = 0) :
    dualChow r = 1 := by
  have ht : (⊤ : P) = ⊥ := by
    by_contra hn
    have hp := r.strict (bot_lt_iff_ne_bot.mpr hn)
    simpa [r.bot_eq, hr] using hp
  have he : below (⊥ : P) = ∅ := by ext p; simp
  change aug r ⊤ + (∑ p ∈ below (⊤ : P), D (r.rk ⊤ - r.rk p) * aug r p) = 1
  rw [ht]
  simpa [aug, he, start] using
    (solve_entry r G (start (R := A)) (⊥ : P))

private theorem chow_vec (r : Ranking P) {n : ℕ} (hr : r.rk ⊤ = n + 1) :
    dualChow r = lower ⊤ (vec r n) := by
  rw [vec_slice]
  have hn : (⊤ : P) ≠ ⊥ := by
    intro e
    rw [e, r.bot_eq] at hr
    omega
  have ha : aug r ⊤ = -(∑ p ∈ below (⊤ : P), G (r.rk ⊤ - r.rk p) * aug r p) := by
    simpa only [aug, start, if_neg hn, zero_sub] using
      solve_entry r G (start (R := A)) (⊤ : P)
  change aug r ⊤ + (∑ p ∈ below (⊤ : P), D (r.rk ⊤ - r.rk p) * aug r p) =
    ∑ p ∈ below (⊤ : P), slice r n p
  rw [ha]
  calc
    _ = (∑ p ∈ below (⊤ : P), D (r.rk ⊤ - r.rk p) * aug r p) -
        ∑ p ∈ below (⊤ : P), G (r.rk ⊤ - r.rk p) * aug r p := by abel
    _ = _ := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro p hp
      have hlt := r.strict (mem_below.mp hp)
      have hd : r.rk ⊤ - r.rk p = (n - r.rk p) + 1 := by omega
      rw [← sub_mul, hd, slice, if_pos (by omega)]
      simp only [G]
      ring

private theorem map_on {I J : Type*} {f g : I → J} (l : List I)
    (h : ∀ i ∈ l, f i = g i) : l.map f = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hl : ∀ b ∈ l, f b = g b := fun b hb => h b (by simp [hb])
    simp only [List.map_cons, h a (by simp), ih hl]

/-- CFH 4.9, indexed by the monomer/dimer tilings of the proper ranks.
`word u` is the complement mask; `pairs u` counts the omitted ranks. -/
theorem dualChow_from_flags (r : Ranking P) {n : ℕ} (hr : r.rk ⊤ = n + 1) :
    dualChow r = ((tiles n).map (fun u =>
      C (beta r n (word u)) * (X₀ ^ pairs u * Q₀ ^ (n - 2 * pairs u)))).sum := by
  rw [chow_vec r hr]
  change lower (R := A) ⊤ (expansion n (flags r n)) = _
  rw [← expansion_map]
  have hc (w : List Bool) :
      lower (R := A) ⊤ (flags r n w) = C (alpha r n w) := by
    simp [lower, alpha, hr, flags_cast]
  simp_rw [hc]
  have hi (u : List Bool) :
      ie u (fun w => C (alpha r n w)) = C (beta r n u) :=
    ie_map (Polynomial.C : ℤ →+* A).toAddMonoidHom u (alpha r n)
  unfold expansion
  apply congrArg List.sum
  apply map_on
  intro u hu
  have hw := tile_width n u hu
  have hs : singles u = n - 2 * pairs u := by omega
  change weight u • ie (word u) (fun w => C (alpha r n w)) = _
  rw [hi, smul_eq_mul, weight, hs]
  exact mul_comm _ _

/-- The three degree-four gamma coordinates, without any nondegeneracy or
positivity assumption on the flag h-vector. -/
theorem dualChow_rank_five (r : Ranking P) (hr : r.rk ⊤ = 5) :
    dualChow r =
      C (flagH r 4 {1,2,3,4}) * Q₀ ^ 4 +
      C (flagH r 4 {2,3,4} + flagH r 4 {1,3,4} + flagH r 4 {1,2,4}) *
        X₀ * Q₀ ^ 2 +
      C (flagH r 4 {2,4}) * X₀ ^ 2 := by
  rw [dualChow_from_flags (n := 4) r hr]
  have h0 : rankMask 4 {1,2,3,4} = [true,true,true,true] := by decide
  have h1 : rankMask 4 {2,3,4} = [true,true,true,false] := by decide
  have h2 : rankMask 4 {1,3,4} = [true,true,false,true] := by decide
  have h3 : rankMask 4 {1,2,4} = [true,false,true,true] := by decide
  have h13 : rankMask 4 {2,4} = [true,false,true,false] := by decide
  simp [tiles, word, pairs, flagH, h0, h1, h2, h3, h13] <;> ring

end
end CFH

#print axioms CFH.solve_entry
#print axioms CFH.reduction_identity
#print axioms CFH.tile_width
#print axioms CFH.dualChow_rank_zero
#print axioms CFH.dualChow_from_flags
#print axioms CFH.dualChow_rank_five
```

The file derives the dual Chow polynomial’s stable-set expansion from incidence inversion for finite bounded weakly ranked posets and identifies all three rank-five gamma coefficients from flag counts.

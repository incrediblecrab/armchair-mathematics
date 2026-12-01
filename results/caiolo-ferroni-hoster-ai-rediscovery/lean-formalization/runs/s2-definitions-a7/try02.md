```lean
import Mathlib

open scoped BigOperators Classical
open Polynomial

namespace DualChow

noncomputable section

abbrev Pol := Polynomial ℤ
abbrev Row (A : Type*) := ℕ → A

/-!
Rows are stored by rank. On a poset, `L i` sums the entries of layer `i`
below the target element. Thus `tri L w` is right convolution by a
unit-diagonal incidence function whose entry at positive rank gap `d` is
`w (d - 1)`. At a target `t`, only the component at the rank of `t` is read.
-/

section Triangular

variable {A : Type*} [CommRing A]

def past (L : ℕ → A → A) (w : ℕ → A) (f : Row A) (n : ℕ) : A :=
  ∑ i : Fin n, w (n - (i : ℕ) - 1) * L i (f i)

def back (L : ℕ → A → A) (w : ℕ → A) (b : Row A) (n : ℕ) : A :=
  b n - ∑ i : Fin n, w (n - (i : ℕ) - 1) * L i (back L w b i)
termination_by n
decreasing_by exact i.isLt

private theorem back_eq (L : ℕ → A → A) (w : ℕ → A) (b : Row A) (n : ℕ) :
    back L w b n = b n - past L w (back L w b) n := by
  conv_lhs => rw [back]
  all_goals rfl

def tri (L : ℕ → A → A) (w : ℕ → A) : Row A ≃ Row A where
  toFun f n := f n + past L w f n
  invFun := back L w
  right_inv b := by
    funext n
    change back L w b n + past L w (back L w b) n = b n
    rw [back_eq]
    abel
  left_inv f := by
    let b : Row A := fun n => f n + past L w f n
    change back L w b = f
    funext n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hs : past L w (back L w b) n = past L w f n := by
        unfold past
        apply Finset.sum_congr rfl
        intro i _
        rw [ih i i.isLt]
      rw [back_eq, hs]
      change f n + past L w f n - past L w f n = f n
      abel

private theorem past_succ (L : ℕ → A → A) (w : ℕ → A) (f : Row A) (n : ℕ) :
    past L w f (n + 1) =
      past L (fun k => w (k + 1)) f n + w 0 * L n (f n) := by
  unfold past
  rw [Fin.sum_univ_castSucc]
  change (∑ i : Fin n, w (n + 1 - (i : ℕ) - 1) * L i (f i)) +
    w (n + 1 - n - 1) * L n (f n) = _
  have hi (i : Fin n) :
      n + 1 - (i : ℕ) - 1 = (n - (i : ℕ) - 1) + 1 := by
    have := i.isLt
    omega
  simp only [hi, show n + 1 - n - 1 = 0 by omega]

private theorem past_lin (L : ℕ → A → A) (c d : A) (u v : ℕ → A)
    (f : Row A) (n : ℕ) :
    past L (fun i => c * u i + d * v i) f n =
      c * past L u f n + d * past L v f n := by
  simp only [past, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/- At gap `d = k+1`, the weights are `(-1)^d` times the geometric sums
of lengths `d` and `d+1`, respectively. -/
def weights (x : A) : ℕ → A × A
  | 0 => (-1, -(1 + x))
  | k + 1 =>
    let p := weights x k
    (-p.2, -(1 + x) * p.2 + x * p.1)

def u (x : A) (k : ℕ) := (weights x k).1
def v (x : A) (k : ℕ) := (weights x k).2

private theorem u_zero (x : A) : u x 0 = -1 := rfl
private theorem v_zero (x : A) : v x 0 = -(1 + x) := rfl
private theorem u_succ (x : A) (k : ℕ) : u x (k + 1) = -v x k := rfl
private theorem v_succ (x : A) (k : ℕ) :
    v x (k + 1) = -(1 + x) * v x k + x * u x k := rfl

private theorem rev_weight (x : A) (k : ℕ) :
    v x k - u x k = (-x) ^ (k + 1) := by
  induction k with
  | zero => rw [v_zero, u_zero]; simp
  | succ k ih => rw [v_succ, u_succ, pow_succ, ← ih]; ring

private theorem sign_weight (x : A) (k : ℕ) :
    v x k - x * u x k = (-1 : A) ^ (k + 1) := by
  induction k with
  | zero => rw [v_zero, u_zero]; simp
  | succ k ih => rw [v_succ, u_succ, pow_succ, ← ih]; ring

def revZ (L : ℕ → A → A) (x : A) :=
  tri L (fun k => (-x) ^ (k + 1))

/-- Right convolution by `(χʳᵉᵛ)ˢᵍⁿ`: first invert the signed
reversed zeta, then multiply by the signed zeta. -/
def characteristic (L : ℕ → A → A) (x : A) : Row A ≃ Row A :=
  (revZ L x).symm.trans (tri L (fun k => (-1 : A) ^ (k + 1)))

/-- The negative reduced kernel. Its diagonal is one; off the diagonal
`reduced_characteristic` gives the original kernel divided by `1 - x`. -/
def negReduced (L : ℕ → A → A) (x : A) : Row A ≃ Row A :=
  (revZ L x).symm.trans (tri L (v x))

theorem reduced_characteristic (L : ℕ → A → A) (x : A) (b : Row A) (n : ℕ) :
    characteristic L x b n = (1 - x) * negReduced L x b n + x * b n := by
  let a := (revZ L x).symm b
  have hb : b n = a n + past L (fun k => (-x) ^ (k + 1)) a n :=
    congrFun ((revZ L x).apply_symm_apply b).symm n
  have hw : (fun k : ℕ => (-1 : A) ^ (k + 1)) =
      fun k => (1 - x) * v x k + x * (-x) ^ (k + 1) := by
    funext k
    rw [← sign_weight x k, ← rev_weight x k]
    ring
  change a n + past L (fun k => (-1 : A) ^ (k + 1)) a n =
    (1 - x) * (a n + past L (v x) a n) + x * b n
  rw [hb, hw, past_lin]
  ring

def start (e : A) : Row A
  | 0 => e
  | _ + 1 => 0

def chowRow (L : ℕ → A → A) (x e : A) : Row A :=
  (negReduced L x).symm (start e)

theorem chow_inverse (L : ℕ → A → A) (x e : A) :
    negReduced L x (chowRow L x e) = start e :=
  (negReduced L x).apply_symm_apply _

private def aug (L : ℕ → A → A) (x e : A) : Row A :=
  (tri L (v x)).symm (start e)

private theorem aug_eq (L : ℕ → A → A) (x e : A) (n : ℕ) :
    aug L x e n = start e n - past L (v x) (aug L x e) n :=
  back_eq _ _ _ _

private theorem chow_eq (L : ℕ → A → A) (x e : A) (n : ℕ) :
    chowRow L x e n =
      aug L x e n + past L (fun k => (-x) ^ (k + 1)) (aug L x e) n := rfl

private theorem positive_rows (L : ℕ → A → A) (x e : A) (n : ℕ) :
    aug L x e (n + 1) = -past L (v x) (aug L x e) (n + 1) ∧
    chowRow L x e (n + 1) = -past L (u x) (aug L x e) (n + 1) := by
  have hf := aug_eq L x e (n + 1)
  simp only [start, zero_sub] at hf
  refine ⟨hf, ?_⟩
  have hw : (fun k : ℕ => (-x) ^ (k + 1)) =
      fun k => 1 * v x k + (-1) * u x k := by
    funext k
    rw [← rev_weight x k]
    ring
  rw [chow_eq, hw, past_lin, hf]
  ring

private theorem initial_rows (L : ℕ → A → A) (x e : A) :
    chowRow L x e 1 = L 0 e ∧ aug L x e 1 = (1 + x) * L 0 e := by
  have h0 : aug L x e 0 = e := by rw [aug_eq]; simp [start, past]
  obtain ⟨hf, hh⟩ := positive_rows L x e 0
  constructor
  · simpa [past, h0, u_zero] using hh
  · calc
      aug L x e 1 = -(-(1 + x) * L 0 e) := by
        simpa [past, h0, v_zero] using hf
      _ = (1 + x) * L 0 e := by ring

private theorem row_step (L : ℕ → A → A) (x e : A) (n : ℕ) :
    chowRow L x e (n + 2) = L (n + 1) (aug L x e (n + 1)) - aug L x e (n + 1) ∧
    aug L x e (n + 2) =
      (1 + x) * chowRow L x e (n + 2) + x * chowRow L x e (n + 1) := by
  obtain ⟨hf, hh⟩ := positive_rows L x e n
  obtain ⟨hf', hh'⟩ := positive_rows L x e (n + 1)
  rw [past_succ] at hf' hh'
  have hu : (fun i => u x (i + 1)) = fun i => (-1) * v x i + 0 * v x i := by
    funext i
    rw [u_succ]
    ring
  have hv : (fun i => v x (i + 1)) =
      fun i => (-(1 + x)) * v x i + x * u x i := rfl
  rw [hu, past_lin, u_zero] at hh'
  rw [hv, past_lin, v_zero] at hf'
  constructor
  · rw [hh', hf]; ring
  · rw [hf', hh', hh]; ring

end Triangular

/-!
`stableSum x n b` sums over tilings of `1,...,n` by singletons and adjacent
pairs. The lower ranks of the pairs form a stable set `S` not containing `n`.
Conversely, each such `S` forces the pairs `(i,i+1)` for `i ∈ S`, and all
remaining positions are singletons. The argument passed to `b` is the
complement in decreasing order. The weight is therefore exactly
`x ^ |S| * (1 + x) ^ (n - 2 * |S|)`.
-/

def stableSum {A : Type*} [CommRing A] (x : A) :
    ℕ → (List ℕ → A) → A
  | 0, b => b []
  | 1, b => (1 + x) * b [1]
  | n + 2, b =>
      (1 + x) * stableSum x (n + 1) (fun s => b ((n + 2) :: s)) +
      x * stableSum x n (fun s => b ((n + 2) :: s))

private theorem stable_map {A D : Type*} [CommRing A] [CommRing D]
    (x : A) (y : D) (g : A →+ D) (hx : ∀ a, g (x * a) = y * g a)
    (n : ℕ) (b : List ℕ → A) :
    g (stableSum x n b) = stableSum y n (fun s => g (b s)) := by
  have h1 (a : A) : g ((1 + x) * a) = (1 + y) * g a := by
    simp only [add_mul, one_mul, map_add, hx]
  induction n using Nat.strong_induction_on generalizing b with
  | h n ih =>
    match n with
    | 0 => rfl
    | 1 => exact h1 _
    | k + 2 =>
      simp only [stableSum, map_add, h1, hx]
      rw [ih (k + 1) (by omega) (fun s => b ((k + 2) :: s)),
          ih k (by omega) (fun s => b ((k + 2) :: s))]

private theorem rows_from_flags {A : Type*} [CommRing A]
    (L : ℕ → A → A) (B : ℕ → A →+ A) (x e : A) (b : List ℕ → A)
    (hB : ∀ i a, B i a = L i a - a)
    (hx : ∀ i a, B i (x * a) = x * B i a)
    (h0 : b [] = L 0 e) (hc : ∀ i s, b (i :: s) = B i (b s)) (n : ℕ) :
    chowRow L x e (n + 1) = stableSum x n b := by
  have h1 (i : ℕ) (a : A) : B i ((1 + x) * a) = (1 + x) * B i a := by
    simp only [add_mul, one_mul, map_add, hx]
  have hs (i m : ℕ) :
      B i (stableSum x m b) = stableSum x m (fun s => b (i :: s)) := by
    simpa only [hc] using stable_map x x (B i) (hx i) m b
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact (initial_rows L x e).1.trans h0.symm
    | 1 =>
      have h := (row_step L x e 0).1
      rw [← hB, (initial_rows L x e).2, ← h0, h1, ← hc] at h
      exact h
    | k + 2 =>
      have h := (row_step L x e (k + 1)).1
      rw [← hB, (row_step L x e k).2, map_add, h1, hx,
          ih (k + 1) (by omega), ih k (by omega),
          hs (k + 2) (k + 1), hs (k + 2) k] at h
      exact h

/-- Inclusion-exclusion over sublists. On a list of distinct ranks this
gives the sum over subsets with sign `(-1)^(|S|-|T|)`. -/
def ie {A : Type*} [AddCommGroup A] : (List ℕ → A) → List ℕ → A
  | f, [] => f []
  | f, i :: s => ie (fun t => f (i :: t)) s - ie f s

private theorem ie_map {A D : Type*} [AddCommGroup A] [AddCommGroup D]
    (g : A →+ D) (f : List ℕ → A) (s : List ℕ) :
    g (ie f s) = ie (fun t => g (f t)) s := by
  induction s generalizing f with
  | nil => rfl
  | cons i s ih => simp only [ie, map_sub, ih]

section Poset

variable {P : Type*} [PartialOrder P] [BoundedOrder P] [Fintype P]

/-- The weak interval rank is `rank t - rank s` on `s ≤ t`.
In particular, an ordinary normalized grading supplies a `Ranking`. -/
structure Ranking (P : Type*) [PartialOrder P] [BoundedOrder P] where
  rank : P → ℕ
  bot_rank : rank ⊥ = 0
  increasing : StrictMono rank

def belowRank (ρ : P → ℕ) (i : ℕ) (t : P) : Finset P :=
  Finset.univ.filter fun s => ρ s = i ∧ s ≤ t

def sliceMap {D : Type*} [AddCommMonoid D] (ρ : P → ℕ) (i : ℕ) :
    (P → D) →+ (P → D) where
  toFun f t := ∑ s ∈ belowRank ρ i t, f s
  map_zero' := by funext t; simp
  map_add' f g := by funext t; simp [Finset.sum_add_distrib]

/-- Choose the largest selected element first. On a strictly decreasing
list of interior ranks the inequalities between selected elements are strict. -/
def flagsAt (ρ : P → ℕ) : List ℕ → P → ℤ
  | [] => 1
  | i :: s => sliceMap ρ i (flagsAt ρ s)

def flagCount (r : Ranking P) (s : List ℕ) : ℤ := flagsAt r.rank s ⊤
def flagH (r : Ranking P) : List ℕ → ℤ := ie (flagCount r)

private def xRow (P : Type*) : P → Pol := fun _ => X
private def seed (P : Type*) [Bot P] : P → Pol := fun t => if t = ⊥ then 1 else 0

private def layers (ρ : P → ℕ) (i : ℕ) : (P → Pol) → (P → Pol) :=
  sliceMap ρ i

/-- Bottom-to-top entry of the inverse of the negative reduced
sign-twisted reversed characteristic kernel. -/
def dualChow (r : Ranking P) : Pol :=
  chowRow (layers r.rank) (xRow P) (seed P) (r.rank ⊤) ⊤

private def letter (ρ : P → ℕ) (i : ℕ) : (P → Pol) →+ (P → Pol) :=
  sliceMap ρ i - AddMonoidHom.id _

private def betaRow (ρ : P → ℕ) (s : List ℕ) : P → Pol :=
  fun t => C (ie (flagsAt ρ) s t)

omit [BoundedOrder P] in
private theorem beta_cons (ρ : P → ℕ) (i : ℕ) (s : List ℕ) :
    betaRow ρ (i :: s) = letter ρ i (betaRow ρ s) := by
  have h : ie (flagsAt ρ) (i :: s) =
      sliceMap ρ i (ie (flagsAt ρ) s) - ie (flagsAt ρ) s := by
    change ie (fun t => sliceMap ρ i (flagsAt ρ t)) s - _ = _
    rw [← ie_map (sliceMap ρ i) (flagsAt ρ) s]
  funext t
  change C (ie (flagsAt ρ) (i :: s) t) = _
  rw [h]
  change C ((∑ z ∈ belowRank ρ i t, ie (flagsAt ρ) s z) - ie (flagsAt ρ) s t) =
    (∑ z ∈ belowRank ρ i t, C (ie (flagsAt ρ) s z)) - C (ie (flagsAt ρ) s t)
  rw [map_sub, map_sum]

omit [BoundedOrder P] in
private theorem letter_X (ρ : P → ℕ) (i : ℕ) (a : P → Pol) :
    letter ρ i (xRow P * a) = xRow P * letter ρ i a := by
  funext t
  change (∑ z ∈ belowRank ρ i t, X * a z) - X * a t =
    X * ((∑ z ∈ belowRank ρ i t, a z) - a t)
  rw [mul_sub, Finset.mul_sum]

private def atTop {D : Type*} [AddCommMonoid D] : (P → D) →+ D where
  toFun f := f ⊤
  map_zero' := rfl
  map_add' _ _ := rfl

/-- CFH's stable-complement flag formula, with top rank `n + 1`. -/
theorem dualChow_flags (r : Ranking P) {n : ℕ} (hr : r.rank ⊤ = n + 1) :
    dualChow r = stableSum (X : Pol) n (fun s => C (flagH r s)) := by
  have h0 : betaRow r.rank [] = layers r.rank 0 (seed P) := by
    funext t
    change C (1 : ℤ) =
      ∑ z ∈ belowRank r.rank 0 t, if z = ⊥ then (1 : Pol) else 0
    simp [belowRank, r.bot_rank]
  have h := rows_from_flags (layers r.rank) (letter r.rank) (xRow P) (seed P)
    (betaRow r.rank) (fun _ _ => rfl) (letter_X r.rank) h0 (beta_cons r.rank) n
  have hb (s : List ℕ) : betaRow r.rank s ⊤ = C (flagH r s) := by
    change C (atTop (P := P) (ie (flagsAt r.rank) s)) = _
    rw [ie_map]
    rfl
  unfold dualChow
  rw [hr, h]
  change atTop (P := P) (stableSum (xRow P) n (betaRow r.rank)) = _
  rw [stable_map (xRow P) (X : Pol) (atTop (P := P)) (fun _ => rfl)]
  change stableSum (X : Pol) n (fun s => betaRow r.rank s ⊤) = _
  simp only [hb]

theorem dualChow_rank_zero (r : Ranking P) (hr : r.rank ⊤ = 0) :
    dualChow r = 1 := by
  have he : (⊤ : P) = ⊥ := by
    by_contra h
    have hh := r.increasing (bot_lt_iff_ne_bot.mpr h)
    simp only [r.bot_rank, hr, lt_self_iff_false] at hh
  unfold dualChow
  rw [hr, chow_eq, aug_eq]
  simp [past, start, seed, he]

def gamma4 (a b c : ℤ) : Pol :=
  C a * (1 + X) ^ 4 + C b * X * (1 + X) ^ 2 + C c * X ^ 2

theorem dualChow_rank_five (r : Ranking P) (hr : r.rank ⊤ = 5) :
    dualChow r = gamma4 (flagH r [4,3,2,1])
      (flagH r [4,3,2] + flagH r [4,3,1] + flagH r [4,2,1])
      (flagH r [4,2]) := by
  rw [dualChow_flags r (n := 4) hr]
  simp only [stableSum, gamma4, map_add]
  ring

theorem rank_five_gamma_iff (r : Ranking P) (hr : r.rank ⊤ = 5) (a b c : ℤ) :
    dualChow r = gamma4 a b c ↔
      a = flagH r [4,3,2,1] ∧
      b = flagH r [4,3,2] + flagH r [4,3,1] + flagH r [4,2,1] ∧
      c = flagH r [4,2] := by
  rw [dualChow_rank_five r hr]
  constructor
  · intro h
    have h0 := congrArg (fun p : Pol => p.eval 0) h
    have hm := congrArg (fun p : Pol => p.eval (-1)) h
    have h1 := congrArg (fun p : Pol => p.eval 1) h
    norm_num [gamma4] at h0 hm h1
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

end Poset
end
end DualChow

#print axioms DualChow.reduced_characteristic
#print axioms DualChow.chow_inverse
#print axioms DualChow.dualChow_flags
#print axioms DualChow.dualChow_rank_zero
#print axioms DualChow.dualChow_rank_five
#print axioms DualChow.rank_five_gamma_iff
```

The file derives the dual Chow polynomial from flag counts for every finite bounded weakly ranked poset and identifies its three unique gamma coefficients in rank five.

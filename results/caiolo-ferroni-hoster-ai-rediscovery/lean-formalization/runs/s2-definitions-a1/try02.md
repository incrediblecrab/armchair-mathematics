```lean
import Mathlib

open scoped BigOperators

noncomputable section

namespace DualChow

abbrev Q := Polynomial ℤ
abbrev X : Q := Polynomial.X
abbrev Row (P : Type*) := P → Q

/-- On a bounded poset, differences of normalized weak ranks give the
interval ranks. In particular, the usual rank of a graded poset works. -/
structure Ranking (P : Type*) [PartialOrder P] [BoundedOrder P] where
  rank : P → ℕ
  bot_rank : rank ⊥ = 0
  strict : StrictMono rank

variable {P : Type*} [Fintype P] [PartialOrder P]

def layer (ρ : P → ℕ) (k : ℕ) (t : P) : Finset P := by
  classical
  exact Finset.univ.filter fun p => ρ p = k ∧ p ≤ t

def slice {A : Type*} [AddCommMonoid A] (ρ : P → ℕ) (k : ℕ) :
    (P → A) →+ (P → A) where
  toFun f t := ∑ p ∈ layer ρ k t, f p
  map_zero' := by funext t; simp
  map_add' := by intro f g; funext t; simp [Finset.sum_add_distrib]

private theorem slice_congr {A : Type*} [AddCommMonoid A]
    {ρ : P → ℕ} {k : ℕ} {f g : P → A}
    (h : ∀ p, ρ p = k → f p = g p) : slice ρ k f = slice ρ k g := by
  classical
  funext t
  change (∑ p ∈ layer ρ k t, f p) = ∑ p ∈ layer ρ k t, g p
  apply Finset.sum_congr rfl
  intro p hp
  have hm : ρ p = k ∧ p ≤ t := by
    simpa only [layer, Finset.mem_filter, Finset.mem_univ, true_and] using hp
  exact h p hm.1

def diff {A : Type*} [AddCommGroup A] (ρ : P → ℕ) (k : ℕ) :
    (P → A) →+ (P → A) :=
  slice ρ k - AddMonoidHom.id _

private theorem diff_smul (ρ : P → ℕ) (k : ℕ) (c : Q) (f : Row P) :
    diff ρ k (c • f) = c • diff ρ k f := by
  funext t
  change (∑ p ∈ layer ρ k t, c * f p) - c * f t =
    c * ((∑ p ∈ layer ρ k t, f p) - f t)
  rw [mul_sub, Finset.mul_sum]

/-- Rank sets are listed in decreasing order. For proper ranks, choosing
the largest selected vertex first counts each strict flag exactly once. -/
def alpha (ρ : P → ℕ) : List ℕ → P → ℤ
  | [] => 1
  | i :: s => slice ρ i (alpha ρ s)

/-- Boolean inclusion-exclusion: retaining a rank contributes sign +1
and omitting it contributes sign -1. -/
def inclEx {A : Type*} [AddCommGroup A] : List ℕ → (List ℕ → A) → A
  | [], f => f []
  | i :: s, f => inclEx s (fun u => f (i :: u)) - inclEx s f

def beta (ρ : P → ℕ) (s : List ℕ) : P → ℤ := inclEx s (alpha ρ)

private theorem inclEx_map {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (g : A →+ B) (s : List ℕ) (f : List ℕ → A) :
    inclEx s (fun u => g (f u)) = g (inclEx s f) := by
  induction s generalizing f with
  | nil => rfl
  | cons i s ih =>
    change inclEx s (fun u => g (f (i :: u))) - inclEx s (fun u => g (f u)) =
      g (inclEx s (fun u => f (i :: u)) - inclEx s f)
    rw [ih (fun u => f (i :: u)), ih f, map_sub]

private theorem beta_cons (ρ : P → ℕ) (k : ℕ) (s : List ℕ) :
    beta ρ (k :: s) = diff ρ k (beta ρ s) :=
  congrArg (fun a : P → ℤ => a - inclEx s (alpha ρ))
    (inclEx_map (slice ρ k) s (alpha ρ))

def betaPoly (ρ : P → ℕ) (s : List ℕ) (t : P) : Q :=
  Polynomial.C (beta ρ s t)

private theorem betaPoly_cons (ρ : P → ℕ) (k : ℕ) (s : List ℕ) :
    betaPoly ρ (k :: s) = diff ρ k (betaPoly ρ s) := by
  funext t
  change Polynomial.C (beta ρ (k :: s) t) = _
  rw [beta_cons]
  change Polynomial.C ((∑ p ∈ layer ρ k t, beta ρ s p) - beta ρ s t) =
    (∑ p ∈ layer ρ k t, Polynomial.C (beta ρ s p)) - Polynomial.C (beta ρ s t)
  rw [map_sub, map_sum]

/-! Incidence functions act on rows by right convolution. The two
accumulators below avoid division in ℤ[X]. Their readouts are identified
with the actual rank-weighted zeta operators in `zeta_readouts`. -/

structure Columns (P : Type*) where
  a : Row P
  u : Row P

private def initial : Columns P := ⟨0, 0⟩

private def step (s : Columns P) (z : Row P) : Columns P :=
  ⟨fun t => -X * (s.a t + z t),
   fun t => -X * s.a t - s.u t - (1 + X) * z t⟩

def sgCol (s : Columns P) (t : P) : Q := X * s.a t - (X - 1) * s.u t

private theorem sg_step (s : Columns P) (z : Row P) (t : P) :
    sgCol (step s z) t = (-1 : Q) * (sgCol s t + z t) := by
  unfold sgCol step
  dsimp only
  ring

private def forward (ρ : P → ℕ) (f : Row P) : ℕ → Columns P
  | 0 => initial
  | n+1 => step (forward ρ f n) (slice ρ n f)

private def inverseState (ρ : P → ℕ) (get : Columns P → Row P) (v : Row P) :
    ℕ → Columns P
  | 0 => initial
  | n+1 =>
    let s := inverseState ρ get v n
    step s (slice ρ n (v - get s))

private def run (ρ : P → ℕ) (get : Columns P → Row P) (f : Row P) (t : P) : Q :=
  f t + get (forward ρ f (ρ t)) t

private def back (ρ : P → ℕ) (get : Columns P → Row P) (v : Row P) (t : P) : Q :=
  v t - get (inverseState ρ get v (ρ t)) t

private theorem forward_back (ρ : P → ℕ) (get : Columns P → Row P)
    (v : Row P) (n : ℕ) :
    forward ρ (back ρ get v) n = inverseState ρ get v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine congrArg₂ step ih (slice_congr ?_)
    intro p hp
    change v p - get (inverseState ρ get v (ρ p)) p =
      v p - get (inverseState ρ get v n) p
    rw [hp]

private theorem inverse_run (ρ : P → ℕ) (get : Columns P → Row P)
    (f : Row P) (n : ℕ) :
    inverseState ρ get (run ρ get f) n = forward ρ f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine congrArg₂ step ih (slice_congr ?_)
    intro p hp
    change f p + get (forward ρ f (ρ p)) p -
      get (inverseState ρ get (run ρ get f) n) p = f p
    simp [ih, hp]

def tri (ρ : P → ℕ) (get : Columns P → Row P) : Row P ≃ Row P where
  toFun := run ρ get
  invFun := back ρ get
  left_inv f := by
    funext t
    change f t + get (forward ρ f (ρ t)) t -
      get (inverseState ρ get (run ρ get f) (ρ t)) t = f t
    simp [inverse_run]
  right_inv v := by
    funext t
    change v t - get (inverseState ρ get v (ρ t)) t +
      get (forward ρ (back ρ get v) (ρ t)) t = v t
    simp [forward_back]

/-- Strict part of a row convolution with the weight `c^(rank difference)`,
grouped by the rank of the intermediate vertex. -/
def lower (c : Q) (ρ : P → ℕ) (f : Row P) (n : ℕ) (t : P) : Q :=
  ∑ i ∈ Finset.range n, c ^ (n-i) * slice ρ i f t

private theorem lower_succ (c : Q) (ρ : P → ℕ) (f : Row P) (n : ℕ) (t : P) :
    lower c ρ f (n+1) t = c * (lower c ρ f n t + slice ρ n f t) := by
  unfold lower
  rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
  have hn : n+1-n = 1 := by omega
  rw [hn, pow_one]
  apply congrArg (fun v : Q => v + c * slice ρ n f t)
  apply Finset.sum_congr rfl
  intro i hi
  have hlt := Finset.mem_range.mp hi
  have he : n+1-i = (n-i)+1 := by omega
  rw [he, pow_succ]
  ring

private theorem columns_spec (ρ : P → ℕ) (f : Row P) (n : ℕ) (t : P) :
    (forward ρ f n).a t = lower (-X) ρ f n t ∧
    sgCol (forward ρ f n) t = lower (-1) ρ f n t := by
  induction n with
  | zero => simp [forward, initial, lower, sgCol]
  | succ n ih =>
    constructor
    · change -X * ((forward ρ f n).a t + slice ρ n f t) = lower (-X) ρ f (n+1) t
      rw [lower_succ, ih.1]
    · change sgCol (step (forward ρ f n) (slice ρ n f)) t = lower (-1) ρ f (n+1) t
      rw [sg_step, lower_succ, ih.2]

theorem zeta_readouts (ρ : P → ℕ) (f : Row P) (t : P) :
    tri ρ Columns.a f t = f t + lower (-X) ρ f (ρ t) t ∧
    tri ρ sgCol f t = f t + lower (-1) ρ f (ρ t) t := by
  obtain ⟨ha, hb⟩ := columns_spec ρ f (ρ t) t
  exact ⟨congrArg (fun z => f t + z) ha, congrArg (fun z => f t + z) hb⟩

/-- Since χ = ζ⁻¹ ζ.rev, its sign-twisted reverse acts by first inverting
the zeta with weights `(-X)^d`, then applying the zeta with weights `(-1)^d`. -/
def dualKernel (ρ : P → ℕ) : Row P ≃ Row P :=
  (tri ρ Columns.a).symm.trans (tri ρ sgCol)

def negReduced (ρ : P → ℕ) : Row P ≃ Row P :=
  (tri ρ Columns.a).symm.trans (tri ρ Columns.u)

/-- `(X-1)D = Xδ - K`: the diagonal of D is one, and on strict
intervals D is minus the reduced sign-twisted reverse kernel. -/
theorem negReduced_spec (ρ : P → ℕ) (v : Row P) (t : P) :
    (X-1) * negReduced ρ v t = X * v t - dualKernel ρ v t := by
  let f := (tri ρ Columns.a).symm v
  let s := forward ρ f (ρ t)
  have he := congrFun ((tri ρ Columns.a).apply_symm_apply v) t
  change f t + s.a t = v t at he
  change (X-1) * (f t + s.u t) = X * v t - (f t + sgCol s t)
  rw [← he]
  unfold sgCol
  ring

theorem negReduced_unique (ρ : P → ℕ) (D : Row P → Row P)
    (h : ∀ v t, (X-1) * D v t = X * v t - dualKernel ρ v t) :
    D = ⇑(negReduced ρ) := by
  have hn : X - 1 ≠ 0 := by
    intro he
    have hc := congrArg (fun p : Q => p.coeff 1) (sub_eq_zero.mp he)
    simpa [X] using hc
  funext v t
  exact mul_left_cancel₀ hn ((h v t).trans (negReduced_spec ρ v t).symm)

section Bounded

variable [BoundedOrder P]

def seed (t : P) : Q := by classical exact if t = ⊥ then 1 else 0

/-- The bottom-to-top entry of minus the inverse of the reduced kernel. -/
def dualChow (G : Ranking P) : Q := (negReduced G.rank).symm seed ⊤

private def front (G : Ranking P) : Row P := (tri G.rank Columns.u).symm seed

private theorem front_eq (G : Ranking P) (t : P) :
    front G t + (forward G.rank (front G) (G.rank t)).u t = seed t :=
  congrFun ((tri G.rank Columns.u).apply_symm_apply seed) t

private theorem slice_zero (G : Ranking P) : slice G.rank 0 (front G) = 1 := by
  classical
  have hb : front G ⊥ = 1 := by
    simpa [G.bot_rank, forward, initial, seed] using front_eq G (⊥ : P)
  have hz (p : P) (hp : p ≠ ⊥) : G.rank p ≠ 0 := by
    have h := G.strict (lt_of_le_of_ne bot_le (Ne.symm hp))
    rw [G.bot_rank] at h
    omega
  funext t
  have hl : layer G.rank 0 t = {⊥} := by
    ext p
    by_cases hp : p = ⊥
    · subst p; simp [layer, G.bot_rank]
    · simp [layer, hp, hz p hp]
  change (∑ p ∈ layer G.rank 0 t, front G p) = 1
  simpa [hl] using hb

private def Hval (G : Ranking P) (n : ℕ) (t : P) : Q :=
  let s := forward G.rank (front G) (n+1)
  s.a t - s.u t

private def Aval (G : Ranking P) (n : ℕ) (t : P) : Q :=
  -(forward G.rank (front G) (n+1)).u t

private theorem front_at (G : Ranking P) {n : ℕ} {t : P}
    (ht : G.rank t = n+1) : front G t = Aval G n t := by
  classical
  have hn : t ≠ ⊥ := by
    intro he
    simpa [he, G.bot_rank] using ht
  have e := front_eq G t
  rw [ht] at e
  simp only [seed, if_neg hn] at e
  unfold Aval
  linear_combination e

private theorem step_h (s : Columns P) (z : Row P) (t : P) :
    (step s z).a t - (step s z).u t = z t + s.u t := by
  change -X * (s.a t + z t) - (-X * s.a t - s.u t - (1+X)*z t) = _
  ring

private theorem step_aug (s : Columns P) (z : Row P) (t : P) :
    -(step s z).u t =
      (1+X) * ((step s z).a t - (step s z).u t) + X * (s.a t - s.u t) := by
  rw [step_h]
  change -(-X * s.a t - s.u t - (1+X)*z t) = _
  ring

private theorem H_zero (G : Ranking P) : Hval G 0 = 1 := by
  funext t
  change (step initial (slice G.rank 0 (front G))).a t -
    (step initial (slice G.rank 0 (front G))).u t = 1
  rw [step_h, slice_zero]
  simp [initial]

private theorem A_zero (G : Ranking P) : Aval G 0 = (1+X) • Hval G 0 := by
  rw [H_zero]
  funext t
  simp [Aval, forward, initial, step, slice_zero, Pi.smul_apply, smul_eq_mul]

private theorem H_next (G : Ranking P) (n : ℕ) :
    Hval G (n+1) = diff G.rank (n+1) (Aval G n) := by
  have es : slice G.rank (n+1) (front G) = slice G.rank (n+1) (Aval G n) :=
    slice_congr (fun _ hp => front_at G hp)
  funext t
  let s := forward G.rank (front G) (n+1)
  let z := slice G.rank (n+1) (front G)
  change (step s z).a t - (step s z).u t =
    slice G.rank (n+1) (Aval G n) t - (-s.u t)
  rw [step_h, ← es, sub_neg_eq_add]

private theorem A_next (G : Ranking P) (n : ℕ) :
    Aval G (n+1) = (1+X) • Hval G (n+1) + X • Hval G n := by
  funext t
  exact step_aug (forward G.rank (front G) (n+1)) (slice G.rank (n+1) (front G)) t

private theorem chow_at (G : Ranking P) {n : ℕ} (ht : G.rank ⊤ = n+1) :
    dualChow G = Hval G n ⊤ := by
  change front G ⊤ + (forward G.rank (front G) (G.rank ⊤)).a ⊤ = _
  rw [front_at G ht, ht]
  let s := forward G.rank (front G) (n+1)
  change -s.u ⊤ + s.a ⊤ = s.a ⊤ - s.u ⊤
  abel

theorem dualChow_rank_zero (G : Ranking P) (hr : G.rank ⊤ = 0) :
    dualChow G = 1 := by
  classical
  have ht : (⊤ : P) = ⊥ := by
    by_contra hn
    have e := G.strict (lt_of_le_of_ne bot_le (Ne.symm hn))
    rw [G.bot_rank, hr] at e
    omega
  have hs : seed (⊤ : P) = 1 := by simp [seed, ht]
  change front G ⊤ + (forward G.rank (front G) (G.rank ⊤)).a ⊤ = 1
  simpa [hr, forward, initial, hs] using front_eq G (⊤ : P)

end Bounded

/-- A decreasing list of positive ranks strictly below `n`, with a gap
of at least two between successive entries. -/
def Fits : ℕ → List ℕ → Prop
  | _, [] => True
  | n, i :: s => 0 < i ∧ i < n ∧ Fits (i-1) s

/-- Split by whether the largest possible omitted rank is present. -/
def stableSets : ℕ → List (List ℕ)
  | 0 => [[]]
  | 1 => [[]]
  | n+2 => stableSets (n+1) ++ (stableSets n).map (List.cons (n+1))

theorem mem_stableSets : ∀ (n : ℕ) (s : List ℕ), s ∈ stableSets n ↔ Fits n s
  | 0, [] => by simp [stableSets, Fits]
  | 1, [] => by simp [stableSets, Fits]
  | 0, i :: s => by simp [stableSets, Fits]
  | 1, i :: s => by
    constructor
    · simp [stableSets]
    · rintro ⟨h₀, h₁, _⟩
      omega
  | n+2, [] => by
    have h := (mem_stableSets (n+1) []).2 trivial
    exact ⟨fun _ => trivial, fun _ => List.mem_append.mpr (Or.inl h)⟩
  | n+2, i :: s => by
    have hm : i :: s ∈ (stableSets n).map (List.cons (n+1)) ↔
        i = n+1 ∧ s ∈ stableSets n := by
      constructor
      · intro h
        obtain ⟨u, hu, he⟩ := List.mem_map.mp h
        cases he
        exact ⟨rfl, hu⟩
      · rintro ⟨rfl, hu⟩
        exact List.mem_map.mpr ⟨s, hu, rfl⟩
    change i :: s ∈ stableSets (n+1) ++ (stableSets n).map (List.cons (n+1)) ↔ _
    rw [List.mem_append, hm, mem_stableSets (n+1) (i :: s), mem_stableSets n s]
    change ((0 < i ∧ i < n+1 ∧ Fits (i-1) s) ∨ (i = n+1 ∧ Fits n s)) ↔
      (0 < i ∧ i < n+2 ∧ Fits (i-1) s)
    constructor
    · rintro (⟨h₀, h₁, hs⟩ | ⟨rfl, hs⟩)
      · exact ⟨h₀, by omega, hs⟩
      · exact ⟨by omega, by omega, by simpa using hs⟩
    · rintro ⟨h₀, h₁, hs⟩
      by_cases he : i = n+1
      · subst i
        exact Or.inr ⟨rfl, by simpa using hs⟩
      · exact Or.inl ⟨h₀, by omega, hs⟩

private theorem fits_bounds {n : ℕ} {s : List ℕ} (h : Fits n s) :
    2*s.length ≤ n ∧ ∀ i ∈ s, i < n := by
  induction s generalizing n with
  | nil => simp
  | cons j s ih =>
    obtain ⟨hj, hjn, hr⟩ := h
    obtain ⟨hl, hm⟩ := ih (n := j-1) hr
    constructor
    · simp only [List.length_cons]
      omega
    · intro i hi
      rcases List.mem_cons.mp hi with he | he
      · simpa [he] using hjn
      · have := hm i he
        omega

/-- `[1,n] \ s`, in the decreasing order used by `alpha`. -/
def complRanks (s : List ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => if n+1 ∈ s then complRanks s n else (n+1) :: complRanks s n

private theorem compl_keep {n : ℕ} {s : List ℕ} (h : n+1 ∉ s) :
    complRanks s (n+1) = (n+1) :: complRanks s n := if_neg h

private theorem compl_drop {n : ℕ} {s : List ℕ} (h : n+1 ∈ s) :
    complRanks s (n+1) = complRanks s n := if_pos h

private theorem compl_beyond (s : List ℕ) {j : ℕ} (n : ℕ) (h : n < j) :
    complRanks (j :: s) n = complRanks s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he : n+1 ≠ j := by omega
    simp only [complRanks, List.mem_cons, he, false_or, ih (by omega)]

def summand (b : List ℕ → Row P) (n : ℕ) (s : List ℕ) : Row P :=
  (X ^ s.length * (1+X) ^ (n - 2*s.length)) • b (complRanks s n)

def expansion (b : List ℕ → Row P) (n : ℕ) : Row P :=
  ((stableSets n).map (summand b n)).sum

private theorem term_keep (ρ : P → ℕ) (n : ℕ) (s : List ℕ) (hs : s ∈ stableSets n) :
    summand (betaPoly ρ) (n+1) s =
      (1+X) • diff ρ (n+1) (summand (betaPoly ρ) n s) := by
  obtain ⟨hl, hm⟩ := fits_bounds ((mem_stableSets n s).mp hs)
  have hn : n+1 ∉ s := by
    intro he
    have := hm _ he
    omega
  have ee : n+1 - 2*s.length = (n - 2*s.length)+1 := by omega
  simp only [summand, compl_keep hn, betaPoly_cons, diff_smul, ee, pow_succ,
    smul_smul, mul_assoc, mul_comm, mul_left_comm]

private theorem term_pair (ρ : P → ℕ) (n : ℕ) (s : List ℕ) (hs : s ∈ stableSets n) :
    summand (betaPoly ρ) (n+2) ((n+1) :: s) =
      X • diff ρ (n+2) (summand (betaPoly ρ) n s) := by
  obtain ⟨_, hm⟩ := fits_bounds ((mem_stableSets n s).mp hs)
  have hn : n+2 ∉ (n+1) :: s := by
    intro hi
    rcases List.mem_cons.mp hi with he | he
    · omega
    · have := hm _ he
      omega
  have hy : n+1 ∈ (n+1) :: s := by simp
  have ce : complRanks ((n+1) :: s) (n+2) = (n+2) :: complRanks s n := by
    rw [compl_keep hn, compl_drop hy, compl_beyond s n (Nat.lt_succ_self n)]
  have ee : n+2 - 2*(s.length+1) = n - 2*s.length := by omega
  simp only [summand, ce, List.length_cons, ee, betaPoly_cons, diff_smul,
    pow_succ, smul_smul, mul_assoc, mul_comm, mul_left_comm]

private theorem list_lin (ρ : P → ℕ) (k : ℕ) (c : Q)
    (F B : List ℕ → Row P) (l : List (List ℕ))
    (hb : ∀ s ∈ l, B s = c • diff ρ k (F s)) :
    (l.map B).sum = c • diff ρ k (l.map F).sum := by
  induction l with
  | nil => simp
  | cons s l ih =>
    simp only [List.map_cons, List.sum_cons, map_add, smul_add]
    rw [hb s (by simp), ih (fun u hu => hb u (List.mem_cons_of_mem _ hu))]

private theorem expansion_zero (ρ : P → ℕ) : expansion (betaPoly ρ) 0 = 1 := by
  funext t
  simp [expansion, stableSets, summand, complRanks, betaPoly, beta, inclEx, alpha]

private theorem expansion_one (ρ : P → ℕ) :
    expansion (betaPoly ρ) 1 = (1+X) • diff ρ 1 (expansion (betaPoly ρ) 0) :=
  list_lin ρ 1 (1+X) (summand (betaPoly ρ) 0) (summand (betaPoly ρ) 1)
    (stableSets 0) (term_keep ρ 0)

private theorem expansion_next (ρ : P → ℕ) (n : ℕ) :
    expansion (betaPoly ρ) (n+2) =
      (1+X) • diff ρ (n+2) (expansion (betaPoly ρ) (n+1)) +
      X • diff ρ (n+2) (expansion (betaPoly ρ) n) := by
  change (((stableSets (n+1) ++ (stableSets n).map (List.cons (n+1))).map
    (summand (betaPoly ρ) (n+2))).sum) = _
  rw [List.map_append, List.sum_append, List.map_map]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact list_lin ρ (n+2) (1+X) _ _ (stableSets (n+1)) (term_keep ρ (n+1))
  · exact list_lin ρ (n+2) X (summand (betaPoly ρ) n)
      (fun s => summand (betaPoly ρ) (n+2) ((n+1) :: s)) (stableSets n) (term_pair ρ n)

variable [BoundedOrder P]

private theorem layer_expansion (G : Ranking P) :
    ∀ n, Hval G n = expansion (betaPoly G.rank) n
  | 0 => (H_zero G).trans (expansion_zero G.rank).symm
  | 1 => by
    rw [expansion_one, H_next G 0, A_zero, diff_smul, layer_expansion G 0]
  | n+2 => by
    rw [expansion_next, H_next G (n+1), A_next G n]
    simp only [map_add, diff_smul, layer_expansion G (n+1), layer_expansion G n]

/-- CFH Theorem 4.9 for H*: for `n = rank - 1`, the omitted sets are
stable subsets of `[1,n-1]`, but their complements are taken in `[1,n]`. -/
theorem dualChow_from_flags (G : Ranking P) {n : ℕ} (hr : G.rank ⊤ = n+1) :
    dualChow G = expansion (betaPoly G.rank) n ⊤ :=
  (chow_at G hr).trans (congrFun (layer_expansion G n) ⊤)

private theorem expansion_four (b : List ℕ → Row P) (t : P) :
    expansion b 4 t =
      b [4,3,2,1] t * (1+X)^4 +
      (b [4,3,2] t + b [4,3,1] t + b [4,2,1] t) * X * (1+X)^2 +
      b [4,2] t * X^2 := by
  have hs : stableSets 4 = [[], [1], [2], [3], [3,1]] := rfl
  simp only [expansion, hs, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Pi.add_apply, Pi.zero_apply]
  change
    X^0 * (1+X)^4 * b [4,3,2,1] t +
    (X^1 * (1+X)^2 * b [4,3,2] t +
    (X^1 * (1+X)^2 * b [4,3,1] t +
    (X^1 * (1+X)^2 * b [4,2,1] t +
    (X^2 * (1+X)^0 * b [4,2] t + 0)))) = _
  ring

theorem dualChow_rank_five (G : Ranking P) (hr : G.rank ⊤ = 5) :
    dualChow G =
      Polynomial.C (beta G.rank [4,3,2,1] ⊤) * (1+X)^4 +
      Polynomial.C (beta G.rank [4,3,2] ⊤ + beta G.rank [4,3,1] ⊤ +
        beta G.rank [4,2,1] ⊤) * X * (1+X)^2 +
      Polynomial.C (beta G.rank [4,2] ⊤) * X^2 := by
  rw [dualChow_from_flags G (n := 4) hr]
  simpa only [betaPoly, map_add] using expansion_four (betaPoly G.rank) (⊤ : P)

end DualChow

#print axioms DualChow.zeta_readouts
#print axioms DualChow.negReduced_spec
#print axioms DualChow.negReduced_unique
#print axioms DualChow.mem_stableSets
#print axioms DualChow.dualChow_rank_zero
#print axioms DualChow.dualChow_from_flags
#print axioms DualChow.dualChow_rank_five
```

The file derives the stable-set flag expansion from the reduced-kernel inverse and specializes it to all three rank-five gamma coefficients; compilation was not verified here.

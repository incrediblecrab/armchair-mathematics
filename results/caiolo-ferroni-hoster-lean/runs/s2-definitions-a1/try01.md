```lean
import Mathlib

open scoped BigOperators

noncomputable section

namespace DualChow

abbrev Q := Polynomial ℤ
abbrev x : Q := Polynomial.X

variable {P : Type*} [Fintype P] [PartialOrder P]

/-- A normalized weak rank suffices; in particular one can use the rank
of a finite bounded graded poset. -/
structure Ranking (P : Type*) [PartialOrder P] [BoundedOrder P] where
  rank : P → ℕ
  bot_rank : rank ⊥ = 0
  strict : StrictMono rank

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
  apply Finset.sum_congr rfl
  intro p hp
  exact h p ((Finset.mem_filter.mp hp).2.1)

def diff {A : Type*} [AddCommGroup A] (ρ : P → ℕ) (k : ℕ) :
    (P → A) →+ (P → A) :=
  slice ρ k - AddMonoidHom.id _

private theorem diff_smul (ρ : P → ℕ) (k : ℕ) (a : Q) (f : P → Q) :
    diff ρ k (a • f) = a • diff ρ k f := by
  funext t
  change (∑ p ∈ layer ρ k t, a * f p) - a * f t =
    a * ((∑ p ∈ layer ρ k t, f p) - f t)
  rw [mul_sub, Finset.mul_sum]

/-- Rank sets are written in strictly decreasing order. On proper ranks,
`alpha ρ S t` counts flags below `t` by choosing the largest vertex first.
The empty flag is counted once. -/
def alpha (ρ : P → ℕ) : List ℕ → P → ℤ
  | [] => 1
  | i :: s => slice ρ i (alpha ρ s)

/-- Boolean inclusion-exclusion: keeping a rank has sign +, dropping it
has sign -. Thus a subflag T has sign (-1)^(|S|-|T|). -/
def inclEx {A : Type*} [AddCommGroup A] :
    List ℕ → (List ℕ → A) → A
  | [], f => f []
  | i :: s, f => inclEx s (fun u => f (i :: u)) - inclEx s f

def beta (ρ : P → ℕ) (s : List ℕ) : P → ℤ := inclEx s (alpha ρ)

private theorem inclEx_map {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (g : A →+ B) (s : List ℕ) (f : List ℕ → A) :
    inclEx s (fun u => g (f u)) = g (inclEx s f) := by
  induction s generalizing f with
  | nil => rfl
  | cons i s ih => simp only [inclEx, ih, map_sub]

private theorem beta_cons (ρ : P → ℕ) (i : ℕ) (s : List ℕ) :
    beta ρ (i :: s) = diff ρ i (beta ρ s) := by
  change inclEx s (fun u => slice ρ i (alpha ρ u)) - inclEx s (alpha ρ) = _
  rw [inclEx_map]
  rfl

/-! Incidence functions act on rows by right convolution. In a strict
interval of rank difference d, the weight array below is indexed by d-1.
`history` stores the lower layers in reverse order. -/

def mix : List (P → Q) → (ℕ → Q) → P → Q
  | [], _, _ => 0
  | f :: l, a, t => a 0 * f t + mix l (fun i => a (i+1)) t

private theorem mix_rel (l : List (P → Q)) (a b c : ℕ → Q) (u v w : Q)
    (h : ∀ i, u * a i = v * b i + w * c i) (t : P) :
    u * mix l a t = v * mix l b t + w * mix l c t := by
  induction l generalizing a b c with
  | nil => simp [mix]
  | cons f l ih =>
    have e := ih (fun i => a (i+1)) (fun i => b (i+1))
      (fun i => c (i+1)) (fun i => h (i+1))
    simp only [mix]
    linear_combination (f t) * (h 0) + e

def history (ρ : P → ℕ) (f : P → Q) : ℕ → List (P → Q)
  | 0 => []
  | n+1 => slice ρ n f :: history ρ f n

def sweep (ρ : P → ℕ) (a : ℕ → Q) (f : P → Q) (t : P) : Q :=
  f t + mix (history ρ f (ρ t)) a t

def built (ρ : P → ℕ) (a : ℕ → Q) (v : P → Q) : ℕ → List (P → Q)
  | 0 => []
  | n+1 =>
    let l := built ρ a v n
    slice ρ n (fun p => v p - mix l a p) :: l

def back (ρ : P → ℕ) (a : ℕ → Q) (v : P → Q) (t : P) : Q :=
  v t - mix (built ρ a v (ρ t)) a t

private theorem history_back (ρ : P → ℕ) (a : ℕ → Q) (v : P → Q) (n : ℕ) :
    history ρ (back ρ a v) n = built ρ a v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine congrArg₂ List.cons ?_ ih
    apply slice_congr
    intro p hp
    simp [back, hp]

private theorem built_sweep (ρ : P → ℕ) (a : ℕ → Q) (f : P → Q) (n : ℕ) :
    built ρ a (sweep ρ a f) n = history ρ f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine congrArg₂ List.cons ?_ ih
    apply slice_congr
    intro p hp
    simp [sweep, hp, ih]

/-- The diagonal-one incidence operator and its two-sided triangular inverse. -/
def tri (ρ : P → ℕ) (a : ℕ → Q) : (P → Q) ≃ (P → Q) where
  toFun := sweep ρ a
  invFun := back ρ a
  left_inv f := by
    funext t
    unfold back
    rw [built_sweep]
    simp [sweep]
  right_inv v := by
    funext t
    unfold sweep
    rw [history_back]
    simp [back]

def geom : ℕ → Q
  | 0 => 0
  | n+1 => geom n + x^n

private theorem geom_spec (n : ℕ) : (x-1) * geom n = x^n - 1 := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom, pow_succ]
    linear_combination ih

def sg (i : ℕ) : Q := (-1 : Q)^(i+1)
def revZ (i : ℕ) : Q := sg i * x^(i+1)
def W (i : ℕ) : Q := sg i * geom (i+2)
def J (i : ℕ) : Q := -(sg i) * geom (i+1)

/-- `(χ.rev).sgn = ((ζ.rev).sgn)⁻¹ * ζ.sgn`, in row-action order. -/
def dualKernel (ρ : P → ℕ) : (P → Q) ≃ (P → Q) :=
  (tri ρ revZ).symm.trans (tri ρ sg)

/-- Division-free construction of the negative reduced kernel. Its
characterizing polynomial-division identity is proved below. -/
def negReduced (ρ : P → ℕ) : (P → Q) ≃ (P → Q) :=
  (tri ρ revZ).symm.trans (tri ρ W)

private theorem reduction_weight (i : ℕ) :
    (x-1) * W i = x * revZ i + (-1) * sg i := by
  calc
    _ = sg i * ((x-1) * geom (i+2)) := by unfold W; ring
    _ = _ := by rw [geom_spec, pow_succ x (i+1)]; unfold revZ; ring

/-- On strict intervals this says `-(X-1) * reduced = -kernel`;
on the diagonal the negative reduced kernel is one. -/
theorem negReduced_spec (ρ : P → ℕ) (v : P → Q) (t : P) :
    (x-1) * negReduced ρ v t = x * v t - dualKernel ρ v t := by
  let f := (tri ρ revZ).symm v
  let l := history ρ f (ρ t)
  have hv := congrFun ((tri ρ revZ).apply_symm_apply v) t
  change f t + mix l revZ t = v t at hv
  change (x-1) * (f t + mix l W t) = x * v t - (f t + mix l sg t)
  have e := mix_rel l W revZ sg (x-1) x (-1) reduction_weight t
  linear_combination e + x * hv

theorem negReduced_unique (ρ : P → ℕ) (D : (P → Q) → P → Q)
    (h : ∀ v t, (x-1) * D v t = x * v t - dualKernel ρ v t) :
    D = ⇑(negReduced ρ) := by
  have hn : x - 1 ≠ 0 := by
    intro he
    have hc := congrArg (fun p : Q => p.coeff 1) (sub_eq_zero.mp he)
    simpa [x] using hc
  funext v t
  exact mul_left_cancel₀ hn ((h v t).trans (negReduced_spec ρ v t).symm)

variable [BoundedOrder P]

def seed (t : P) : Q := by classical exact if t = ⊥ then 1 else 0

/-- Bottom row of `-(reduced kernel)⁻¹`, evaluated at the top. -/
def dualChow (G : Ranking P) : Q := (negReduced G.rank).symm seed ⊤

private def front (G : Ranking P) : P → Q := (tri G.rank W).symm seed

private theorem front_eq (G : Ranking P) (t : P) :
    front G t + mix (history G.rank (front G) (G.rank t)) W t = seed t :=
  congrFun ((tri G.rank W).apply_symm_apply seed) t

private theorem slice_zero (G : Ranking P) : slice G.rank 0 (front G) = 1 := by
  classical
  have hz (p : P) (hp : p ≠ ⊥) : G.rank p ≠ 0 := by
    have h := G.strict (lt_of_le_of_ne bot_le (Ne.symm hp))
    rw [G.bot_rank] at h
    omega
  have hb := front_eq G ⊥
  simp [G.bot_rank, history, mix, seed] at hb
  funext t
  have hl : layer G.rank 0 t = {⊥} := by
    ext p
    by_cases hp : p = ⊥
    · subst p; simp [layer, G.bot_rank]
    · simp [layer, hp, hz p hp]
  change (∑ p ∈ layer G.rank 0 t, front G p) = 1
  simpa [hl] using hb

private def Hval (G : Ranking P) (n : ℕ) : P → Q :=
  mix (history G.rank (front G) (n+1)) J

private def Aval (G : Ranking P) (n : ℕ) (t : P) : Q :=
  -mix (history G.rank (front G) (n+1)) W t

private theorem front_at (G : Ranking P) {n : ℕ} {t : P}
    (ht : G.rank t = n+1) : front G t = Aval G n t := by
  have hn : t ≠ ⊥ := by
    intro he
    simpa [he, G.bot_rank] using ht
  have e := front_eq G t
  rw [ht] at e
  classical
  simp only [seed, if_neg hn] at e
  unfold Aval
  linear_combination e

private theorem j_zero : J 0 = 1 := by simp [J, sg, geom]
private theorem w_zero : W 0 = -(1+x) := by simp [W, sg, geom]
private theorem j_next (i : ℕ) : J (i+1) = W i := by
  simp [J, W, sg, pow_succ]
private theorem w_next (i : ℕ) :
    (-1) * W (i+1) = (1+x) * J (i+1) + x * J i := by
  simp only [W, J, sg, geom, pow_succ]
  ring

private theorem H_zero (G : Ranking P) : Hval G 0 = 1 := by
  funext t
  simp [Hval, history, mix, slice_zero, j_zero]

private theorem A_zero (G : Ranking P) : Aval G 0 = (1+x) • Hval G 0 := by
  funext t
  change -(W 0 * _ + 0) = (1+x) * (J 0 * _ + 0)
  rw [w_zero, j_zero]
  ring

private theorem H_next (G : Ranking P) (n : ℕ) :
    Hval G (n+1) = diff G.rank (n+1) (Aval G n) := by
  have es : slice G.rank (n+1) (front G) = slice G.rank (n+1) (Aval G n) :=
    slice_congr (fun _ hp => front_at G hp)
  funext t
  change J 0 * slice G.rank (n+1) (front G) t +
    mix (history G.rank (front G) (n+1)) (fun i => J (i+1)) t =
    slice G.rank (n+1) (Aval G n) t - Aval G n t
  simp only [j_zero, one_mul, es, j_next, Aval, sub_neg_eq_add]

private theorem A_next (G : Ranking P) (n : ℕ) :
    Aval G (n+1) = (1+x) • Hval G (n+1) + x • Hval G n := by
  funext t
  let l := history G.rank (front G) (n+1)
  let a := slice G.rank (n+1) (front G) t
  have e := mix_rel l (fun i => W (i+1)) (fun i => J (i+1)) J
    (-1) (1+x) x w_next t
  change -(W 0 * a + mix l (fun i => W (i+1)) t) =
    (1+x) * (J 0 * a + mix l (fun i => J (i+1)) t) + x * mix l J t
  rw [w_zero, j_zero]
  linear_combination e

private theorem chow_at (G : Ranking P) {n : ℕ} (ht : G.rank ⊤ = n+1) :
    dualChow G = Hval G n ⊤ := by
  change front G ⊤ + mix (history G.rank (front G) (G.rank ⊤)) revZ ⊤ = _
  rw [front_at G ht, ht]
  let l := history G.rank (front G) (n+1)
  have h (i : ℕ) : (1 : Q) * J i = 1 * revZ i + (-1) * W i := by
    simp only [J, revZ, W, geom]
    ring
  have e := mix_rel l J revZ W 1 1 (-1) h ⊤
  change -mix l W ⊤ + mix l revZ ⊤ = mix l J ⊤
  linear_combination -e

/-! A tiling of positions 1,...,n uses monomers `b` and dimers `ab`.
The dimer starts are exactly a stable subset of 1,...,n-1. The stored
ranks are its complement, i.e. the positions of all the `b`s. -/

structure Shape where
  ranks : List ℕ
  pairs : ℕ
  singles : ℕ

def blank : Shape := ⟨[], 0, 0⟩

def grow (k : ℕ) (dimer : Bool) (s : Shape) : Shape :=
  if dimer then ⟨k :: s.ranks, s.pairs+1, s.singles⟩
  else ⟨k :: s.ranks, s.pairs, s.singles+1⟩

def tilings : ℕ → List Shape
  | 0 => [blank]
  | 1 => [grow 1 false blank]
  | n+2 => ((tilings (n+1)).map (grow (n+2) false)) ++
      ((tilings n).map (grow (n+2) true))

def betaPoly (ρ : P → ℕ) (s : List ℕ) (t : P) : Q :=
  Polynomial.C (beta ρ s t)

private theorem betaPoly_cons (ρ : P → ℕ) (k : ℕ) (s : List ℕ) :
    betaPoly ρ (k :: s) = diff ρ k (betaPoly ρ s) := by
  funext t
  unfold betaPoly
  rw [beta_cons]
  change Polynomial.C ((∑ p ∈ layer ρ k t, beta ρ s p) - beta ρ s t) =
    (∑ p ∈ layer ρ k t, Polynomial.C (beta ρ s p)) - Polynomial.C (beta ρ s t)
  rw [map_sub, map_sum]

def term (ρ : P → ℕ) (s : Shape) : P → Q :=
  (x^s.pairs * (1+x)^s.singles) • betaPoly ρ s.ranks

def flagSum (ρ : P → ℕ) (l : List Shape) : P → Q := (l.map (term ρ)).sum

private theorem term_grow (ρ : P → ℕ) (k : ℕ) (d : Bool) (s : Shape) :
    term ρ (grow k d s) =
      (if d then x else 1+x) • diff ρ k (term ρ s) := by
  cases d <;>
    simp [grow, term, betaPoly_cons, diff_smul, smul_smul, pow_succ,
      mul_comm, mul_left_comm, mul_assoc]

private theorem sum_grow (ρ : P → ℕ) (k : ℕ) (d : Bool) (l : List Shape) :
    flagSum ρ (l.map (grow k d)) =
      (if d then x else 1+x) • diff ρ k (flagSum ρ l) := by
  induction l with
  | nil => simp [flagSum]
  | cons a l ih =>
    change term ρ (grow k d a) + flagSum ρ (l.map (grow k d)) =
      _ • diff ρ k (term ρ a + flagSum ρ l)
    rw [term_grow, ih, map_add, smul_add]

private theorem sum_zero (ρ : P → ℕ) : flagSum ρ (tilings 0) = 1 := by
  funext t
  simp [flagSum, tilings, blank, term, betaPoly, beta, inclEx, alpha]

private theorem H_flags (G : Ranking P) :
    ∀ n, Hval G n = flagSum G.rank (tilings n)
  | 0 => (H_zero G).trans (sum_zero G.rank).symm
  | 1 => by
    change Hval G (0+1) = flagSum G.rank ((tilings 0).map (grow 1 false))
    rw [H_next, A_zero, diff_smul, sum_grow, H_flags G 0]
    rfl
  | n+2 => by
    have he : flagSum G.rank (tilings (n+2)) =
        flagSum G.rank ((tilings (n+1)).map (grow (n+2) false)) +
        flagSum G.rank ((tilings n).map (grow (n+2) true)) := by
      simp only [tilings, flagSum, List.map_append, List.sum_append]
    rw [he, sum_grow, sum_grow, H_next G (n+1), A_next, map_add,
      diff_smul, diff_smul, H_flags G (n+1), H_flags G n]
    rfl

theorem dualChow_rank_zero (G : Ranking P) (hr : G.rank ⊤ = 0) :
    dualChow G = 1 := by
  have ht : (⊤ : P) = ⊥ := by
    by_contra hn
    have e := G.strict (lt_of_le_of_ne bot_le (Ne.symm hn))
    rw [G.bot_rank, hr] at e
    omega
  change front G ⊤ + mix (history G.rank (front G) (G.rank ⊤)) revZ ⊤ = 1
  have e := front_eq G (⊤ : P)
  simpa [hr, history, mix, ht, G.bot_rank, seed] using e

/-- CFH 4.9: each stable set contributes the flag h-number of its
complement times X^(number of dimers) (1+X)^(number of monomers). -/
theorem dualChow_from_flags (G : Ranking P) {n : ℕ} (hr : G.rank ⊤ = n+1) :
    dualChow G = flagSum G.rank (tilings n) ⊤ :=
  (chow_at G hr).trans (congrFun (H_flags G n) ⊤)

theorem dualChow_rank_five (G : Ranking P) (hr : G.rank ⊤ = 5) :
    dualChow G =
      Polynomial.C (beta G.rank [4,3,2,1] ⊤) * (1+x)^4 +
      Polynomial.C (beta G.rank [4,3,2] ⊤ + beta G.rank [4,3,1] ⊤ +
        beta G.rank [4,2,1] ⊤) * x * (1+x)^2 +
      Polynomial.C (beta G.rank [4,2] ⊤) * x^2 := by
  rw [dualChow_from_flags G (n := 4) hr]
  simp [flagSum, tilings, term, grow, blank, betaPoly, Pi.smul_apply,
    smul_eq_mul] <;> ring

end DualChow

#print axioms DualChow.negReduced_spec
#print axioms DualChow.negReduced_unique
#print axioms DualChow.dualChow_rank_zero
#print axioms DualChow.dualChow_from_flags
#print axioms DualChow.dualChow_rank_five
```

The file derives the stable-set flag expansion from the negative reduced-kernel inverse and specializes it to all three rank-five gamma coefficients; compilation was not verified here.

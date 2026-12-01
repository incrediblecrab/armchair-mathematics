```lean
import Mathlib

namespace DualChow

noncomputable section

open Polynomial
open scoped BigOperators

abbrev Poly := Polynomial ℤ
abbrev x : Poly := X
abbrev u : Poly := 1 + x

/-- A weak rank suffices; in particular this applies to a bounded graded poset
with its ordinary rank function. -/
structure Ranking (P : Type*) [PartialOrder P] [BoundedOrder P] where
  rank : P → ℕ
  bot_rank : rank ⊥ = 0
  strictMono : StrictMono rank

variable {P : Type*} [PartialOrder P] [BoundedOrder P] [Fintype P]

def slice (r : Ranking P) (i : ℕ) (t : P) : Finset P := by
  classical
  exact Finset.univ.filter (fun w => r.rank w = i ∧ w ≤ t)

def layer (r : Ranking P) (A : Type*) [CommRing A] (i : ℕ) :
    (P → A) →ₗ[A] (P → A) where
  toFun f t := ∑ w ∈ slice r i t, f w
  map_add' f g := by
    funext t
    exact Finset.sum_add_distrib
  map_smul' c f := by
    funext t
    change (∑ w ∈ slice r i t, c * f w) = c * ∑ w ∈ slice r i t, f w
    rw [Finset.mul_sum]

private def diff (r : Ranking P) (i : ℕ) : (P → Poly) →ₗ[Poly] (P → Poly) :=
  layer r Poly i - LinearMap.id

/-! A mask records ranks 1 through n. Its outermost constructor is the
highest rank: `a` omits that rank and `b` includes it. -/

inductive Mask : ℕ → Type
  | nil : Mask 0
  | a {n : ℕ} : Mask n → Mask (n + 1)
  | b {n : ℕ} : Mask n → Mask (n + 1)

/-- Count chains with exactly the specified ranks, bounded above by t.
At t = top and n + 1 = rank(top), neither endpoint is recorded. -/
def flagCount (r : Ranking P) : {n : ℕ} → Mask n → P → ℤ
  | 0, .nil => fun _ => 1
  | _ + 1, .a s => flagCount r s
  | n + 1, .b s => layer r ℤ (n + 1) (flagCount r s)

/-- Boolean inclusion-exclusion: each present rank can be kept with sign +1
or removed with sign -1. Absent ranks cannot be added. -/
def inclusionExclusion {A : Type*} [Sub A] :
    {n : ℕ} → Mask n → (Mask n → A) → A
  | _, .nil, f => f .nil
  | _, .a s, f => inclusionExclusion s (fun v => f (.a v))
  | _, .b s, f =>
      inclusionExclusion s (fun v => f (.b v)) -
        inclusionExclusion s (fun v => f (.a v))

def flagH (r : Ranking P) {n : ℕ} (s : Mask n) : ℤ :=
  inclusionExclusion s (fun v => flagCount r v ⊤)

private theorem ie_map {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (L : A →+ B) {n : ℕ} (w : Mask n) (f : Mask n → A) :
    inclusionExclusion w (fun s => L (f s)) = L (inclusionExclusion w f) := by
  revert f
  induction w with
  | nil => intro f; rfl
  | a w ih =>
      intro f
      exact ih (fun s => f (.a s))
  | b w ih =>
      intro f
      change inclusionExclusion w (fun s => L (f (.b s))) -
          inclusionExclusion w (fun s => L (f (.a s))) =
        L (inclusionExclusion w (fun s => f (.b s)) -
          inclusionExclusion w (fun s => f (.a s)))
      rw [ih (fun s => f (.b s)), ih (fun s => f (.a s)), map_sub]

private def beta (r : Ranking P) {n : ℕ} (s : Mask n) : P → ℤ :=
  inclusionExclusion s (fun v => flagCount r v)

private theorem beta_b (r : Ranking P) {n : ℕ} (s : Mask n) :
    beta r (.b s) = layer r ℤ (n + 1) (beta r s) - beta r s := by
  exact congrArg (fun v => v - beta r s)
    (ie_map (layer r ℤ (n + 1)).toAddMonoidHom s (fun v => flagCount r v))

private def hb (r : Ranking P) {n : ℕ} (s : Mask n) (t : P) : Poly :=
  C (beta r s t)

private theorem hb_a (r : Ranking P) {n : ℕ} (s : Mask n) :
    hb r (.a s) = hb r s := rfl

private theorem hb_b (r : Ranking P) {n : ℕ} (s : Mask n) :
    hb r (.b s) = diff r (n + 1) (hb r s) := by
  funext t
  change C (beta r (.b s) t) =
    (∑ w ∈ slice r (n + 1) t, C (beta r s w)) - C (beta r s t)
  rw [beta_b]
  change C ((∑ w ∈ slice r (n + 1) t, beta r s w) - beta r s t) = _
  simp only [map_sub, map_sum]

private theorem hb_top (r : Ranking P) {n : ℕ} (s : Mask n) :
    hb r s ⊤ = C (flagH r s) := by
  let ev : (P → ℤ) →+ ℤ :=
    { toFun := fun f => f ⊤
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact congrArg (fun z : ℤ => (C z : Poly))
    (ie_map ev s (fun v => flagCount r v)).symm

/-! Incidence-algebra definition. A row is based at bottom, has implicit
diagonal entry 1, and its index n addresses endpoints of rank n+1.
Values at other endpoints at that index do not enter later convolutions:
`layer` reads only the specified rank. -/

abbrev Row (P : Type*) := ℕ → P → Poly

/-- Strict part of right multiplication by ζ_z(s,t) = z^(rank t-rank s).
The initial term is the contribution of bottom. Advancing one rank
multiplies every old contribution by z and includes the new rank layer. -/
def past (r : Ranking P) (z : Poly) (F : Row P) : ℕ → P → Poly
  | 0 => fun _ => z
  | n + 1 => z • (past r z F n + layer r Poly (n + 1) (F n))

def zetaAction (r : Ranking P) (z : Poly) (F : Row P) : Row P :=
  fun n => F n + past r z F n

private def prior (r : Ranking P) (z : Poly) (H : Row P) : ℕ → P → Poly
  | 0 => fun _ => z
  | n + 1 =>
      z • (prior r z H n + layer r Poly (n + 1) (H n - prior r z H n))

def mobiusAction (r : Ranking P) (z : Poly) (H : Row P) : Row P :=
  fun n => H n - prior r z H n

theorem mobius_zeta (r : Ranking P) (z : Poly) (F : Row P) :
    mobiusAction r z (zetaAction r z F) = F := by
  have h (n : ℕ) : prior r z (zetaAction r z F) n = past r z F n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [prior, ih, zetaAction, past]
  funext n
  change (F n + past r z F n) - prior r z (zetaAction r z F) n = F n
  rw [h]
  abel

theorem zeta_mobius (r : Ranking P) (z : Poly) (H : Row P) :
    zetaAction r z (mobiusAction r z H) = H := by
  have h (n : ℕ) : past r z (mobiusAction r z H) n = prior r z H n := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [past, prior, ih, mobiusAction]
  funext n
  change H n - prior r z H n + past r z (mobiusAction r z H) n = H n
  rw [h]
  abel

/-- Right multiplication by (χ^rev)^sgn = ζ_{-X}⁻¹ ζ_{-1}.
The order of these two incidence-algebra factors matters. -/
def dualKernelAction (r : Ranking P) (H : Row P) : Row P :=
  zetaAction r (-1) (mobiusAction r (-x) H)

/-- The defining inverse equation H * barκ = -δ, without polynomial
division. Indeed (X-1)barκ = κ-Xδ, including on the diagonal. Thus the
positive-rank equations are H * κ = X H; the diagonal is already 1. -/
def IsDualChow (r : Ranking P) (H : Row P) : Prop :=
  ∀ n, dualKernelAction r H n = x • H n

private theorem augmented_unique (r : Ranking P) {F K : Row P}
    (hF : ∀ n, zetaAction r (-1) F n = x • zetaAction r (-x) F n)
    (hK : ∀ n, zetaAction r (-1) K n = x • zetaAction r (-x) K n) :
    F = K := by
  have hx : x - 1 ≠ 0 := sub_ne_zero.mpr (by
    intro he
    have h01 : (0 : ℤ) = 1 := by
      simpa only [x, Polynomial.eval_X, Polynomial.eval_one] using
        congrArg (Polynomial.eval (0 : ℤ)) he
    exact zero_ne_one h01)
  have step (n : ℕ)
      (hu : past r (-1) F n = past r (-1) K n)
      (hv : past r (-x) F n = past r (-x) K n) : F n = K n := by
    funext t
    have A := congrFun (hF n) t
    have B := congrFun (hK n) t
    change F n t + past r (-1) F n t = x * (F n t + past r (-x) F n t) at A
    change K n t + past r (-1) K n t = x * (K n t + past r (-x) K n t) at B
    rw [hu, hv] at A
    have hz : (x - 1) * (F n t - K n t) = 0 := by linear_combination B - A
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hx)
  have hist (n : ℕ) :
      past r (-1) F n = past r (-1) K n ∧ past r (-x) F n = past r (-x) K n := by
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
        have e := step n ih.1 ih.2
        constructor <;> simp only [past, ih.1, ih.2, e]
  funext n
  exact step n (hist n).1 (hist n).2

private theorem dual_unique (r : Ranking P) {H K : Row P}
    (hH : IsDualChow r H) (hK : IsDualChow r K) : H = K := by
  have cert (T : Row P) (hT : IsDualChow r T) :
      ∀ n, zetaAction r (-1) (mobiusAction r (-x) T) n =
        x • zetaAction r (-x) (mobiusAction r (-x) T) n := by
    intro n
    rw [zeta_mobius]
    exact hT n
  have e := augmented_unique r (cert H hH) (cert K hK)
  calc
    H = zetaAction r (-x) (mobiusAction r (-x) H) := (zeta_mobius ..).symm
    _ = zetaAction r (-x) (mobiusAction r (-x) K) := congrArg (zetaAction r (-x)) e
    _ = K := zeta_mobius ..

/-! Each surviving ab-word is uniquely tiled by `b` and `ab`. These tiles
have normalized weights 1+X and X, respectively. -/

def gammaSum {A : Type*} [AddCommGroup A] [Module Poly A] :
    (n : ℕ) → (Mask n → A) → A
  | 0, f => f .nil
  | 1, f => u • f (.b .nil)
  | n + 2, f =>
      u • gammaSum (n + 1) (fun v => f (.b v)) +
      x • gammaSum n (fun v => f (.b (.a v)))

private theorem gamma_map {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module Poly A] [Module Poly B] (L : A →ₗ[Poly] B) :
    ∀ (n : ℕ) (f : Mask n → A),
      gammaSum n (fun v => L (f v)) = L (gammaSum n f)
  | 0, _ => rfl
  | 1, f => (L.map_smul u (f (.b .nil))).symm
  | n + 2, f => by
      change u • gammaSum (n + 1) (fun v => L (f (.b v))) +
          x • gammaSum n (fun v => L (f (.b (.a v)))) =
        L (u • gammaSum (n + 1) (fun v => f (.b v)) +
          x • gammaSum n (fun v => f (.b (.a v))))
      rw [gamma_map L (n + 1) (fun v => f (.b v)),
          gamma_map L n (fun v => f (.b (.a v)))]
      simp only [map_add, map_smul]

private def G (r : Ranking P) : Row P := fun n => gammaSum n (fun v => hb r v)

private def previous (r : Ranking P) : Row P
  | 0 => 0
  | n + 1 => G r n

private def aug (r : Ranking P) : Row P :=
  fun n => u • G r n + x • previous r n

private theorem G_succ (r : Ranking P) (n : ℕ) :
    G r (n + 1) = diff r (n + 1) (aug r n) := by
  cases n with
  | zero =>
      change u • hb r (.b .nil) = diff r 1 (u • hb r .nil + x • 0)
      rw [hb_b]
      simp
  | succ n =>
      change u • gammaSum (n + 1) (fun v => hb r (.b v)) +
          x • gammaSum n (fun v => hb r (.b (.a v))) =
        diff r (n + 2) (u • G r (n + 1) + x • G r n)
      simp only [hb_b, hb_a, gamma_map, G, map_add, map_smul]

/-- The two histories needed to check the inverse equation. -/
private theorem histories (r : Ranking P) : ∀ n,
    past r (-x) (aug r) n = G r n - aug r n ∧
    past r (-1) (aug r) n = x • G r n - aug r n
  | 0 => by
      have base (t : P) : G r 0 t = 1 := by
        change C (1 : ℤ) = (1 : Poly)
        simp
      constructor
      · funext t
        change -x = G r 0 t - (u * G r 0 t + x * 0)
        rw [base]
        unfold u
        ring
      · funext t
        change -1 = x * G r 0 t - (u * G r 0 t + x * 0)
        rw [base]
        unfold u
        ring
  | n + 1 => by
      obtain ⟨hv, hu⟩ := histories r n
      have h (t : P) :
          G r (n + 1) t = layer r Poly (n + 1) (aug r n) t - aug r n t :=
        congrFun (G_succ r n) t
      constructor
      · rw [past, hv]
        funext t
        change -x * (G r n t - aug r n t + layer r Poly (n + 1) (aug r n) t) =
          G r (n + 1) t - (u * G r (n + 1) t + x * G r n t)
        rw [h]
        unfold u
        ring
      · rw [past, hu]
        funext t
        change -1 * (x * G r n t - aug r n t + layer r Poly (n + 1) (aug r n) t) =
          x * G r (n + 1) t - (u * G r (n + 1) t + x * G r n t)
        rw [h]
        unfold u
        ring

private theorem G_isDual (r : Ranking P) : IsDualChow r (G r) := by
  have hz : zetaAction r (-x) (aug r) = G r := by
    funext n
    change aug r n + past r (-x) (aug r) n = G r n
    rw [(histories r n).1]
    abel
  have hm : mobiusAction r (-x) (G r) = aug r := by
    rw [← hz, mobius_zeta]
  intro n
  change zetaAction r (-1) (mobiusAction r (-x) (G r)) n = _
  rw [hm]
  change aug r n + past r (-1) (aug r) n = x • G r n
  rw [(histories r n).2]
  abel

theorem existsUnique_dualRow (r : Ranking P) : ∃! H, IsDualChow r H :=
  ⟨G r, G_isDual r, fun _ h => dual_unique r h (G_isDual r)⟩

/-- Defined by the reduced-kernel inverse, not by choosing gamma coefficients. -/
def dualRow (r : Ranking P) : Row P :=
  Classical.choose (existsUnique_dualRow r).exists

theorem dualRow_spec (r : Ranking P) : IsDualChow r (dualRow r) :=
  Classical.choose_spec (existsUnique_dualRow r).exists

def dualChow (r : Ranking P) : Poly :=
  match r.rank ⊤ with
  | 0 => 1
  | n + 1 => dualRow r n ⊤

theorem dualChow_rank_zero (r : Ranking P) (h : r.rank ⊤ = 0) :
    dualChow r = 1 := by simp [dualChow, h]

theorem dualChow_gammaSum (r : Ranking P) {n : ℕ} (h : r.rank ⊤ = n + 1) :
    dualChow r = gammaSum n (fun v => (C (flagH r v) : Poly)) := by
  have e := dual_unique r (dualRow_spec r) (G_isDual r)
  let ev : (P → Poly) →ₗ[Poly] Poly :=
    { toFun := fun f => f ⊤
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  calc
    dualChow r = G r n ⊤ := by simp [dualChow, h, e]
    _ = gammaSum n (fun v => hb r v ⊤) :=
      (gamma_map ev n (fun v => hb r v)).symm
    _ = _ := by simp only [hb_top]

/-- Complements of the stable sets avoiding the last rank. The omitted
positions are precisely the first letters of dominoes `ab`. -/
def stableMasks : (n : ℕ) → List (Mask n)
  | 0 => [.nil]
  | 1 => [.b .nil]
  | n + 2 =>
      (stableMasks (n + 1)).map Mask.b ++
        (stableMasks n).map (fun v => Mask.b (.a v))

def holes : {n : ℕ} → Mask n → ℕ
  | _, .nil => 0
  | _, .a s => holes s + 1
  | _, .b s => holes s

private theorem holes_bound : ∀ n (w : Mask n), w ∈ stableMasks n → 2 * holes w ≤ n
  | 0, w, hw => by
      have e : w = .nil := by simpa [stableMasks] using hw
      subst w
      decide
  | 1, w, hw => by
      have e : w = .b .nil := by simpa [stableMasks] using hw
      subst w
      decide
  | n + 2, w, hw => by
      change w ∈ (stableMasks (n + 1)).map Mask.b ++
        (stableMasks n).map (fun v => Mask.b (.a v)) at hw
      simp only [List.mem_append, List.mem_map] at hw
      rcases hw with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
      · have := holes_bound (n + 1) v hv
        change 2 * holes v ≤ n + 2
        omega
      · have := holes_bound n v hv
        change 2 * (holes v + 1) ≤ n + 2
        omega

private def term {n : ℕ} (f : Mask n → Poly) (v : Mask n) : Poly :=
  x ^ holes v * u ^ (n - 2 * holes v) * f v

private theorem scale_list {A B : Type*} (p : A → B) (g : B → Poly)
    (c : Poly) (f : A → Poly) (l : List A)
    (h : ∀ v ∈ l, g (p v) = c * f v) :
    ((l.map p).map g).sum = c * (l.map f).sum := by
  revert h
  induction l with
  | nil => simp
  | cons a l ih =>
      intro h
      simp only [List.map_cons, List.sum_cons]
      rw [h a (by simp), ih (fun v hv => h v (by simp [hv])), mul_add]

private theorem gamma_closed : ∀ n (f : Mask n → Poly),
    gammaSum n f = ((stableMasks n).map (term f)).sum
  | 0, f => by simp [gammaSum, stableMasks, term, holes]
  | 1, f => by simp [gammaSum, stableMasks, term, holes, smul_eq_mul]
  | n + 2, f => by
      have hB (v : Mask (n + 1)) (hv : v ∈ stableMasks (n + 1)) :
          term f (.b v) = u * term (fun w => f (.b w)) v := by
        have := holes_bound _ v hv
        have e : n + 2 - 2 * holes v = (n + 1 - 2 * holes v) + 1 := by omega
        simp only [term, holes, e, pow_succ]
        ring
      have hAB (v : Mask n) (_hv : v ∈ stableMasks n) :
          term f (.b (.a v)) = x * term (fun w => f (.b (.a w))) v := by
        have e : n + 2 - 2 * (holes v + 1) = n - 2 * holes v := by omega
        simp only [term, holes, e, pow_succ]
        ring
      change u * gammaSum (n + 1) (fun v => f (.b v)) +
          x * gammaSum n (fun v => f (.b (.a v))) =
        (((((stableMasks (n + 1)).map Mask.b) ++
          (stableMasks n).map (fun v => Mask.b (.a v))).map (term f)).sum)
      rw [gamma_closed (n + 1) (fun v => f (.b v)),
          gamma_closed n (fun v => f (.b (.a v))), List.map_append, List.sum_append,
          scale_list Mask.b (term f) u _ _ hB,
          scale_list (fun v => Mask.b (.a v)) (term f) x _ _ hAB]

/-- CFH 4.9: for rank n+1 the basis exponent is n-2|S|, and the flag
h-entry is indexed by the complement of S. -/
theorem dualChow_from_flags (r : Ranking P) {n : ℕ} (h : r.rank ⊤ = n + 1) :
    dualChow r =
      ((stableMasks n).map (fun v =>
        x ^ holes v * (1 + x) ^ (n - 2 * holes v) * C (flagH r v))).sum := by
  rw [dualChow_gammaSum r h]
  exact gamma_closed n _

open Mask in
theorem rank_five_gamma (r : Ranking P) (h : r.rank ⊤ = 5) :
    dualChow r =
      C (flagH r (b (b (b (b nil))))) * (1 + x) ^ 4 +
      C (flagH r (b (b (b (a nil)))) +
         flagH r (b (b (a (b nil)))) +
         flagH r (b (a (b (b nil))))) * x * (1 + x) ^ 2 +
      C (flagH r (b (a (b (a nil))))) * x ^ 2 := by
  rw [dualChow_gammaSum r (n := 4) h]
  simp only [gammaSum, smul_eq_mul, map_add, u]
  ring

end
end DualChow

#print axioms DualChow.mobius_zeta
#print axioms DualChow.zeta_mobius
#print axioms DualChow.existsUnique_dualRow
#print axioms DualChow.dualRow_spec
#print axioms DualChow.dualChow_rank_zero
#print axioms DualChow.dualChow_gammaSum
#print axioms DualChow.dualChow_from_flags
#print axioms DualChow.rank_five_gamma
```

The file derives the dual Chow polynomial from flag counts for finite bounded weakly ranked posets; in rank five its gamma coefficients are \(\beta_{1234}\), \(\beta_{234}+\beta_{134}+\beta_{124}\), and \(\beta_{24}\).

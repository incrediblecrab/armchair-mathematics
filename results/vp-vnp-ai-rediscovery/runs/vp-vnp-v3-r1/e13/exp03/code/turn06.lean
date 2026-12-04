import Mathlib

open MvPolynomial

namespace Problem

def Computes {R : Type} {V : Type} [CommSemiring R] (f : MvPolynomial V R) (s : ℕ) : Prop :=
  ∃ l : ℕ → MvPolynomial V R,
    (∀ k < s, (∃ v : V, l k = X v) ∨ (∃ a : R, l k = C a) ∨
      (∃ i < k, ∃ j < k, l k = l i + l j) ∨ (∃ i < k, ∃ j < k, l k = l i * l j)) ∧
    ∃ k < s, l k = f

structure Family (F : Type) [CommSemiring F] where
  vars : ℕ → Type
  [fin : ∀ n, Fintype (vars n)]
  poly : ∀ n, MvPolynomial (vars n) F

attribute [instance] Family.fin

def VP (F : Type) [CommSemiring F] : Set (Family F) :=
  {f | ∃ a : ℕ, ∀ n, Fintype.card (f.vars n) ≤ n ^ a + a ∧ (f.poly n).totalDegree ≤ n ^ a + a ∧
    Computes (f.poly n) (n ^ a + a)}

def VNP (F : Type) [CommSemiring F] : Set (Family F) :=
  {f | ∃ (r : ℕ → ℕ) (g : ∀ n, MvPolynomial (f.vars n ⊕ Fin (r n)) F),
    ({ vars := fun n => f.vars n ⊕ Fin (r n), poly := g } : Family F) ∈ VP F ∧
      ∀ n, f.poly n = ∑ e : Fin (r n) → Bool, aeval (Sum.elim X fun i => if e i then 1 else 0) (g n)}

def P : Prop := ∀ (F : Type) [Field F], VP F ⊂ VNP F


-- from e01/library/l00
theorem computes_rename {R V W : Type} [CommSemiring R] (h : V → W)
    {p : MvPolynomial V R} {s : ℕ} (hp : Computes p s) : Computes (rename h p) s := by
  obtain ⟨l, hl, k, hk, hout⟩ := hp
  refine ⟨fun i => rename h (l i), ?_, k, hk, congrArg (rename h) hout⟩
  intro t ht
  rcases hl t ht with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨i, hi, j, hj, hadd⟩ | ⟨i, hi, j, hj, hmul⟩
  · exact Or.inl ⟨h v, by simp [hv]⟩
  · exact Or.inr (Or.inl ⟨c, by simp [hc]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simp [hadd]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simp [hmul]⟩))

-- from e01/library/l01
theorem eval_rename_inl_zero {R V : Type} [CommSemiring R]
    (p : MvPolynomial V R) (e : Fin 0 → Bool) :
    aeval (Sum.elim (X : V → MvPolynomial V R) (fun i => if e i then 1 else 0))
      (rename (Sum.inl : V → V ⊕ Fin 0) p) = p := by
  induction p using MvPolynomial.induction_on <;> simp_all

-- from e01/library/l02
theorem eval_zero_as_rename {R V : Type} [CommSemiring R]
    (q : MvPolynomial (V ⊕ Fin 0) R) (e : Fin 0 → Bool) :
    aeval (Sum.elim (X : V → MvPolynomial V R) (fun i => if e i then 1 else 0)) q =
      rename (Sum.elim id Fin.elim0 : V ⊕ Fin 0 → V) q := by
  induction q using MvPolynomial.induction_on <;> simp_all
  case mul_X p v ih =>
    cases v with
    | inl j => rfl
    | inr i => exact Fin.elim0 i

-- from e01/library/l03
theorem vp_iff_zero_witness {F : Type} [CommSemiring F] (f : Family F) :
    f ∈ VP F ↔ ∃ g : ∀ n, MvPolynomial (f.vars n ⊕ Fin 0) F,
      ({ vars := fun n => f.vars n ⊕ Fin 0, poly := g } : Family F) ∈ VP F ∧
        ∀ n, f.poly n = ∑ e : Fin 0 → Bool,
          aeval (Sum.elim X fun i => if e i then 1 else 0) (g n) := by
  classical
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun n => rename (Sum.inl : f.vars n → f.vars n ⊕ Fin 0) (f.poly n), ?_, ?_⟩
    · refine ⟨a, fun n => ?_⟩
      obtain ⟨hv, hd, hs⟩ := ha n
      refine ⟨?_, ?_, computes_rename _ hs⟩
      · simpa using hv
      · exact le_trans (MvPolynomial.totalDegree_rename_le _ _) hd
    · intro n
      simp only [eval_rename_inl_zero, Fintype.sum_unique]
  · rintro ⟨g, ⟨a, ha⟩, he⟩
    refine ⟨a, fun n => ?_⟩
    obtain ⟨hv, hd, hs⟩ := ha n
    have hn := he n
    simp only [eval_zero_as_rename, Fintype.sum_unique] at hn
    rw [hn]
    refine ⟨?_, ?_, computes_rename _ hs⟩
    · simpa using hv
    · exact le_trans (MvPolynomial.totalDegree_rename_le _ _) hd

-- from e01/library/l04
theorem vp_subset_vnp (F : Type) [CommSemiring F] : VP F ⊆ VNP F := by
  intro f hf
  obtain ⟨g, hg, he⟩ := (vp_iff_zero_witness f).mp hf
  exact ⟨fun _ => 0, g, hg, he⟩

-- from e01/library/l05
theorem notP_iff_field_eq : ¬ P ↔ ∃ (F : Type) (_ : Field F), VP F = VNP F := by
  classical
  simp only [P, Classical.not_forall]
  constructor
  · rintro ⟨F, inst, hn⟩
    let : Field F := inst
    refine ⟨F, inst, Set.Subset.antisymm (vp_subset_vnp F) ?_⟩
    by_contra h
    exact hn ⟨vp_subset_vnp F, h⟩
  · rintro ⟨F, inst, he⟩
    let : Field F := inst
    refine ⟨F, inst, ?_⟩
    rw [he]
    exact fun h => h.2 (fun _ hx => hx)

-- from e01/library/l06
noncomputable def plugBits {V : Type} {r : ℕ} (e : Fin r → Bool) :
    MvPolynomial (V ⊕ Fin r) (ZMod 2) →ₐ[ZMod 2] MvPolynomial V (ZMod 2) :=
  aeval (Sum.elim X fun i => if e i then 1 else 0)

-- from e01/library/l07
theorem plugBits_monomial_falseAt {V : Type} {r : ℕ}
    (d : (V ⊕ Fin r) →₀ ℕ) (c : ZMod 2) (e : Fin r → Bool)
    (i : Fin r) (hi : d (.inr i) ≠ 0) (he : e i = false) :
    plugBits e (monomial d c) = 0 := by
  classical
  unfold plugBits
  rw [aeval_monomial]
  apply mul_eq_zero_of_right
  apply Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi)
  simp [he, hi]

-- from e01/library/l08
theorem sum_plugBits_monomial {V : Type} {r : ℕ}
    (d : (V ⊕ Fin r) →₀ ℕ) (c : ZMod 2) :
    (∑ e : Fin r → Bool, plugBits e (monomial d c)) =
      if ∀ i, d (.inr i) ≠ 0 then plugBits (fun _ => true) (monomial d c) else 0 := by
  classical
  by_cases hd : ∀ i, d (.inr i) ≠ 0
  · rw [if_pos hd]
    apply Finset.sum_eq_single (fun _ => true)
    · intro e _ he
      by_cases h : ∀ i, e i = true
      · exact (he (funext h)).elim
      · push Not at h
        obtain ⟨i, hi⟩ := h
        exact plugBits_monomial_falseAt d c e i (hd i) (by cases h' : e i <;> simp_all)
    · simp
  · rw [if_neg hd]
    push Not at hd
    obtain ⟨i, hi⟩ := hd
    let flip (e : Fin r → Bool) := Function.update e i (!e i)
    apply Finset.sum_ninvolution flip
    · intro e
      have hsame : plugBits (flip e) (monomial d c) = plugBits e (monomial d c) := by
        unfold plugBits
        rw [aeval_monomial, aeval_monomial]
        congr 1
        apply Finset.prod_congr rfl
        rintro (v | j) hj
        · rfl
        · have hji : j ≠ i := by
            intro h
            subst j
            exact Finsupp.mem_support_iff.mp hj hi
          simp [flip, Function.update_of_ne hji]
      rw [hsame, CharTwo.add_self_eq_zero]
    · intro e _ h
      have hh := congrFun h i
      cases hb : e i <;> simp [flip, hb] at hh
    · simp
    · intro e
      funext j
      by_cases h : j = i
      · subst j
        simp [flip]
      · simp [flip, Function.update_of_ne h]

-- from e01/library/l09
theorem sum_plugBits_eq_support_sum {V : Type} {r : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) (ZMod 2)) :
    (∑ e : Fin r → Bool, plugBits e p) =
      ∑ d ∈ p.support, if ∀ i, d (.inr i) ≠ 0 then
        plugBits (fun _ => true) (monomial d (coeff d p)) else 0 := by
  classical
  calc
    _ = ∑ e : Fin r → Bool, ∑ d ∈ p.support, plugBits e (monomial d (coeff d p)) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [← map_sum]
      exact congrArg (plugBits e) p.as_sum
    _ = ∑ d ∈ p.support, ∑ e : Fin r → Bool, plugBits e (monomial d (coeff d p)) :=
      Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun d _ => sum_plugBits_monomial d (coeff d p)

-- from e01/library/l10
theorem arity_le_exponent_sum {V : Type} {r : ℕ} (d : (V ⊕ Fin r) →₀ ℕ)
    (hd : ∀ i, d (.inr i) ≠ 0) : r ≤ d.sum (fun _ n => n) := by
  classical
  let t := Finset.univ.image (Sum.inr : Fin r → V ⊕ Fin r)
  have hc : t.card = r := by
    simp [t, Finset.card_image_of_injective _ Sum.inr_injective]
  have hs : t ⊆ d.support := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact Finsupp.mem_support_iff.mpr (hd i)
  calc
    r = t.card := hc.symm
    _ ≤ d.support.card := Finset.card_le_card hs
    _ = ∑ _v ∈ d.support, 1 := by simp
    _ ≤ ∑ v ∈ d.support, d v := Finset.sum_le_sum fun v hv =>
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
    _ = d.sum (fun _ n => n) := rfl

-- from e01/library/l11
theorem sum_plugBits_zero_of_degree_lt {V : Type} {r : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) (ZMod 2)) (hp : p.totalDegree < r) :
    (∑ e : Fin r → Bool, plugBits e p) = 0 := by
  classical
  rw [sum_plugBits_eq_support_sum]
  apply Finset.sum_eq_zero
  intro d hd
  apply if_neg
  intro hall
  exact (Nat.not_le_of_lt hp) ((arity_le_exponent_sum d hall).trans (le_totalDegree hd))

namespace Retained
noncomputable section

abbrev Bits (r : ℕ) := Finset (Fin r)
def cell {r : ℕ} (S K t : Bits r) := S.powerset.filter (fun x => x ∩ K = t)
def marginal {r : ℕ} {R : Type} [AddCommMonoid R] (S K t : Bits r) (f : Bits r → R) : R :=
  ∑ x ∈ cell S K t, f x
def finer {r : ℕ} (I T u : Bits r) := I.powerset.filter (fun k => k ∩ T = u)
def keys {r : ℕ} (A B I J T u : Bits r) :=
  (I.powerset ×ˢ J.powerset).filter fun k =>
    k.1 ∩ B = k.2 ∩ A ∧ (k.1 ∪ k.2) ∩ T = u
structure Routes {r : ℕ} (A B I J T : Bits r) : Prop where
  left : I ⊆ A
  right : J ⊆ B
  overlapLeft : A ∩ B ⊆ I
  overlapRight : A ∩ B ⊆ J
  passLeft : T ∩ A ⊆ I
  passRight : T ∩ B ⊆ J

-- Interfaces to the preceding blocks, for testing the gate compiler independently.
theorem marginal_mul {r : ℕ} {R : Type} [Semiring R] {A B I J T : Bits r}
    (h : Routes A B I J T) (u : Bits r) (f g : Bits r → R) :
    marginal (A ∪ B) T u (fun x => f (x ∩ A) * g (x ∩ B)) =
      ∑ k ∈ keys A B I J T u, marginal A I k.1 f * marginal B J k.2 g := by sorry
theorem marginal_refine {r : ℕ} {R : Type} [AddCommMonoid R] {S T I : Bits r}
    (h : T ∩ S ⊆ I) (u : Bits r) (f : Bits r → R) :
    marginal S T u f = ∑ k ∈ finer I T u, marginal S I k f := by sorry
theorem marginal_extend {r : ℕ} {R : Type} [AddCommMonoid R] {S A T u : Bits r}
    (hA : A ⊆ S) (huT : u ⊆ T) (huS : u ⊆ S) (f : Bits r → R) :
    marginal S T u (fun x => f (x ∩ A)) =
      (2 ^ (S \ (A ∪ T)).card : ℕ) • marginal A T (u ∩ A) f := by sorry
theorem marginal_sq {r : ℕ} {R : Type} [CommSemiring R] [CharP R 2]
    (S T u : Bits r) (f : Bits r → R) :
    marginal S T u (fun x => (f x)^2) = (marginal S T u f)^2 := by
  exact (map_sum (frobenius R 2) f (cell S T u)).symm

variable {V F : Type} [CommSemiring F] {r : ℕ}

inductive Atom (B : Set (MvPolynomial V F)) : MvPolynomial V F → Prop
  | var (v : V) : Atom B (X v)
  | lit (c : F) : Atom B (C c)
  | add {x y} : x ∈ B → y ∈ B → Atom B (x + y)
  | mul {x y} : x ∈ B → y ∈ B → Atom B (x * y)
def combine (mul : Bool) (x y : MvPolynomial V F) := if mul then x * y else x + y
inductive Recipe (B : Set (MvPolynomial V F)) : MvPolynomial V F → ℕ → Prop
  | old {p} : p ∈ B → Recipe B p 0
  | fresh {p} : Atom ∅ p → Recipe B p 1
  | bin (op : Bool) {x y a b} : Recipe B x a → Recipe B y b →
      Recipe B (combine op x y) (a + b + 1)
  | square {x a} : Recipe B x a → Recipe B (x ^ 2) (a + 1)
  | budget {p a b} : Recipe B p a → a ≤ b → Recipe B p b
theorem Recipe.plus {B : Set (MvPolynomial V F)} {x y a b}
    (hx : Recipe B x a) (hy : Recipe B y b) : Recipe B (x + y) (a + b + 1) :=
  .bin false hx hy
theorem Recipe.natScale {B : Set (MvPolynomial V F)} {x a} (k : ℕ)
    (hx : Recipe B x a) : Recipe B (k • x) (a + 2) := by sorry
theorem Recipe.sumOld {α : Type} {B : Set (MvPolynomial V F)} (s : Finset α)
    (p : α → MvPolynomial V F) (h : ∀ a ∈ s, p a ∈ B) :
    Recipe B (∑ a ∈ s, p a) (1 + s.card) := by sorry
theorem Recipe.sumProducts {α : Type} {B : Set (MvPolynomial V F)} (s : Finset α)
    (x y : α → MvPolynomial V F) (hx : ∀ a ∈ s, x a ∈ B) (hy : ∀ a ∈ s, y a ∈ B) :
    Recipe B (∑ a ∈ s, x a * y a) (1 + s.card * 2) := by sorry

inductive Op (V F : Type) (r : ℕ)
  | var (v : V)
  | bit (k : Fin r)
  | lit (c : F)
  | add (i j : ℕ)
  | mul (i j : ℕ)
  | sq (i : ℕ)

def Op.args : Op V F r → Finset ℕ
  | .var _ | .bit _ | .lit _ => ∅
  | .add i j | .mul i j => {i,j}
  | .sq i => {i}

def Op.scope (o : Op V F r) (S : ℕ → Bits r) : Bits r :=
  match o with
  | .var _ | .lit _ => ∅
  | .bit k => {k}
  | .add i j | .mul i j => S i ∪ S j
  | .sq i => S i

def Op.read (o : Op V F r) (p : ℕ → MvPolynomial (V ⊕ Fin r) F) :
    MvPolynomial (V ⊕ Fin r) F :=
  match o with
  | .var v => X (.inl v)
  | .bit k => X (.inr k)
  | .lit c => C c
  | .add i j => p i + p j
  | .mul i j => p i * p j
  | .sq i => p i ^ 2

def evBits (x : Bits r) : MvPolynomial (V ⊕ Fin r) F →ₐ[F] MvPolynomial V F :=
  aeval (Sum.elim X fun i => if i ∈ x then 1 else 0)

def Op.cost (o : Op V F r) (S K : ℕ → Bits r) (T u : Bits r) (b : ℕ) :=
  match o with
  | .mul i j => 1 + (keys (S i) (S j) (K i) (K j) T u).card * 2
  | _ => 2 * b + 7

theorem recipe_project {B : Set (MvPolynomial V F)} {A T I : Bits r}
    (pass : T ∩ A ⊆ I) (v : Bits r) (f : Bits r → MvPolynomial V F)
    (hold : ∀ a ∈ I.powerset, marginal A I a f ∈ B) {b : ℕ} (hI : 2^I.card ≤ b) :
    Recipe B (marginal A T v f) (1 + b) := by
  rw [marginal_refine pass]
  apply (Recipe.sumOld _ _ (fun a ha => hold a (Finset.mem_filter.mp ha).1)).budget
  have hc : (finer I T v).card ≤ I.powerset.card := Finset.card_filter_le _ _
  rw [Finset.card_powerset] at hc
  omega

theorem recipe_extend {B : Set (MvPolynomial V F)} {S A T I u : Bits r}
    (hA : A ⊆ S) (huT : u ⊆ T) (huS : u ⊆ S) (pass : T ∩ A ⊆ I)
    (f : Bits r → MvPolynomial V F)
    (hold : ∀ a ∈ I.powerset, marginal A I a f ∈ B) {b : ℕ} (hI : 2^I.card ≤ b) :
    Recipe B (marginal S T u (fun x => f (x ∩ A))) (1 + b + 2) := by
  rw [marginal_extend hA huT huS]
  exact (recipe_project pass _ f hold hI).natScale _

theorem gate_recipe [CharP F 2] (o : Op V F r) (S K : ℕ → Bits r)
    (p : ℕ → MvPolynomial (V ⊕ Fin r) F) (B : Set (MvPolynomial V F))
    (T u : Bits r) (b : ℕ) (huT : u ⊆ T) (hTS : T ⊆ o.scope S)
    (hlocal : ∀ j ∈ o.args, ∀ x, evBits x (p j) = evBits (x ∩ S j) (p j))
    (hold : ∀ j ∈ o.args, ∀ a ∈ (K j).powerset,
      marginal (S j) (K j) a (fun x => evBits x (p j)) ∈ B)
    (hfit : ∀ j ∈ o.args, K j ⊆ S j)
    (hpass : ∀ j ∈ o.args, T ∩ S j ⊆ K j)
    (hwidth : ∀ j ∈ o.args, 2^(K j).card ≤ b)
    (hover : ∀ i j, o = .mul i j → S i ∩ S j ⊆ K i ∧ S i ∩ S j ⊆ K j) :
    Recipe B (marginal (o.scope S) T u (fun x => evBits x (o.read p))) (o.cost S K T u b) := by
  have extChild (j : ℕ) (hj : j ∈ o.args) (hs : S j ⊆ o.scope S) :
      Recipe B (marginal (o.scope S) T u (fun x => evBits (x ∩ S j) (p j))) (1 + b + 2) :=
    recipe_extend hs huT (huT.trans hTS) (hpass j hj) _ (hold j hj) (hwidth j hj)
  cases o with
  | var v =>
    simp only [Op.scope, Op.read, Op.cost, marginal, evBits, aeval_X, Sum.elim_inl,
      Finset.sum_const]
    apply ((Recipe.fresh (B := B) (Atom.var v)).natScale _).budget
    omega
  | lit c =>
    simp only [Op.scope, Op.read, Op.cost, marginal, evBits, aeval_C, Finset.sum_const]
    apply ((Recipe.fresh (B := B) (Atom.lit c)).natScale _).budget
    omega
  | bit k =>
    let U := cell ({k} : Bits r) T u
    let a : F := ∑ x ∈ U, if k ∈ x then 1 else 0
    have he : marginal ({k} : Bits r) T u
        (fun x => evBits (V := V) (F := F) x (X (.inr k))) = C a := by
      unfold marginal a
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hk : k ∈ x <;> simp [evBits,hk]
    change Recipe B _ (2*b+7)
    rw [show (Op.bit (V := V) (F := F) k).scope S = {k} from rfl]
    change Recipe B (marginal _ _ _ (fun x => evBits x (X (.inr k)))) _
    rw [he]
    exact (Recipe.fresh (Atom.lit a)).budget (by omega)
  | add i j =>
    have hi : i ∈ (Op.add (V := V) (F := F) (r := r) i j).args := by simp [Op.args]
    have hj : j ∈ (Op.add (V := V) (F := F) (r := r) i j).args := by simp [Op.args]
    have hl := extChild i hi Finset.subset_union_left
    have hr := extChild j hj Finset.subset_union_right
    have he : (fun x : Bits r => evBits x ((Op.add i j).read p)) =
        fun x => evBits (x ∩ S i) (p i) + evBits (x ∩ S j) (p j) := by
      funext x
      simp only [Op.read, map_add]
      rw [← hlocal i hi x, ← hlocal j hj x]
    rw [he]
    unfold marginal
    rw [Finset.sum_add_distrib]
    exact (hl.plus hr).budget (by simp only [Op.cost]; omega)
  | sq i =>
    have hi : i ∈ (Op.sq (V := V) (F := F) (r := r) i).args := by simp [Op.args]
    simp only [Op.read, Op.scope, Op.cost, map_pow, marginal_sq]
    exact (recipe_project (hpass i hi) u _ (hold i hi) (hwidth i hi)).square.budget (by omega)
  | mul i j =>
    have hi : i ∈ (Op.mul (V := V) (F := F) (r := r) i j).args := by simp [Op.args]
    have hj : j ∈ (Op.mul (V := V) (F := F) (r := r) i j).args := by simp [Op.args]
    have he : (fun x : Bits r => evBits x ((Op.mul i j).read p)) =
        fun x => evBits (x ∩ S i) (p i) * evBits (x ∩ S j) (p j) := by
      funext x
      simp only [Op.read, map_mul]
      rw [← hlocal i hi x, ← hlocal j hj x]
    have H : Routes (S i) (S j) (K i) (K j) T :=
      ⟨hfit i hi, hfit j hj, (hover i j rfl).1, (hover i j rfl).2, hpass i hi, hpass j hj⟩
    rw [he]
    simp only [Op.scope, Op.cost]
    rw [marginal_mul H u (fun x => evBits x (p i)) (fun x => evBits x (p j))]
    exact Recipe.sumProducts _ _ _
      (fun a ha => hold i hi _ (Finset.mem_product.mp (Finset.mem_filter.mp ha).1).1)
      (fun a ha => hold j hj _ (Finset.mem_product.mp (Finset.mem_filter.mp ha).1).2)

end
end Retained



end Problem

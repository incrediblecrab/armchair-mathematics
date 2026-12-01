```lean
import Mathlib

noncomputable section

open scoped BigOperators Classical
open Module

namespace FamilyFlags

/-- Integer-valued cardinality lets the two deleted hyperplane rows be
subtracted in exactly the ring used by the verifier. -/
def card (X : Type*) : ℤ := Nat.card X

private theorem card_congr {X Y : Type*} (e : X ≃ Y) : card X = card Y :=
  congrArg (fun n : ℕ => (n : ℤ)) (Nat.card_congr e)

private theorem card_prod (X Y : Type*) : card (X × Y) = card X * card Y := by
  simp only [card, Nat.card_prod, Nat.cast_mul]

private theorem card_sigma {I : Type*} [Fintype I] (D : I → Type*)
    [∀ i, Finite (D i)] : card (Σ i, D i) = ∑ i, card (D i) := by
  classical
  letI (i : I) : Fintype (D i) := Fintype.ofFinite _
  simp only [card, Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.cast_sum]

private theorem uniform {I : Type*} [Finite I] (D : I → Type*)
    [∀ i, Finite (D i)] (a : ℤ) (h : ∀ i, card (D i) = a) :
    card (Σ i, D i) = card I * a := by
  classical
  letI : Fintype I := Fintype.ofFinite _
  rw [card_sigma]
  calc
    _ = ∑ _i : I, a := Finset.sum_congr rfl fun i _ => h i
    _ = _ := by simp [card, Nat.card_eq_fintype_card]

private theorem complement {X : Type*} [Finite X] (P : X → Prop) :
    card {x // ¬ P x} = card X - card {x // P x} := by
  classical
  let e : ({x // P x} ⊕ {x // ¬ P x}) ≃ X :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun x => if h : P x then .inl ⟨x,h⟩ else .inr ⟨x,h⟩
      left_inv := by rintro (⟨x,h⟩ | ⟨x,h⟩) <;> simp [h]
      right_inv := by intro x; by_cases h : P x <;> simp [h] }
  have h := card_congr e
  simp only [card, Nat.card_sum, Nat.cast_add] at h ⊢
  omega

/- The arithmetic side is the stage-1 recurrence, not a definition in
terms of cardinalities of subspaces or of flags. -/

def gaussian (q : ℕ) : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | d + 1, i + 1 =>
    gaussian q d i + (q : ℤ) ^ (i + 1) * gaussian q d (i + 1)

def binom (n k : ℕ) : ℤ := (n.descFactorial k / k.factorial : ℕ)

private theorem binom_eq (n k : ℕ) : binom n k = (n.choose k : ℤ) := by
  unfold binom
  apply congrArg (fun a : ℕ => (a : ℤ))
  first
  | exact (Nat.choose_eq_descFactorial_div_factorial ..).symm
  | rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_comm,
      Nat.mul_div_cancel _ (Nat.factorial_pos _)]
  | symm; exact?

def productFlags (q : ℕ) : List ℕ → ℕ → ℕ → ℤ
  | [], _, _ => 1
  | s :: rs, d, t =>
    ((List.range (s+1)).map fun i =>
      gaussian q d i * binom t (s-i) * productFlags q rs i (s-i)).sum

private theorem fin_list_sum (n : ℕ) (f : ℕ → ℤ) :
    (∑ i : Fin n, f i.val) = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, List.range_succ, List.map_append, List.sum_append]
    simpa using congrArg (fun z : ℤ => z + f n) ih

private theorem product_step (q s : ℕ) (rs : List ℕ) (d t : ℕ) :
    productFlags q (s :: rs) d t =
      ∑ i : Fin (s+1), gaussian q d i * binom t (s-i.val) *
        productFlags q rs i (s-i.val) :=
  (fin_list_sum _ _).symm

def sixRows (q : ℕ) (rs : List ℕ) : ℤ :=
  let m := q ^ 4
  let b := (q : ℤ) ^ 16
  let N := gaussian q 8
  let A := productFlags q rs
  (N 4 - b) * A 4 0 + b * A 4 1 +
    ((m : ℤ) * N 3 - b * gaussian q 4 3) * A 3 1 +
    N 2 * binom m 2 * A 2 2 + N 1 * binom m 3 * A 1 3 +
    binom m 4 * A 0 4

def flagCount (q : ℕ) : List ℕ → ℤ
  | [] => 1
  | s :: rs =>
    if s = 4 then sixRows q rs else productFlags q (s :: rs) 8 (q^4)

/- Count independent ordered frames in two ways. Only dimensions 0 through
8 and frame lengths 0 through 4 enter the flag enumeration. The bounded
polynomial identity below is symbolic in q. -/

private def draws (q : ℤ) (d : ℕ) : ℕ → ℕ → ℤ
  | 0, _ => 1
  | k+1, r => (q^d - q^r) * draws q d k (r+1)

private theorem draws_pos {q : ℤ} (hq : 1 < q) (d k r : ℕ) (h : r+k ≤ d) :
    0 < draws q d k r := by
  induction k generalizing r with
  | zero => exact zero_lt_one
  | succ k ih =>
    exact mul_pos (sub_pos.mpr ((pow_right_strictMono₀ hq) (by omega : r < d)))
      (ih (r+1) (by omega))

set_option maxHeartbeats 0 in
private theorem frame_identity (q d k : ℕ) (hd : d ≤ 8) (hk : k ≤ 4) :
    draws q d k 0 = gaussian q d k * draws q k k 0 := by
  interval_cases d <;> interval_cases k <;> norm_num [draws, gaussian] <;> ring

section Subspace

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

private instance finiteSubmodules [Finite V] : Finite (Submodule F V) :=
  Finite.of_injective (fun U : Submodule F V => (U : Set V)) SetLike.coe_injective

abbrev Subs (H : Submodule F V) (k : ℕ) :=
  {U : Submodule F V // U ≤ H ∧ Module.finrank F U = k}

private def grow (U : Submodule F V) (v : V) := U ⊔ Submodule.span F {v}

private theorem grow_le {U H : Submodule F V} (h : U ≤ H) {v : V} (hv : v ∈ H) :
    grow U v ≤ H := by
  refine sup_le h (Submodule.span_le.mpr ?_)
  intro x hx
  have he : x = v := hx
  exact he.symm ▸ hv

private theorem grow_dim [FiniteDimensional F V] {U : Submodule F V} {v : V}
    (hv : v ∉ U) : Module.finrank F (grow U v) = Module.finrank F U + 1 := by
  classical
  let L : Submodule F V := Submodule.span F {v}
  have hv0 : v ≠ 0 := by rintro rfl; exact hv U.zero_mem
  have hL : Module.finrank F L = 1 := by
    change Module.finrank F ↥(Submodule.span F ({v} : Set V)) = 1
    first | exact finrank_span_singleton F hv0 | exact finrank_span_singleton hv0 | exact?
  have hI : U ⊓ L = ⊥ := by
    refine le_antisymm ?_ bot_le
    intro x hx
    have hu : x ∈ U := hx.1
    have hl : x ∈ Submodule.span F ({v} : Set V) := hx.2
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hl
    have he : a • v = x := by first | exact ha | exact ha.symm
    by_cases h : a = 0
    · have hx0 : x = 0 := by simpa only [h, zero_smul] using he.symm
      exact hx0.symm ▸ (⊥ : Submodule F V).zero_mem
    · rw [← he] at hu
      have hh := U.smul_mem a⁻¹ hu
      exact (hv (by simpa [smul_smul, h] using hh)).elim
  have hd : Module.finrank F ↥(U ⊔ L : Submodule F V) +
        Module.finrank F ↥(U ⊓ L : Submodule F V) =
      Module.finrank F U + Module.finrank F L := by
    first | exact Submodule.finrank_sup_add_finrank_inf_eq U L | exact?
  rw [hI, hL] at hd
  simpa only [grow, L, finrank_bot, Nat.add_zero] using hd

private def Tuples (V : Type) : ℕ → Type
  | 0 => PUnit
  | k+1 => V × Tuples V k

private instance [Finite V] (k : ℕ) : Finite (Tuples V k) := by
  induction k with
  | zero => change Finite PUnit; infer_instance
  | succ k ih =>
    change Finite (V × Tuples V k)
    letI : Finite (Tuples V k) := ih
    infer_instance

private def finish : (k : ℕ) → Submodule F V → Tuples V k → Submodule F V
  | 0, U, _ => U
  | k+1, U, l => finish k (grow U l.1) l.2

private def good : (k : ℕ) → Submodule F V → Tuples V k → Prop
  | 0, _, _ => True
  | k+1, U, l => l.1 ∉ U ∧ good k (grow U l.1) l.2

private theorem le_finish : ∀ (k : ℕ) (U : Submodule F V) (l : Tuples V k),
    U ≤ finish k U l
  | 0, _, _ => le_rfl
  | k+1, U, l =>
    (show U ≤ grow U l.1 from le_sup_left).trans (le_finish k _ l.2)

private theorem finish_dim [FiniteDimensional F V] :
    ∀ (k : ℕ) (U : Submodule F V) (l : Tuples V k), good k U l →
      Module.finrank F (finish k U l) = Module.finrank F U + k
  | 0, U, _, _ => (Nat.add_zero _).symm
  | k+1, U, l, h => by
    change Module.finrank F (finish k (grow U l.1) l.2) = _
    rw [finish_dim k _ _ h.2, grow_dim h.1] <;> omega

private abbrev Words (k : ℕ) (U H : Submodule F V) :=
  {l : Tuples V k // good k U l ∧ finish k U l ≤ H}

private def wordCons (k : ℕ) (U H : Submodule F V) :
    (Σ v : {v : V // v ∈ H ∧ v ∉ U}, Words k (grow U v.val) H) ≃ Words (k+1) U H where
  toFun w := ⟨(w.1.val,w.2.val), ⟨w.1.2.2,w.2.2.1⟩, w.2.2.2⟩
  invFun w := by
    have hv : w.val.1 ∈ grow U w.val.1 :=
      (show Submodule.span F {w.val.1} ≤ grow U w.val.1 from le_sup_right)
        (Submodule.subset_span (by simp))
    have hle : grow U w.val.1 ≤ H := (le_finish k _ w.val.2).trans w.2.2
    exact ⟨⟨w.val.1, hle hv, w.2.1.1⟩, w.val.2, w.2.1.2, w.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype F] [Fintype V] [FiniteDimensional F V]

private theorem vector_choices {U H : Submodule F V} (h : U ≤ H) :
    card {v : V // v ∈ H ∧ v ∉ U} =
      (Fintype.card F : ℤ) ^ Module.finrank F H -
      (Fintype.card F : ℤ) ^ Module.finrank F U := by
  classical
  let P : H → Prop := fun v => v.val ∈ U
  let e : {v : V // v ∈ H ∧ v ∉ U} ≃ {v : H // ¬ P v} :=
    { toFun := fun v => ⟨⟨v.val,v.2.1⟩,v.2.2⟩
      invFun := fun v => ⟨v.val.val,v.val.2,v.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  let eU : {v : H // P v} ≃ U :=
    { toFun := fun v => ⟨v.val.val,v.2⟩
      invFun := fun v => ⟨⟨v.val,h v.2⟩,v.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  have c (Z : Submodule F V) : card Z = (Fintype.card F : ℤ) ^ Module.finrank F Z := by
    have hc : Fintype.card Z = Fintype.card F ^ Module.finrank F Z :=
      Module.card_eq_pow_finrank
    simp only [card, Nat.card_eq_fintype_card, hc, Nat.cast_pow]
  rw [card_congr e, complement P, card_congr eU, c, c]

private theorem word_card (k : ℕ) (U H : Submodule F V) (h : U ≤ H) :
    card (Words k U H) =
      draws (Fintype.card F) (Module.finrank F H) k (Module.finrank F U) := by
  induction k generalizing U with
  | zero =>
    let e : Words 0 U H ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨PUnit.unit,trivial,h⟩
        left_inv := by rintro ⟨⟨⟩,_⟩; rfl
        right_inv _ := rfl }
    rw [card_congr e]
    simp [card, draws]
  | succ k ih =>
    rw [← card_congr (wordCons k U H)]
    let a := draws (Fintype.card F) (Module.finrank F H) k (Module.finrank F U + 1)
    rw [uniform _ a (by
      intro v
      exact (ih (grow U v.val) (grow_le h v.2.1)).trans
        (congrArg (draws (Fintype.card F) (Module.finrank F H) k) (grow_dim v.2.2)))]
    rw [vector_choices h]
    rfl

private def wordPartition (k : ℕ) (H : Submodule F V) :
    (Σ S : Subs H k, Words k ⊥ S.val) ≃ Words k ⊥ H where
  toFun w := ⟨w.2.val, w.2.2.1, w.2.2.2.trans w.1.2.1⟩
  invFun w :=
    ⟨⟨finish k (⊥ : Submodule F V) w.val, w.2.2, by
        simpa using finish_dim k (⊥ : Submodule F V) w.val w.2.1⟩,
      ⟨w.val,w.2.1,le_rfl⟩⟩
  left_inv := by
    rintro ⟨⟨S,hSH,hS⟩,⟨l,hl,he⟩⟩
    have hd : Module.finrank F (finish k (⊥ : Submodule F V) l) = k := by
      simpa using finish_dim k (⊥ : Submodule F V) l hl
    have eqS : finish k (⊥ : Submodule F V) l = S :=
      Submodule.eq_of_le_of_finrank_le he (by omega)
    subst S
    rfl
  right_inv _ := rfl

theorem subspace_count (H : Submodule F V) (k : ℕ)
    (hd : Module.finrank F H ≤ 8) (hk : k ≤ 4) :
    card (Subs H k) = gaussian (Fintype.card F) (Module.finrank F H) k := by
  let q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  have h : card (Subs H k) * draws q k k 0 = draws q (Module.finrank F H) k 0 := calc
    _ = card (Σ S : Subs H k, Words k ⊥ S.val) :=
      (uniform _ _ (fun S : Subs H k => by
        simpa [q, S.2.2] using word_card k (⊥ : Submodule F V) S.val bot_le)).symm
    _ = card (Words k ⊥ H) := card_congr (wordPartition k H)
    _ = _ := by simpa [q] using word_card k (⊥ : Submodule F V) H bot_le
  exact mul_right_cancel₀
    (draws_pos (by exact_mod_cast hq : (1 : ℤ) < q) k k 0 (by omega)).ne'
    (h.trans (frame_identity q _ k hd hk))

end Subspace

private def members {T : Type} [Fintype T] (A : Set T) : Finset T := A.toFinset

@[simp] private theorem mem_members {T : Type} [Fintype T] {A : Set T} {x : T} :
    x ∈ members A ↔ x ∈ A := by simp [members]

@[simp] private theorem coe_members {T : Type} [Fintype T] (A : Set T) :
    (members A : Set T) = A := Set.ext fun _ => mem_members

@[simp] private theorem members_coe {T : Type} [Fintype T] (a : Finset T) :
    members (a : Set T) = a := Finset.ext fun _ => mem_members

private theorem members_card {T : Type} [Fintype T] (A : Set T) :
    (members A).card = A.ncard := by
  calc
    _ = (members A : Set T).ncard := by simp only [Set.ncard_coe_finset]
    _ = A.ncard := congrArg Set.ncard (coe_members A)

private theorem subset_count {T : Type} [Fintype T] (A : Set T) (j : ℕ) :
    card {B : Set T // B ⊆ A ∧ B.ncard = j} = binom A.ncard j := by
  let S := (members A).powersetCard j
  let e : {B : Set T // B ⊆ A ∧ B.ncard = j} ≃ ↥S :=
    { toFun := fun B => ⟨members B.val, Finset.mem_powersetCard.mpr
        ⟨fun _ hx => mem_members.mpr (B.2.1 (mem_members.mp hx)),
          (members_card _).trans B.2.2⟩⟩
      invFun := fun s => by
        have h := Finset.mem_powersetCard.mp (show s.val ∈ (members A).powersetCard j from s.2)
        exact ⟨(s.val : Set T), fun _ hx => mem_members.mp (h.1 hx),
          by simpa only [Set.ncard_coe_finset] using h.2⟩
      left_inv B := Subtype.ext (coe_members B.val)
      right_inv s := Subtype.ext (members_coe s.val) }
  rw [card_congr e, binom_eq]
  simp only [card, Nat.card_eq_fintype_card, Fintype.card_coe, S,
    Finset.card_powersetCard, members_card]

abbrev Box (F V T : Type) [Field F] [AddCommGroup V] [Module F V] :=
  Submodule F V × Set T

def wt (F : Type) {V T : Type} [Field F] [AddCommGroup V] [Module F V]
    (x : Box F V T) := Module.finrank F x.1 + x.2.ncard

abbrev Cell (F V T : Type) [Field F] [AddCommGroup V] [Module F V] (i j : ℕ) :=
  {x : Box F V T // Module.finrank F x.1 = i ∧ x.2.ncard = j}

abbrev Below {F V T : Type} [Field F] [AddCommGroup V] [Module F V]
    (z : Box F V T) (i j : ℕ) := {x : Cell F V T i j // x.val ≤ z}

private theorem below_count {F V T : Type} [Field F] [AddCommGroup V] [Module F V]
    [Fintype F] [Fintype V] [FiniteDimensional F V] [Fintype T]
    (z : Box F V T) (i j : ℕ) (hd : Module.finrank F z.1 ≤ 8) (hi : i ≤ 4) :
    card (Below z i j) =
      gaussian (Fintype.card F) (Module.finrank F z.1) i * binom z.2.ncard j := by
  let e : Below z i j ≃ Subs z.1 i × {A : Set T // A ⊆ z.2 ∧ A.ncard = j} :=
    { toFun := fun x => (⟨x.val.val.1,x.2.1,x.val.2.1⟩, ⟨x.val.val.2,x.2.2,x.val.2.2⟩)
      invFun := fun ⟨U,A⟩ => ⟨⟨(U.val,A.val),U.2.2,A.2.2⟩,U.2.1,A.2.1⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [card_congr e, card_prod, subspace_count _ _ hd hi, subset_count]

/- The stage-3 intersection presentation. The enumeration below counts
chains of fixed points of the hull, not chains of hyperplane labels. -/

def hull {L : Type} [CompleteLattice L] (G : L → Prop) (x : L) :=
  sInf {z | G z ∧ x ≤ z}

private theorem extensive {L : Type} [CompleteLattice L] (G : L → Prop) (x : L) :
    x ≤ hull G x := le_sInf fun _ hz => hz.2

private theorem fixed_gen {L : Type} [CompleteLattice L] (G : L → Prop) {x : L}
    (h : G x) : hull G x = x :=
  le_antisymm (sInf_le (show x ∈ {z | G z ∧ x ≤ z} from ⟨h,le_rfl⟩)) (extensive G x)

abbrev Params (K : Type) := K × K × K × K

def value {K : Type} [Field K] (q : ℕ) (c : Params K) (t : K) :=
  c.2.1*t + c.2.2.1*t^q + c.2.2.2*t^(q^2) + c.1*t^(q^3)

section Geometry

variable (F K : Type) [Field F] [Fintype F] [Field K] [Algebra F K]

abbrev Ambient := Box F (K × K) K

def block (c : Params K) : Ambient F K :=
  (Submodule.span F (Set.range fun t : K => (t,value (Fintype.card F) c t)), {c.1})

def generator (x : Ambient F K) : Prop :=
  wt F x < 4 ∨ (wt F x = 4 ∧ ¬ ∃ c, x ≤ block F K c) ∨ ∃ c, x = block F K c

abbrev Flat := {x : Ambient F K // hull (generator F K) x = x}

def roof : Flat F K := ⟨⊤, top_unique (extensive _ _)⟩

def flatRank (x : Flat F K) := if x.val = ⊤ then 5 else min 4 (wt F x.val)

private def lowFlat (x : Ambient F K) (h : wt F x < 4) : Flat F K :=
  ⟨x, fixed_gen _ (Or.inl h : generator F K x)⟩

private def blockFlat (c : Params K) : Flat F K :=
  ⟨block F K c, fixed_gen (generator F K) (Or.inr (Or.inr ⟨c,rfl⟩))⟩

end Geometry

private def frobIter (E : Type) [Field E] (p : ℕ) [Fact p.Prime] [CharP E p] :
    ℕ → E →+* E
  | 0 => RingHom.id E
  | n+1 => (frobenius E p).comp (frobIter E p n)

private theorem frobIter_apply (E : Type) [Field E] (p : ℕ) [Fact p.Prime] [CharP E p]
    (n : ℕ) (x : E) : frobIter E p n x = x^(p^n) := by
  induction n with
  | zero => simp [frobIter]
  | succ n ih =>
    change (frobIter E p n x)^p = _
    rw [ih, pow_succ p, pow_mul]

section Graph

variable (F K : Type) [Field F] [Fintype F] [Field K] [Algebra F K]
  (p n : ℕ) [Fact p.Prime] [CharP K p] (hq : Fintype.card F = p^n)
include hq

private def linearPower (i : ℕ) : K →ₗ[F] K where
  toFun t := t^(Fintype.card F ^ i)
  map_add' x y := by
    simpa only [frobIter_apply, hq, ← pow_mul] using (frobIter K p (n*i)).map_add x y
  map_smul' c x := by
    have hc : (algebraMap F K c) ^ Fintype.card F = algebraMap F K c := by
      simpa only [← map_pow] using congrArg (algebraMap F K) (FiniteField.pow_card c)
    have h (j : ℕ) : (algebraMap F K c) ^ (Fintype.card F ^ j) = algebraMap F K c := by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ (Fintype.card F) j, pow_mul, ih, hc]
    simp only [RingHom.id_apply, Algebra.smul_def, mul_pow, h]

private def graphLinear (c : Params K) : K →ₗ[F] K × K :=
  (LinearMap.id : K →ₗ[F] K).prod
    (c.2.1 • (LinearMap.id : K →ₗ[F] K) + c.2.2.1 • linearPower F K p n hq 1 +
      c.2.2.2 • linearPower F K p n hq 2 + c.1 • linearPower F K p n hq 3)

private theorem graph_apply (c : Params K) (t : K) :
    graphLinear F K p n hq c t = (t,value (Fintype.card F) c t) := by
  change (t,c.2.1*t + c.2.2.1*t^(Fintype.card F ^ 1) +
    c.2.2.2*t^(Fintype.card F ^ 2) + c.1*t^(Fintype.card F ^ 3)) = _
  rw [pow_one]
  rfl

private theorem block_range (c : Params K) :
    (block F K c).1 = (graphLinear F K p n hq c).range := by
  let f := graphLinear F K p n hq c
  have he : (Set.range fun t : K => (t,value (Fintype.card F) c t)) =
      (f.range : Set (K × K)) := by
    change _ = Set.range (fun t : K => graphLinear F K p n hq c t)
    simp only [graph_apply]
  change Submodule.span F _ = f.range
  rw [he]
  exact Submodule.span_eq f.range

private theorem block_mem (c : Params K) (x y : K) :
    (x,y) ∈ (block F K c).1 ↔ y = value (Fintype.card F) c x := by
  rw [block_range F K p n hq]
  constructor
  · rintro ⟨t,ht⟩
    rw [graph_apply] at ht
    have he : t = x := congrArg Prod.fst ht
    subst x
    exact (congrArg Prod.snd ht).symm
  · intro h
    exact ⟨x, by rw [graph_apply,h]⟩

private theorem block_dimension (c : Params K) :
    Module.finrank F (block F K c).1 = Module.finrank F K := by
  rw [block_range F K p n hq]
  have hi : Function.Injective (graphLinear F K p n hq c) :=
    fun _ _ h => congrArg Prod.fst h
  exact (LinearEquiv.ofInjective _ hi).finrank_eq.symm

end Graph

section Polynomials

open Polynomial

variable {K : Type} [Field K]

private def poly (q : ℕ) (c : Params K) : Polynomial K :=
  monomial 1 c.2.1 + monomial q c.2.2.1 +
    monomial (q^2) c.2.2.2 + monomial (q^3) c.1

private theorem poly_eval (q : ℕ) (c : Params K) (t : K) :
    (poly q c).eval t = value q c t := by simp [poly,value,eval_monomial]

private theorem poly_injective {q : ℕ} (hq : 1 < q) :
    Function.Injective (poly (K := K) q) := by
  have h₂ : q < q^2 := by
    simpa only [pow_one] using (pow_right_strictMono₀ hq) (by decide : 1 < 2)
  have h₃ : q^2 < q^3 := (pow_right_strictMono₀ hq) (by decide)
  have h₁₂ := hq.trans h₂
  have h₁₃ := h₁₂.trans h₃
  have h₂₃ := h₂.trans h₃
  rintro ⟨a,u,v,w⟩ ⟨b,i,j,k⟩ h
  have hc (r : ℕ) := congrArg (fun f : Polynomial K => f.coeff r) h
  have ha := hc (q^3)
  have hu := hc 1
  have hv := hc q
  have hw := hc (q^2)
  simp [poly, coeff_monomial, hq.ne, hq.ne', h₂.ne, h₂.ne', h₃.ne, h₃.ne',
    h₁₂.ne, h₁₂.ne', h₁₃.ne, h₁₃.ne', h₂₃.ne, h₂₃.ne'] at ha hu hv hw
  exact Prod.ext ha (Prod.ext hu (Prod.ext hv hw))

private theorem diff_degree {q D : ℕ} {c d : Params K}
    (h₁ : 1 ≤ D) (h₂ : q ≤ D) (h₃ : q^2 ≤ D) (h₄ : q^3 ≤ D ∨ c.1 = d.1) :
    (poly q c - poly q d).natDegree ≤ D := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro r hr
  have h1r := (lt_of_le_of_lt h₁ hr).ne
  have hqr := (lt_of_le_of_lt h₂ hr).ne
  have h2r := (lt_of_le_of_lt h₃ hr).ne
  rcases h₄ with h | h
  · have h3r := (lt_of_le_of_lt h hr).ne
    simp [poly, coeff_monomial, h1r, hqr, h2r, h3r]
  · simp [poly, coeff_monomial, h1r, hqr, h2r, h]

private theorem root_bound {I : Type} [Fintype I] {P : Polynomial K} (hp : P ≠ 0)
    (f : I → K) (hf : Function.Injective f) (h : ∀ i, P.eval (f i) = 0) :
    Fintype.card I ≤ P.natDegree := by
  let s := (Finset.univ : Finset I).map ⟨f,hf⟩
  have hs : s ⊆ P.roots.toFinset := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ht
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (h i))
  calc
    _ = s.card := by simp [s]
    _ ≤ _ := Finset.card_le_card hs
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ _ := Polynomial.card_roots' _

end Polynomials

section Classification

variable (F K : Type) [Field F] [Fintype F] [Field K] [Algebra F K]
  [Fintype K] [FiniteDimensional F K]

private theorem quartic_card (hd : Module.finrank F K = 4) :
    Fintype.card K = Fintype.card F ^ 4 := by
  simpa only [hd] using (Module.card_eq_pow_finrank :
    Fintype.card K = Fintype.card F ^ Module.finrank F K)

private theorem top_dim (hd : Module.finrank F K = 4) :
    Module.finrank F (⊤ : Ambient F K).1 = 8 := by
  change Module.finrank F (⊤ : Submodule F (K × K)) = 8
  simp [Module.finrank_prod, hd]

private theorem dim_bound (hd : Module.finrank F K = 4) (x : Ambient F K) :
    Module.finrank F x.1 ≤ 8 :=
  (Submodule.finrank_mono (show x.1 ≤ (⊤ : Ambient F K).1 from le_top)).trans_eq
    (top_dim F K hd)

private theorem params_card (hd : Module.finrank F K = 4) :
    card (Params K) = (Fintype.card F : ℤ)^16 := by
  simp only [card, Params, Nat.card_eq_fintype_card, Fintype.card_prod,
    quartic_card F K hd, Nat.cast_mul, Nat.cast_pow]
  ring

private theorem low_rank_iff (hd : Module.finrank F K = 4) {s : ℕ} (hs : s < 4)
    (x : Flat F K) : flatRank F K x = s ↔ wt F x.val = s := by
  by_cases hx : x.val = ⊤
  · rw [flatRank, if_pos hx, hx, wt, top_dim F K hd]
    omega
  · rw [flatRank, if_neg hx]
    omega

private theorem weight_strict : StrictMono (wt F : Ambient F K → ℕ) := by
  intro x y h
  have hu : x.1 ≤ y.1 := h.le.1
  have hs : x.2 ⊆ y.2 := h.le.2
  have hd := Submodule.finrank_mono hu
  have hc : x.2.ncard ≤ y.2.ncard := Set.ncard_le_ncard hs
  by_cases he : x.1 = y.1
  · have hn : x.2 ≠ y.2 := fun e => h.ne (Prod.ext he e)
    have hl := Set.ncard_lt_ncard (lt_of_le_of_ne hs hn) (Set.toFinite _)
    unfold wt
    omega
  · have hl := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hu he)
    unfold wt
    omega

variable (p n : ℕ) [Fact p.Prime] [CharP K p] (hq : Fintype.card F = p^n)
include hq

private theorem block_weight (hd : Module.finrank F K = 4) (c : Params K) :
    wt F (block F K c) = 5 := by
  change Module.finrank F (block F K c).1 + ({c.1} : Set K).ncard = 5
  rw [block_dimension F K p n hq, hd, Set.ncard_singleton]

private theorem common_weight {c d : Params K} (hne : c ≠ d) {x : Ambient F K}
    (hc : x ≤ block F K c) (hd : x ≤ block F K d) : wt F x ≤ 3 := by
  let q := Fintype.card F
  have hQ : 1 < q := Fintype.one_lt_card
  have h₂ : q < q^2 := by
    simpa only [pow_one] using (pow_right_strictMono₀ hQ) (by decide : 1 < 2)
  have h₃ : q^2 < q^3 := (pow_right_strictMono₀ hQ) (by decide)
  let f : x.1 → K := fun z => z.val.1
  have yc (z : x.1) : z.val.2 = value q c (f z) :=
    (block_mem F K p n hq c _ _).mp (hc.1 z.2)
  have yd (z : x.1) : z.val.2 = value q d (f z) :=
    (block_mem F K p n hq d _ _).mp (hd.1 z.2)
  have hf : Function.Injective f := by
    intro z w he
    exact Subtype.ext (Prod.ext he (by rw [yc z,yc w,he]))
  have hp : poly q c - poly q d ≠ 0 := sub_ne_zero.mpr (fun e => hne (poly_injective hQ e))
  have hr := root_bound hp f hf (fun z => by
    rw [Polynomial.eval_sub, poly_eval, poly_eval]
    exact sub_eq_zero.mpr ((yc z).symm.trans (yd z)))
  have hv : Fintype.card x.1 = q ^ Module.finrank F x.1 := Module.card_eq_pow_finrank
  rw [hv] at hr
  have dim (k : ℕ) (h : (poly q c - poly q d).natDegree ≤ q^k) :
      Module.finrank F x.1 ≤ k := by
    by_contra! hh
    exact (not_lt_of_ge (hr.trans h)) ((pow_right_strictMono₀ hQ) hh)
  change Module.finrank F x.1 + x.2.ncard ≤ 3
  by_cases ha : c.1 = d.1
  · have h := dim 2 (diff_degree (by omega) h₂.le le_rfl (Or.inr ha))
    have hs := Set.ncard_le_ncard (show x.2 ⊆ ({c.1} : Set K) from hc.2)
    rw [Set.ncard_singleton] at hs
    omega
  · have h := dim 3 (diff_degree (by omega) (by omega) h₃.le (Or.inl le_rfl))
    have he : x.2 = ∅ := by
      ext t
      constructor
      · intro ht
        have h1 : t = c.1 := hc.2 ht
        have h2 : t = d.1 := hd.2 ht
        exact (ha (h1.symm.trans h2)).elim
      · exact fun ht => False.elim ht
    simpa [he] using h

private theorem block_rank (hd : Module.finrank F K = 4) (c : Params K) :
    flatRank F K (blockFlat F K c) = 4 := by
  have hn : (blockFlat F K c).val ≠ ⊤ := by
    intro he
    have hh : ({c.1} : Set K) = Set.univ := congrArg Prod.snd he
    obtain ⟨t,ht⟩ := exists_ne c.1
    exact ht (show t ∈ ({c.1} : Set K) from hh.symm ▸ Set.mem_univ t)
  rw [flatRank, if_neg hn]
  change min 4 (wt F (block F K c)) = 4
  rw [block_weight F K p n hq hd]
  decide

private theorem flat_cases (x : Flat F K) : x.val = ⊤ ∨ generator F K x.val := by
  by_cases hg : generator F K x.val
  · exact Or.inr hg
  have hl : ¬ wt F x.val < 4 := fun h => hg (Or.inl h)
  have above (z : Ambient F K) (hz : generator F K z) (hle : x.val ≤ z) :
      ∃ c, z = block F K c := by
    rcases hz with h | h | h
    · have hm := (weight_strict F K).monotone hle
      omega
    · by_cases he : x.val = z
      · exact (hg (he.symm ▸ (show generator F K z from Or.inr (Or.inl h)))).elim
      · have hm := weight_strict F K (lt_of_le_of_ne hle he)
        have := h.1
        omega
    · exact h
  by_cases hex : ∃ c, x.val ≤ block F K c
  · obtain ⟨c,hc⟩ := hex
    have he : x.val = block F K c := by
      apply le_antisymm hc
      calc
        block F K c ≤ hull (generator F K) x.val := by
          apply le_sInf
          intro z hz
          obtain ⟨d,rfl⟩ := above z hz.1 hz.2
          have hcd : c = d := by
            by_contra hn
            have := common_weight F K p n hq hn hc hz.2
            omega
          rw [hcd]
        _ = _ := x.2
    exact Or.inr (Or.inr (Or.inr ⟨c,he⟩))
  · left
    apply top_unique
    calc
      ⊤ ≤ hull (generator F K) x.val := by
        apply le_sInf
        intro z hz
        obtain ⟨c,rfl⟩ := above z hz.1 hz.2
        exact (hex ⟨c,hz.2⟩).elim
      _ = _ := x.2

private theorem rank_four_iff (hd : Module.finrank F K = 4) (x : Flat F K) :
    flatRank F K x = 4 ↔
      (wt F x.val = 4 ∧ ¬ ∃ c, x.val ≤ block F K c) ∨ ∃ c, x.val = block F K c := by
  constructor
  · intro hx
    rcases flat_cases F K p n hq x with he | hl | ho | hb
    · simp [flatRank,he] at hx
    · have hh := (low_rank_iff F K hd hl x).mpr rfl
      omega
    · exact Or.inl ho
    · exact Or.inr hb
  · rintro (⟨hw,_⟩ | ⟨c,hc⟩)
    · have hn : x.val ≠ ⊤ := by
        intro he
        rw [he, wt, top_dim F K hd] at hw
        omega
      simp [flatRank,hn,hw]
    · have he : x = blockFlat F K c := Subtype.ext hc
      rw [he]
      exact block_rank F K p n hq hd c

end Classification

abbrev Layer {P : Type} [Preorder P] (ρ : P → ℕ) (z : P) (s : ℕ) :=
  {x : P // x ≤ z ∧ ρ x = s}

/-- Choose the greatest remaining flat. On strictly decreasing lists of
proper ranks each inequality between selected vertices is strict. -/
def Flags {P : Type} [Preorder P] (ρ : P → ℕ) : List ℕ → P → Type
  | [], _ => PUnit
  | s :: rs, z => Σ x : Layer ρ z s, Flags ρ rs x.val

private instance finiteFlags {P : Type} [Preorder P] [Finite P] (ρ : P → ℕ)
    (rs : List ℕ) (z : P) : Finite (Flags ρ rs z) := by
  induction rs generalizing z with
  | nil => change Finite PUnit; infer_instance
  | cons s rs ih =>
    change Finite (Σ x : Layer ρ z s, Flags ρ rs x.val)
    letI (x : Layer ρ z s) : Finite (Flags ρ rs x.val) := ih x.val
    infer_instance

private theorem stepCount {P I : Type} [Preorder P] [Finite P] [Fintype I]
    {ρ : P → ℕ} {z : P} {s : ℕ} {rs : List ℕ} {D : I → Type} [∀ i, Finite (D i)]
    (e : (Σ i, D i) ≃ Layer ρ z s) (a : I → ℤ)
    (ha : ∀ i (b : D i), card (Flags ρ rs (e ⟨i,b⟩).val) = a i) :
    card (Flags ρ (s :: rs) z) = ∑ i, card (D i) * a i := by
  classical
  letI (i : I) : Fintype (D i) := Fintype.ofFinite _
  letI : Fintype (Layer ρ z s) := Fintype.ofFinite _
  change card (Σ l : Layer ρ z s, Flags ρ rs l.val) = _
  rw [card_sigma]
  calc
    _ = ∑ x : Σ i, D i, card (Flags ρ rs (e x).val) :=
      (e.sum_comp (fun l : Layer ρ z s => card (Flags ρ rs l.val))).symm
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro i _
      calc
        _ = ∑ _b : D i, a i := Finset.sum_congr rfl fun b _ => ha i b
        _ = _ := by simp [card, Nat.card_eq_fintype_card]

section CountFlags

variable (F K : Type) [Field F] [Fintype F] [Field K] [Algebra F K]
  [Fintype K] [FiniteDimensional F K]

private def lowLayer (hd : Module.finrank F K = 4) {s : ℕ} (hs : s < 4) (z : Flat F K) :
    (Σ i : Fin (s+1), Below z.val i (s-i.val)) ≃ Layer (flatRank F K) z s where
  toFun b :=
    let x := b.2.val.val
    have hw : wt F x = s := by
      change Module.finrank F b.2.val.val.1 + b.2.val.val.2.ncard = s
      rw [b.2.val.2.1, b.2.val.2.2]
      have := b.1.isLt
      omega
    let y := lowFlat F K x (hw.trans_lt hs)
    ⟨y,b.2.2,(low_rank_iff F K hd hs y).mpr hw⟩
  invFun l := by
    let x := l.val.val
    have hw : Module.finrank F x.1 + x.2.ncard = s :=
      (low_rank_iff F K hd hs l.val).mp l.2.2
    exact ⟨⟨Module.finrank F x.1, by omega⟩, ⟨x,rfl,by dsimp only; omega⟩, l.2.1⟩
  left_inv := by
    rintro ⟨⟨i,hi⟩,⟨x,hU,hA⟩,hle⟩
    change Module.finrank F x.1 = i at hU
    subst i
    rfl
  right_inv _ := rfl

theorem lower_flag_count (hd : Module.finrank F K = 4) (rs : List ℕ) :
    (∀ s ∈ rs, s < 4) → ∀ z : Flat F K,
      card (Flags (flatRank F K) rs z) =
        productFlags (Fintype.card F) rs (Module.finrank F z.val.1) z.val.2.ncard := by
  induction rs with
  | nil => intro _ z; simp [Flags, card, productFlags]
  | cons s rs ih =>
    intro hr z
    have hs := hr s (List.mem_cons_self ..)
    have ht : ∀ t ∈ rs, t < 4 := fun t h => hr t (List.mem_cons_of_mem _ h)
    let e := lowLayer F K hd hs z
    calc
      _ = ∑ i : Fin (s+1), card (Below z.val i (s-i.val)) *
          productFlags (Fintype.card F) rs i (s-i.val) := by
        apply stepCount e
        intro i b
        have hU : Module.finrank F (e ⟨i,b⟩).val.val.1 = i.val := b.val.2.1
        have hA : (e ⟨i,b⟩).val.val.2.ncard = s-i.val := b.val.2.2
        exact (ih ht _).trans (congrArg₂ (productFlags (Fintype.card F) rs) hU hA)
      _ = _ := by
        rw [product_step]
        apply Finset.sum_congr rfl
        intro i _
        rw [below_count _ _ _ (dim_bound F K hd z.val) (by have := i.isLt; omega)]

private theorem top_size (hd : Module.finrank F K = 4) :
    (Set.univ : Set K).ncard = Fintype.card F ^ 4 := by
  simpa [Nat.card_eq_fintype_card] using quartic_card F K hd

private theorem low_at_roof (hd : Module.finrank F K = 4) (rs : List ℕ)
    (hr : ∀ s ∈ rs, s < 4) :
    card (Flags (flatRank F K) rs (roof F K)) =
      productFlags (Fintype.card F) rs 8 (Fintype.card F ^ 4) := by
  have h := lower_flag_count F K hd rs hr (roof F K)
  change card _ = productFlags _ rs (Module.finrank F (⊤ : Ambient F K).1)
    (Set.univ : Set K).ncard at h
  simpa only [top_dim F K hd, top_size F K hd] using h

variable (p n : ℕ) [Fact p.Prime] [CharP K p] (hq : Fintype.card F = p^n)
include hq

private theorem captured_count (hd : Module.finrank F K = 4) (i j : ℕ) (hij : i+j=4) :
    card {x : Cell F (K × K) K i j // ∃ c, x.val ≤ block F K c} =
      (Fintype.card F : ℤ)^16 * (gaussian (Fintype.card F) 4 i * binom 1 j) := by
  let f : (Σ c : Params K, Below (block F K c) i j) →
      {x : Cell F (K × K) K i j // ∃ c, x.val ≤ block F K c} :=
    fun z => ⟨z.2.val,z.1,z.2.2⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨c,x,hc⟩ ⟨d,y,hd'⟩ he
      have ex : x = y := congrArg Subtype.val he
      subst y
      have ec : c = d := by
        by_contra hn
        have h := common_weight F K p n hq hn hc hd'
        rw [wt,x.2.1,x.2.2,hij] at h
        omega
      subst d
      rfl
    · rintro ⟨x,c,hc⟩
      exact ⟨⟨c,x,hc⟩,rfl⟩
  rw [← card_congr (Equiv.ofBijective f hf), ← params_card F K hd]
  apply uniform
  intro c
  have he := (block_dimension F K p n hq c).trans hd
  rw [below_count _ _ _ (by omega) (by omega), he]
  change _ * binom ({c.1} : Set K).ncard j = _
  rw [Set.ncard_singleton]

private abbrev Old (i j : ℕ) :=
  {x : Cell F (K × K) K i j // ¬ ∃ c, x.val ≤ block F K c}

private theorem old_count (hd : Module.finrank F K = 4) (i j : ℕ) (hij : i+j=4) :
    card (Old F K i j) =
      gaussian (Fintype.card F) 8 i * binom (Fintype.card F ^ 4) j -
      (Fintype.card F : ℤ)^16 * (gaussian (Fintype.card F) 4 i * binom 1 j) := by
  let e : Cell F (K × K) K i j ≃ Below (⊤ : Ambient F K) i j :=
    { toFun := fun x => ⟨x,le_top⟩
      invFun := Subtype.val
      left_inv _ := rfl
      right_inv _ := rfl }
  have h := (card_congr e).trans
    (below_count (⊤ : Ambient F K) i j (top_dim F K hd).le (by omega))
  change card _ = gaussian _ (Module.finrank F (⊤ : Ambient F K).1) i *
    binom (Set.univ : Set K).ncard j at h
  rw [top_dim F K hd, top_size F K hd] at h
  exact (complement (fun x : Cell F (K × K) K i j => ∃ c, x.val ≤ block F K c)).trans
    (by rw [h, captured_count F K p n hq hd i j hij])

private abbrev Row : Option (Fin 5) → Type
  | none => Params K
  | some i => Old F K i (4-i.val)

private def headMap (hd : Module.finrank F K = 4) :
    (Σ k, Row F K k) → Layer (flatRank F K) (roof F K) 4
  | ⟨none,c⟩ => ⟨blockFlat F K c, show block F K c ≤ ⊤ from le_top,
      block_rank F K p n hq hd c⟩
  | ⟨some i,x⟩ => by
    have hw : wt F x.val.val = 4 := by
      rw [wt,x.val.2.1,x.val.2.2]
      have := i.isLt
      omega
    let y : Flat F K := ⟨x.val.val,
      fixed_gen (generator F K) (Or.inr (Or.inl ⟨hw,x.2⟩))⟩
    exact ⟨y, show y.val ≤ ⊤ from le_top,
      (rank_four_iff F K p n hq hd y).mpr (Or.inl ⟨hw,x.2⟩)⟩

private def headEquiv (hd : Module.finrank F K = 4) :
    (Σ k, Row F K k) ≃ Layer (flatRank F K) (roof F K) 4 := by
  apply Equiv.ofBijective (headMap F K p n hq hd)
  constructor
  · rintro ⟨k,x⟩ ⟨l,y⟩ he
    have hv := congrArg (fun h : Layer (flatRank F K) (roof F K) 4 => h.val.val) he
    cases k with
    | none =>
      cases l with
      | none =>
        change block F K x = block F K y at hv
        have hxy : x = y := by
          by_contra hn
          have h := common_weight F K p n hq hn (le_refl (block F K x)) hv.le
          rw [block_weight F K p n hq hd] at h
          omega
        exact congrArg (fun c : Params K => Sigma.mk (β := Row F K) none c) hxy
      | some j =>
        change block F K x = y.val.val at hv
        exact (y.2 ⟨x,hv.symm.le⟩).elim
    | some i =>
      cases l with
      | none =>
        change x.val.val = block F K y at hv
        exact (x.2 ⟨y,hv.le⟩).elim
      | some j =>
        change x.val.val = y.val.val at hv
        have hij : i = j := Fin.ext <| x.val.2.1.symm.trans
          ((congrArg (fun z : Ambient F K => Module.finrank F z.1) hv).trans y.val.2.1)
        subst j
        exact congrArg (fun b : Old F K i (4-i.val) => Sigma.mk (β := Row F K) (some i) b)
          (Subtype.ext (Subtype.ext hv))
  · rintro ⟨x,_,hr⟩
    rcases (rank_four_iff F K p n hq hd x).mp hr with ⟨hw,hn⟩ | ⟨c,hc⟩
    · change Module.finrank F x.val.1 + x.val.2.ncard = 4 at hw
      let i : Fin 5 := ⟨Module.finrank F x.val.1,by omega⟩
      let b : Old F K i (4-i.val) := ⟨⟨x.val,rfl,by dsimp [i]; omega⟩,hn⟩
      exact ⟨⟨some i,b⟩,Subtype.ext (Subtype.ext rfl)⟩
    · exact ⟨⟨none,c⟩,Subtype.ext (Subtype.ext hc.symm)⟩

theorem hyperplane_flag_count (hd : Module.finrank F K = 4) (rs : List ℕ)
    (hr : ∀ s ∈ rs, s < 4) :
    card (Flags (flatRank F K) (4 :: rs) (roof F K)) = sixRows (Fintype.card F) rs := by
  let q := Fintype.card F
  letI (k : Option (Fin 5)) : Finite (Row F K k) := by
    cases k <;> dsimp only [Row] <;> infer_instance
  let e := headEquiv F K p n hq hd
  let a : Option (Fin 5) → ℤ := fun
    | none => productFlags q rs 4 1
    | some i => productFlags q rs i (4-i.val)
  have h := stepCount (rs := rs) e a (by
    intro k b
    have H := lower_flag_count F K hd rs hr (e ⟨k,b⟩).val
    cases k with
    | none =>
      change Params K at b
      have hU : Module.finrank F (e ⟨none,b⟩).val.val.1 = 4 :=
        (block_dimension F K p n hq b).trans hd
      have hA : (e ⟨none,b⟩).val.val.2.ncard = 1 := Set.ncard_singleton _
      exact H.trans (congrArg₂ (productFlags q rs) hU hA)
    | some i =>
      have hU : Module.finrank F (e ⟨some i,b⟩).val.val.1 = i.val := b.val.2.1
      have hA : (e ⟨some i,b⟩).val.val.2.ncard = 4-i.val := b.val.2.2
      exact H.trans (congrArg₂ (productFlags q rs) hU hA))
  have hn : card (Row F K none) = (q : ℤ)^16 := params_card F K hd
  have hs (i : Fin 5) : card (Row F K (some i)) =
      gaussian q 8 i * binom (q^4) (4-i.val) -
      (q : ℤ)^16 * (gaussian q 4 i * binom 1 (4-i.val)) :=
    old_count F K p n hq hd _ _ (by have := i.isLt; omega)
  have h44 : gaussian q 4 4 = 1 := by simp [gaussian]
  have h80 : gaussian q 8 0 = 1 := rfl
  change card (Flags (flatRank F K) (4 :: rs) (roof F K)) = sixRows q rs
  rw [h]
  simp only [Fintype.sum_option, hn, hs, a]
  norm_num [sixRows, Fin.sum_univ_succ, Fin.val_succ, binom_eq, h44, h80] <;> ring

theorem counts_in_quartic (hd : Module.finrank F K = 4) (S : List ℕ)
    (inc : S.Pairwise (· < ·)) (proper : ∀ r ∈ S, 0 < r ∧ r < 5) :
    card (Flags (flatRank F K) S.reverse (roof F K)) =
      flagCount (Fintype.card F) S.reverse := by
  have dec : S.reverse.Pairwise (· > ·) := by
    simpa only [List.pairwise_reverse, Function.swap] using inc
  cases he : S.reverse with
  | nil => simp [Flags,card,flagCount]
  | cons r rs =>
    rw [he] at dec
    have hm : r ∈ S.reverse := he.symm ▸ List.mem_cons_self ..
    have hb := (proper r (by simpa using hm)).2
    have ht (s : ℕ) (hs : s ∈ rs) : s < 4 := by
      have := (List.pairwise_cons.mp dec).1 s hs
      omega
    by_cases h : r = 4
    · subst r
      simpa only [flagCount, if_pos rfl] using hyperplane_flag_count F K p n hq hd rs ht
    · have hl (s : ℕ) (hs : s ∈ r :: rs) : s < 4 := by
        rcases List.mem_cons.mp hs with rfl | hs
        · omega
        · exact ht s hs
      simpa only [flagCount, if_neg h] using low_at_roof F K hd (r :: rs) hl

end CountFlags

/- Realize every prime power without an extension-existence hypothesis:
inside one algebraic closure, use the fixed fields of Frobenius^n and
Frobenius^(4n). Their sizes follow from the distinct roots of X^Q-X. -/

private def fixedField {E : Type} [Field E] (f : E →+* E) : Subfield E where
  carrier := {x | f x = x}
  zero_mem' := f.map_zero
  one_mem' := f.map_one
  add_mem' := by intro x y hx hy; exact (f.map_add x y).trans (congrArg₂ (· + ·) hx hy)
  mul_mem' := by intro x y hx hy; exact (f.map_mul x y).trans (congrArg₂ (· * ·) hx hy)
  neg_mem' := by intro x hx; exact (map_neg f x).trans (congrArg Neg.neg hx)
  inv_mem' := by intro x hx; exact (map_inv₀ f x).trans (congrArg Inv.inv hx)

abbrev Closure (p : ℕ) [Fact p.Prime] := AlgebraicClosure (ZMod p)

private def closureChar (p : ℕ) [Fact p.Prime] : CharP (Closure p) p where
  cast_eq_zero_iff n := by
    let f := algebraMap (ZMod p) (Closure p)
    constructor
    · intro h
      exact (CharP.cast_eq_zero_iff (ZMod p) p n).mp (f.injective (by simpa [f] using h))
    · intro h
      simpa [f] using congrArg f ((CharP.cast_eq_zero_iff (ZMod p) p n).mpr h)

attribute [local instance] closureChar

def fieldOf (p n : ℕ) [Fact p.Prime] : Subfield (Closure p) :=
  fixedField (frobIter (Closure p) p n)

private theorem mem_fieldOf (p n : ℕ) [Fact p.Prime] (x : Closure p) :
    x ∈ fieldOf p n ↔ x^(p^n) = x := by
  change frobIter (Closure p) p n x = x ↔ _
  rw [frobIter_apply]

private def fieldCode (p n : ℕ) [Fact p.Prime] (hn : 0 < n) :
    ↥(fieldOf p n) ≃ Fin (p^n) := by
  classical
  let E := Closure p
  let Q := p^n
  let P : Polynomial E := Polynomial.X ^ Q - Polynomial.X
  have hp : p.Prime := Fact.out
  have hQ : 1 < Q := by
    simpa only [Q, pow_zero] using
      (pow_right_strictMono₀ hp.one_lt) (show 0 < n from hn)
  have hdeg : P.natDegree = Q := by
    unfold P
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hQ]
  have hP : P ≠ 0 := by
    intro h
    simp only [h, Polynomial.natDegree_zero] at hdeg
    omega
  have hp0 : (p : E) = 0 := (CharP.cast_eq_zero_iff E p p).mpr dvd_rfl
  have hQ0 : (Q : E) = 0 := by simp [Q, hp0, hn.ne']
  have hd : P.derivative = -1 := by
    simp [P, Polynomial.derivative_X_pow, hQ0]
  have hsep : P.Separable := by
    change IsCoprime P P.derivative
    rw [hd]
    exact ⟨0,-1,by ring⟩
  have hnd : P.roots.Nodup := by
    first | exact hsep.nodup_roots | exact Polynomial.nodup_roots hsep | exact?
  have hsplit : P.Splits := by
    first | exact IsAlgClosed.splits P | exact IsAlgClosed.splits _ | exact?
  have hroots : P.roots.card = P.natDegree := by
    first | exact hsplit.natDegree_eq_card_roots.symm
          | exact hsplit.card_roots
          | exact?
          | symm; exact?
  let s := P.roots.toFinset
  have hcard : s.card = Q := by
    change P.roots.toFinset.card = Q
    rw [Multiset.toFinset_card_of_nodup hnd, hroots, hdeg]
  have hm (x : E) : x ∈ fieldOf p n ↔ x ∈ s := by
    rw [mem_fieldOf]
    change x^(p^n) = x ↔ x ∈ P.roots.toFinset
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]
    change x^(p^n) = x ↔ P.eval x = 0
    simp [P,Q,sub_eq_zero]
  let e : ↥(fieldOf p n) ≃ ↥s :=
    { toFun := fun x => ⟨x.val,(hm x.val).mp x.2⟩
      invFun := fun x => ⟨x.val,(hm x.val).mpr x.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  exact e.trans ((Fintype.equivFin ↥s).trans (finCongr ((Fintype.card_coe s).trans hcard)))

private def fieldFintype (p n : ℕ) [Fact p.Prime] (hn : 0 < n) :
    Fintype (fieldOf p n) :=
  Fintype.ofEquiv (Fin (p^n)) (fieldCode p n hn).symm

private theorem field_order (p n : ℕ) [Fact p.Prime] (hn : 0 < n)
    [Fintype (fieldOf p n)] : Fintype.card (fieldOf p n) = p^n :=
  (Fintype.card_congr (fieldCode p n hn)).trans (Fintype.card_fin _)

private def quarticAlgebra (p n : ℕ) [Fact p.Prime] :
    Algebra (fieldOf p n) (fieldOf p (n*4)) := by
  have h : fieldOf p n ≤ fieldOf p (n*4) := by
    intro x hx
    have he := (mem_fieldOf p n x).mp hx
    apply (mem_fieldOf p (n*4) x).mpr
    have fixed (k : ℕ) : x^((p^n)^k) = x := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ (p^n) k, pow_mul, ih, he]
    simpa only [pow_mul p n 4] using fixed 4
  exact (Subfield.inclusion h).toAlgebra

/-- Flags of the concrete family, with the input ranks in increasing order. -/
def PrimeFlags (p n : ℕ) [Fact p.Prime] (hn : 0 < n) (S : List ℕ) : Type :=
  letI := fieldFintype p n hn
  letI := quarticAlgebra p n
  Flags (flatRank (fieldOf p n) (fieldOf p (n*4))) S.reverse
    (roof (fieldOf p n) (fieldOf p (n*4)))

end FamilyFlags

open FamilyFlags

theorem family_flag_counts (p n : ℕ) [Fact p.Prime] (hn : 0 < n) (S : List ℕ)
    (inc : S.Pairwise (· < ·)) (proper : ∀ r ∈ S, 0 < r ∧ r < 5) :
    (Nat.card (PrimeFlags p n hn S) : ℤ) = flagCount (p^n) S.reverse := by
  let F := ↥(fieldOf p n)
  let K := ↥(fieldOf p (n*4))
  letI : Fintype F := FamilyFlags.fieldFintype p n hn
  letI : Fintype K := FamilyFlags.fieldFintype p (n*4) (by omega)
  letI : Algebra F K := FamilyFlags.quarticAlgebra p n
  letI : CharP (Closure p) p := FamilyFlags.closureChar p
  letI : CharP K p := by
    let f : K →+* Closure p := (fieldOf p (n*4)).subtype
    refine ⟨fun a => ?_⟩
    rw [← CharP.cast_eq_zero_iff (Closure p) p a]
    constructor
    · intro h; simpa using congrArg f h
    · intro h; apply f.injective; simpa using h
  have hF : Fintype.card F = p^n := FamilyFlags.field_order p n hn
  have hK : Fintype.card K = p^(n*4) := FamilyFlags.field_order p (n*4) (by omega)
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hd : Module.finrank F K = 4 := by
    apply (pow_right_strictMono₀ hq).injective
    calc
      Fintype.card F ^ Module.finrank F K = Fintype.card K := Module.card_eq_pow_finrank.symm
      _ = Fintype.card F ^ 4 := by rw [hK,hF,pow_mul]
  change FamilyFlags.card (Flags (flatRank F K) S.reverse (roof F K)) = _
  rw [counts_in_quartic F K p n hF hd S inc proper, hF]

#print axioms FamilyFlags.subspace_count
#print axioms FamilyFlags.lower_flag_count
#print axioms FamilyFlags.hyperplane_flag_count
#print axioms FamilyFlags.counts_in_quartic
#print axioms family_flag_counts
```

`family_flag_counts` identifies the cardinality of every proper rank-selected flag type, including the empty flag, with the stage-1 formula for every prime power \(q=p^n\); I could not run the Lean compiler here.

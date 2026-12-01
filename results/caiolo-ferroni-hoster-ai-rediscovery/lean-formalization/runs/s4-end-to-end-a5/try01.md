```lean
import Mathlib

noncomputable section

open scoped BigOperators
open Module

namespace Chow17

universe u

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/- The cardinality version of a rank-selected flag. The bound is not
recorded. On decreasing lists of proper ranks all recorded steps are strict. -/
abbrev Layer {P : Type*} [Preorder P] (r : P → ℕ) (z : P) (i : ℕ) :=
  {x : P // x ≤ z ∧ r x = i}

def Flags {P : Type u} [Preorder P] (r : P → ℕ) : List ℕ → P → Type u
  | [], _ => PUnit
  | i :: s, z => Σ x : Layer r z i, Flags r s x.val

private instance finiteFlags {P : Type*} [Preorder P] [Finite P] (r : P → ℕ)
    (s : List ℕ) (z : P) : Finite (Flags r s z) := by
  induction s generalizing z with
  | nil => exact inferInstanceAs (Finite PUnit)
  | cons i s ih =>
    letI (x : Layer r z i) : Finite (Flags r s x.val) := ih x.val
    exact inferInstanceAs (Finite (Σ x : Layer r z i, Flags r s x.val))

private theorem sigma_card {I : Type*} [Fintype I] (D : I → Type*)
    [∀ i, Finite (D i)] : Nat.card (Σ i, D i) = ∑ i, Nat.card (D i) := by
  classical
  letI (i : I) : Fintype (D i) := Fintype.ofFinite _
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]

private theorem uniform_card {I : Type*} [Finite I] (D : I → Type*)
    [∀ i, Finite (D i)] (a : ℕ) (ha : ∀ i, Nat.card (D i) = a) :
    Nat.card (Σ i, D i) = Nat.card I * a := by
  classical
  letI : Fintype I := Fintype.ofFinite _
  rw [sigma_card]
  calc
    _ = ∑ _i : I, a := Finset.sum_congr rfl fun i _ => ha i
    _ = _ := by simp [Nat.card_eq_fintype_card]

private theorem complement_count {X : Type*} [Finite X] (P : X → Prop) :
    Nat.card {x // ¬ P x} = Nat.card X - Nat.card {x // P x} := by
  classical
  let e : ({x // P x} ⊕ {x // ¬ P x}) ≃ X :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun x => if h : P x then Sum.inl ⟨x, h⟩ else Sum.inr ⟨x, h⟩
      left_inv := by rintro (⟨x, h⟩ | ⟨x, h⟩) <;> simp [h]
      right_inv := by intro x; by_cases h : P x <;> simp [h] }
  have h := Nat.card_congr e
  rw [Nat.card_sum] at h
  omega

private theorem stepCount {P I : Type*} [Preorder P] [Finite P] [Fintype I]
    {r : P → ℕ} {z : P} {i : ℕ} {s : List ℕ} {D : I → Type*} [∀ j, Finite (D j)]
    (e : (Σ j, D j) ≃ Layer r z i) (a : I → ℕ)
    (h : ∀ j (b : D j), Nat.card (Flags r s (e ⟨j,b⟩).val) = a j) :
    Nat.card (Flags r (i :: s) z) = ∑ j, Nat.card (D j) * a j := by
  classical
  letI (j : I) : Fintype (D j) := Fintype.ofFinite _
  letI : Fintype (Layer r z i) := Fintype.ofFinite _
  change Nat.card (Σ x : Layer r z i, Flags r s x.val) = _
  rw [sigma_card]
  calc
    _ = ∑ x : Σ j, D j, Nat.card (Flags r s (e x).val) :=
      (e.sum_comp (fun x : Layer r z i => Nat.card (Flags r s x.val))).symm
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro j _
      calc
        _ = ∑ _b : D j, a j := Finset.sum_congr rfl fun b _ => h j b
        _ = _ := by simp [Nat.card_eq_fintype_card]

/- Stage 3: enumerate subspaces by counting independent ordered vectors
twice. Keeping the common powers of q in both products avoids a separate
identity between two versions of the Gaussian coefficient. -/
def draws (q d : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, i => (q ^ d - q ^ i) * draws q d k (i + 1)

def gauss (q d k : ℕ) : ℕ := draws q d k 0 / draws q k k 0

private theorem draws_pos {q : ℕ} (hq : 1 < q) (d k i : ℕ) (h : i + k ≤ d) :
    0 < draws q d k i := by
  induction k generalizing i with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    have hp : q ^ i < q ^ d := (pow_right_strictMono₀ hq) (by omega)
    exact Nat.mul_pos (by omega : 0 < q ^ d - q ^ i) (ih (i+1) (by omega))

section Subspaces

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

private instance finiteSubmodules [Finite V] : Finite (Submodule F V) :=
  Finite.of_injective (fun U : Submodule F V => (U : Set V)) SetLike.coe_injective

abbrev SubspacesBelow (H : Submodule F V) (k : ℕ) :=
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
      exact (hv (by simpa [smul_smul, h] using U.smul_mem a⁻¹ hu)).elim
  have hd : Module.finrank F ↥(U ⊔ L) + Module.finrank F ↥(U ⊓ L) =
      Module.finrank F U + Module.finrank F L := by
    first | exact Submodule.finrank_sup_add_finrank_inf_eq U L | exact?
  rw [hI, hL] at hd
  simpa only [grow, L, finrank_bot, Nat.add_zero] using hd

private def Tuples (V : Type u) : ℕ → Type u
  | 0 => PUnit
  | k + 1 => V × Tuples V k

private instance tuplesFinite [Finite V] (k : ℕ) : Finite (Tuples V k) := by
  induction k with
  | zero => exact inferInstanceAs (Finite PUnit)
  | succ k ih =>
    letI : Finite (Tuples V k) := ih
    exact inferInstanceAs (Finite (V × Tuples V k))

private def finish : (k : ℕ) → Submodule F V → Tuples V k → Submodule F V
  | 0, U, _ => U
  | k + 1, U, l => finish k (grow U l.1) l.2

private def good : (k : ℕ) → Submodule F V → Tuples V k → Prop
  | 0, _, _ => True
  | k + 1, U, l => l.1 ∉ U ∧ good k (grow U l.1) l.2

private theorem le_finish : ∀ (k : ℕ) (U : Submodule F V) (l : Tuples V k),
    U ≤ finish k U l
  | 0, _, _ => le_rfl
  | k + 1, U, l =>
    (show U ≤ grow U l.1 from le_sup_left).trans (le_finish k _ l.2)

private theorem finish_dim [FiniteDimensional F V] :
    ∀ (k : ℕ) (U : Submodule F V) (l : Tuples V k), good k U l →
      Module.finrank F (finish k U l) = Module.finrank F U + k
  | 0, U, _, _ => (Nat.add_zero (Module.finrank F U)).symm
  | k + 1, U, l, h => by
    change Module.finrank F (finish k (grow U l.1) l.2) = _
    rw [finish_dim k _ _ h.2, grow_dim h.1] <;> omega

private abbrev Words (k : ℕ) (U H : Submodule F V) :=
  {l : Tuples V k // good k U l ∧ finish k U l ≤ H}

private def wordCons (k : ℕ) (U H : Submodule F V) :
    (Σ v : {v : V // v ∈ H ∧ v ∉ U}, Words k (grow U v.val) H) ≃ Words (k + 1) U H where
  toFun w := ⟨(w.1.val, w.2.val), ⟨w.1.2.2, w.2.2.1⟩, w.2.2.2⟩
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
    Nat.card {v : V // v ∈ H ∧ v ∉ U} =
      Fintype.card F ^ Module.finrank F H - Fintype.card F ^ Module.finrank F U := by
  classical
  let P : H → Prop := fun v => v.val ∈ U
  let e : {v : V // v ∈ H ∧ v ∉ U} ≃ {v : H // ¬ P v} :=
    { toFun := fun v => ⟨⟨v.val, v.2.1⟩, v.2.2⟩
      invFun := fun v => ⟨v.val.val, v.val.2, v.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  let eU : {v : H // P v} ≃ U :=
    { toFun := fun v => ⟨v.val.val, v.2⟩
      invFun := fun v => ⟨⟨v.val, h v.2⟩, v.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  have cardSub (Z : Submodule F V) : Nat.card Z = Fintype.card F ^ Module.finrank F Z := by
    rw [Nat.card_eq_fintype_card]
    exact Module.card_eq_pow_finrank
  rw [Nat.card_congr e, complement_count P, Nat.card_congr eU, cardSub H, cardSub U]

private theorem word_card (k : ℕ) (U H : Submodule F V) (h : U ≤ H) :
    Nat.card (Words k U H) =
      draws (Fintype.card F) (Module.finrank F H) k (Module.finrank F U) := by
  induction k generalizing U with
  | zero =>
    let e : Words 0 U H ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨PUnit.unit, trivial, h⟩
        left_inv := by rintro ⟨⟨⟩, _⟩; rfl
        right_inv _ := rfl }
    simpa [draws] using Nat.card_congr e
  | succ k ih =>
    let a := draws (Fintype.card F) (Module.finrank F H) k (Module.finrank F U + 1)
    calc
      _ = Nat.card (Σ v : {v : V // v ∈ H ∧ v ∉ U}, Words k (grow U v.val) H) :=
        (Nat.card_congr (wordCons k U H)).symm
      _ = Nat.card {v : V // v ∈ H ∧ v ∉ U} * a := uniform_card _ _ (by
        intro v
        have hh := ih (grow U v.val) (grow_le h v.2.1)
        rw [grow_dim v.2.2] at hh
        exact hh)
      _ = _ := by simp only [vector_choices h, draws, a]

private def wordPartition (k : ℕ) (H : Submodule F V) :
    (Σ S : SubspacesBelow H k, Words k ⊥ S.val) ≃ Words k ⊥ H where
  toFun w := ⟨w.2.val, w.2.2.1, w.2.2.2.trans w.1.2.1⟩
  invFun w :=
    ⟨⟨finish k (⊥ : Submodule F V) w.val, w.2.2, by
        simpa using finish_dim k (⊥ : Submodule F V) w.val w.2.1⟩,
      ⟨w.val, w.2.1, le_rfl⟩⟩
  left_inv := by
    rintro ⟨⟨S, hSH, hS⟩, ⟨l, hl, he⟩⟩
    have hd : Module.finrank F (finish k (⊥ : Submodule F V) l) = k := by
      simpa using finish_dim k (⊥ : Submodule F V) l hl
    have eqS : finish k (⊥ : Submodule F V) l = S :=
      Submodule.eq_of_le_of_finrank_le he (by omega)
    subst S
    rfl
  right_inv _ := rfl

private theorem subspaces_count (H : Submodule F V) (k : ℕ) :
    Nat.card (SubspacesBelow H k) = gauss (Fintype.card F) (Module.finrank F H) k := by
  let q := Fintype.card F
  have hc : Nat.card (SubspacesBelow H k) * draws q k k 0 =
      draws q (Module.finrank F H) k 0 := calc
    _ = Nat.card (Σ S : SubspacesBelow H k, Words k ⊥ S.val) :=
      (uniform_card _ _ (fun S : SubspacesBelow H k => by
        simpa [q, S.2.2] using word_card k (⊥ : Submodule F V) S.val bot_le)).symm
    _ = Nat.card (Words k ⊥ H) := Nat.card_congr (wordPartition k H)
    _ = _ := by simpa [q] using word_card k (⊥ : Submodule F V) H bot_le
  change _ = draws q (Module.finrank F H) k 0 / draws q k k 0
  rw [← hc, Nat.mul_div_cancel _ (draws_pos Fintype.one_lt_card k k 0 (by omega))]

end Subspaces

local instance prime17 : Fact (Nat.Prime 17) := ⟨by decide⟩
abbrev F := ZMod 17
abbrev K := GaloisField 17 4
abbrev V := K × K
abbrev Box := Submodule F V × Set K
abbrev Params := K × K × K × K

local instance : Fintype K := Fintype.ofEquiv _ (Module.finBasis F K).equivFun.symm.toEquiv

private theorem cardF : Fintype.card F = 17 := ZMod.card _
private theorem dimK : Module.finrank F K = 4 := by
  first
  | apply GaloisField.finrank <;> decide
  | exact?
  | apply (pow_right_strictMono₀ (by decide : 1 < (17 : ℕ))).injective
    calc
      _ = Nat.card K := by
        rw [Nat.card_eq_fintype_card]
        simpa only [cardF] using (Module.card_eq_pow_finrank :
          Fintype.card K = Fintype.card F ^ Module.finrank F K).symm
      _ = _ := by first | apply GaloisField.card <;> decide | exact?

private theorem cardK : Fintype.card K = 17 ^ 4 := by
  simpa only [cardF, dimK] using (Module.card_eq_pow_finrank :
    Fintype.card K = Fintype.card F ^ Module.finrank F K)

private theorem params_card : Nat.card Params = 17 ^ 16 := by
  simp only [Params, Nat.card_eq_fintype_card, Fintype.card_prod, cardK]
  decide

private def members (s : Set K) : Finset K := by classical exact s.toFinset

@[simp] private theorem mem_members {s : Set K} {x : K} : x ∈ members s ↔ x ∈ s := by
  classical
  simp [members]

private theorem coe_members (s : Set K) : (members s : Set K) = s :=
  Set.ext fun _ => mem_members

private theorem members_coe (s : Finset K) : members (s : Set K) = s :=
  Finset.ext fun _ => mem_members

private theorem members_mono {s t : Set K} (h : s ⊆ t) : members s ⊆ members t :=
  fun _ hx => mem_members.mpr (h (mem_members.mp hx))

def size (s : Set K) := (members s).card
def wt (x : Box) := Module.finrank F x.1 + size x.2

private theorem size_one (a : K) : size {a} = 1 := by
  classical
  have h : members {a} = {a} := by ext; simp
  simp [size, h]

private theorem size_top : size Set.univ = 17 ^ 4 := by
  have h : members Set.univ = Finset.univ := by ext; simp
  simpa only [size, h, Finset.card_univ] using cardK

private theorem size_empty : size ∅ = 0 := by
  have h : members ∅ = ∅ := by ext; simp
  simp [size, h]

private theorem size_mono {s t : Set K} (h : s ⊆ t) : size s ≤ size t :=
  Finset.card_le_card (members_mono h)

private theorem subsets_count (s : Set K) (j : ℕ) :
    Nat.card {t : Set K // t ⊆ s ∧ size t = j} = (size s).choose j := by
  classical
  let S := (members s).powersetCard j
  let e : {t : Set K // t ⊆ s ∧ size t = j} ≃ ↥S :=
    { toFun := fun t => ⟨members t.val, Finset.mem_powersetCard.mpr
        ⟨members_mono t.2.1, t.2.2⟩⟩
      invFun := fun b => by
        have hb := Finset.mem_powersetCard.mp (show b.val ∈ (members s).powersetCard j from b.2)
        refine ⟨(b.val : Set K), fun _ hx => mem_members.mp (hb.1 hx), ?_⟩
        simpa only [size, members_coe] using hb.2
      left_inv := fun t => Subtype.ext (coe_members _)
      right_inv := fun b => Subtype.ext (members_coe _) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  exact Finset.card_powersetCard _ _

abbrev Cell (i j : ℕ) := {x : Box // Module.finrank F x.1 = i ∧ size x.2 = j}
abbrev Below (z : Box) (i j : ℕ) := {x : Cell i j // x.val ≤ z}

private theorem below_count (z : Box) (i j : ℕ) :
    Nat.card (Below z i j) = gauss 17 (Module.finrank F z.1) i * (size z.2).choose j := by
  let e : Below z i j ≃ SubspacesBelow z.1 i × {A : Set K // A ⊆ z.2 ∧ size A = j} :=
    { toFun := fun x => (⟨x.val.val.1, x.2.1, x.val.2.1⟩, ⟨x.val.val.2, x.2.2, x.val.2.2⟩)
      invFun := fun ⟨U,A⟩ => ⟨⟨(U.val,A.val), U.2.2, A.2.2⟩, U.2.1, A.2.1⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [Nat.card_congr e, Nat.card_prod, subspaces_count, subsets_count, cardF]

private theorem wt_strict : StrictMono wt := by
  intro x y h
  have hu := Submodule.finrank_mono h.le.1
  have hs := size_mono h.le.2
  by_contra hn
  change ¬ Module.finrank F x.1 + size x.2 < Module.finrank F y.1 + size y.2 at hn
  apply h.ne
  apply Prod.ext (Submodule.eq_of_le_of_finrank_le h.le.1 (by omega))
  have he : members x.2 = members y.2 :=
    Finset.eq_of_subset_of_card_le (members_mono h.le.2) (show size y.2 ≤ size x.2 by omega)
  simpa only [coe_members] using congrArg (fun b : Finset K => (b : Set K)) he

def value (c : Params) (t : K) : K :=
  c.2.1 * t + c.2.2.1 * t ^ 17 + c.2.2.2 * t ^ 289 + c.1 * t ^ 4913

private def powerMap (i : ℕ) : K →ₗ[F] K where
  toFun t := t ^ (17 ^ i)
  map_add' x y := by
    induction i with
    | zero => simp
    | succ i ih =>
      simp only [pow_succ 17 i, pow_mul, ih]
      exact (frobenius K 17).map_add _ _
  map_smul' c x := by
    have hf : (algebraMap F K c) ^ 17 = algebraMap F K c := by
      rw [← map_pow]
      exact congrArg (algebraMap F K) (by simpa only [cardF] using FiniteField.pow_card c)
    have h : (algebraMap F K c) ^ (17 ^ i) = algebraMap F K c := by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ 17 i, pow_mul, ih, hf]
    simp only [RingHom.id_apply, Algebra.smul_def, mul_pow, h]

private def graph (c : Params) : K →ₗ[F] V :=
  (LinearMap.id : K →ₗ[F] K).prod
    (c.2.1 • (LinearMap.id : K →ₗ[F] K) + c.2.2.1 • powerMap 1 +
      c.2.2.2 • powerMap 2 + c.1 • powerMap 3)

private theorem graph_apply (c : Params) (t : K) : graph c t = (t, value c t) := rfl

def block (c : Params) : Box :=
  (Submodule.span F (Set.range fun t : K => (t, value c t)), {c.1})

private theorem block_range (c : Params) : (block c).1 = (graph c).range := by
  have he : (Set.range fun t : K => (t, value c t)) = ((graph c).range : Set V) := by
    change _ = Set.range (fun t : K => graph c t)
    simp only [graph_apply]
  change Submodule.span F _ = _
  rw [he]
  exact Submodule.span_eq _

private theorem block_mem (c : Params) (z : V) :
    z ∈ (block c).1 ↔ z.2 = value c z.1 := by
  rw [block_range]
  constructor
  · rintro ⟨t, ht⟩
    rw [← ht, graph_apply]
  · intro h
    exact ⟨z.1, Prod.ext rfl h.symm⟩

private theorem block_dim (c : Params) : Module.finrank F (block c).1 = 4 := by
  rw [block_range]
  have hi : Function.Injective (graph c) := fun _ _ h => congrArg Prod.fst h
  exact (LinearEquiv.ofInjective _ hi).finrank_eq.symm.trans dimK

private theorem block_weight (c : Params) : wt (block c) = 5 := by
  change Module.finrank F (block c).1 + size {c.1} = 5
  rw [block_dim, size_one]

private def poly (c : Params) : Polynomial K :=
  Polynomial.monomial 1 c.2.1 + Polynomial.monomial 17 c.2.2.1 +
    Polynomial.monomial 289 c.2.2.2 + Polynomial.monomial 4913 c.1

private theorem poly_eval (c : Params) (t : K) : (poly c).eval t = value c t := by
  simp only [poly, value, Polynomial.eval_add, Polynomial.eval_monomial, pow_one]

private theorem poly_injective : Function.Injective poly := by
  rintro ⟨a,u,v,w⟩ ⟨b,i,j,k⟩ h
  have ha := congrArg (fun p : Polynomial K => p.coeff 4913) h
  have hu := congrArg (fun p : Polynomial K => p.coeff 1) h
  have hv := congrArg (fun p : Polynomial K => p.coeff 17) h
  have hw := congrArg (fun p : Polynomial K => p.coeff 289) h
  norm_num [poly, Polynomial.coeff_monomial] at ha hu hv hw
  exact Prod.ext ha (Prod.ext hu (Prod.ext hv hw))

private theorem diff_degree {c d : Params} {D : ℕ} (h : 289 ≤ D)
    (ha : 4913 ≤ D ∨ c.1 = d.1) : (poly c - poly d).natDegree ≤ D := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  have h1 : 1 ≠ n := by omega
  have h2 : 17 ≠ n := by omega
  have h3 : 289 ≠ n := by omega
  rcases ha with ha | ha
  · have h4 : 4913 ≠ n := by omega
    simp [poly, Polynomial.coeff_monomial, h1, h2, h3, h4]
  · simp [poly, Polynomial.coeff_monomial, h1, h2, h3, ha]

private theorem common_weight {c d : Params} (hne : c ≠ d) {x : Box}
    (hc : x ≤ block c) (hd : x ≤ block d) : wt x ≤ 3 := by
  classical
  have yc (z : x.1) : z.val.2 = value c z.val.1 := (block_mem c _).mp (hc.1 z.2)
  have yd (z : x.1) : z.val.2 = value d z.val.1 := (block_mem d _).mp (hd.1 z.2)
  let f : x.1 ↪ K :=
    ⟨fun z => z.val.1, fun z w he => Subtype.ext (Prod.ext he (by rw [yc z, yc w, he]))⟩
  let P := poly c - poly d
  have hp : P ≠ 0 := sub_ne_zero.mpr (fun he => hne (poly_injective he))
  have hs : Finset.univ.map f ⊆ P.roots.toFinset := by
    intro t ht
    obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp ht
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hp).mpr
    change (poly c - poly d).eval z.val.1 = 0
    rw [Polynomial.eval_sub, poly_eval, poly_eval, ← yc z, ← yd z, sub_self]
  have lb : 17 ^ Module.finrank F x.1 ≤ P.natDegree := calc
    _ = Fintype.card x.1 := by
      simpa only [cardF] using (Module.card_eq_pow_finrank :
        Fintype.card x.1 = Fintype.card F ^ Module.finrank F x.1).symm
    _ = (Finset.univ.map f).card := by simp
    _ ≤ P.roots.toFinset.card := Finset.card_le_card hs
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' _
  have dim_le (k : ℕ) (h : P.natDegree ≤ 17 ^ k) : Module.finrank F x.1 ≤ k := by
    by_contra! hlt
    exact (not_lt_of_ge (lb.trans h)) (Nat.pow_lt_pow_right (by decide : 1 < 17) hlt)
  change Module.finrank F x.1 + size x.2 ≤ 3
  by_cases ha : c.1 = d.1
  · have h2 := dim_le 2 (diff_degree (D := 289) le_rfl (Or.inr ha))
    have h1 : size x.2 ≤ 1 := (size_mono hc.2).trans_eq (size_one c.1)
    omega
  · have h3 := dim_le 3 (diff_degree (D := 4913) (by decide) (Or.inl le_rfl))
    have he : x.2 = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro t ht
      have ht₁ : t = c.1 := hc.2 ht
      have ht₂ : t = d.1 := hd.2 ht
      exact ha (ht₁.symm.trans ht₂)
    simpa only [he, size_empty, Nat.add_zero] using h3

/- The flat type is the intersection closure, not a disjoint union labelled
by the desired multiplicities. -/
def Generator (x : Box) : Prop :=
  wt x < 4 ∨ (wt x = 4 ∧ ¬ ∃ c, x ≤ block c) ∨ ∃ c, x = block c

def hull (x : Box) : Box := sInf {z | Generator z ∧ x ≤ z}
abbrev Flat := {x : Box // hull x = x}

private theorem le_hull (x : Box) : x ≤ hull x := le_sInf fun _ hz => hz.2
private theorem hull_le {x z : Box} (h : Generator z) (hz : x ≤ z) : hull x ≤ z :=
  sInf_le (show z ∈ {y | Generator y ∧ x ≤ y} from ⟨h,hz⟩)
private theorem hull_mono {x y : Box} (h : x ≤ y) : hull x ≤ hull y :=
  le_sInf fun _ hz => hull_le hz.1 (h.trans hz.2)
private theorem hull_gen {x : Box} (h : Generator x) : hull x = x :=
  le_antisymm (hull_le h le_rfl) (le_hull _)

private def closedInf (S : Set Flat) : Flat := by
  let T := (fun z : Flat => z.val) '' S
  refine ⟨sInf T, le_antisymm ?_ (le_hull _)⟩
  apply le_sInf
  rintro _ ⟨z, hz, rfl⟩
  exact (hull_mono (sInf_le (show z.val ∈ T from ⟨z,hz,rfl⟩))).trans_eq z.2

private theorem closedInf_glb (S : Set Flat) : IsGLB S (closedInf S) := by
  constructor
  · intro z hz
    change sInf ((fun w : Flat => w.val) '' S) ≤ z.val
    exact sInf_le ⟨z,hz,rfl⟩
  · intro z hz
    change z.val ≤ sInf ((fun w : Flat => w.val) '' S)
    apply le_sInf
    rintro _ ⟨w, hw, rfl⟩
    exact hz hw

instance : CompleteLattice Flat := by
  letI : InfSet Flat := ⟨closedInf⟩
  exact completeLatticeOfInf Flat closedInf_glb

private def lowFlat (x : Box) (h : wt x < 4) : Flat := ⟨x, hull_gen (Or.inl h)⟩
private def blockFlat (c : Params) : Flat := ⟨block c, hull_gen (Or.inr (Or.inr ⟨c,rfl⟩))⟩

private theorem top_val : (⊤ : Flat).val = ⊤ := by
  let t : Flat := ⟨⊤, top_unique (le_hull _)⟩
  exact top_unique (show t ≤ ⊤ from le_top)

private theorem bot_weight : wt (⊥ : Box) = 0 := by
  change Module.finrank F (⊥ : Submodule F V) + size ∅ = 0
  simp [size_empty]

private theorem bot_val : (⊥ : Flat).val = ⊥ := by
  let b := lowFlat (⊥ : Box) (by rw [bot_weight]; decide)
  exact bot_unique (show (⊥ : Flat) ≤ b from bot_le)

private theorem top_dim : Module.finrank F (⊤ : Box).1 = 8 := by
  change Module.finrank F (⊤ : Submodule F (K × K)) = 8
  simp [Module.finrank_prod, dimK]

private theorem top_large : 5 < wt (⊤ : Box) := by
  change 5 < Module.finrank F (⊤ : Box).1 + size Set.univ
  rw [top_dim, size_top]
  decide

def rank (x : Flat) : ℕ := by
  classical exact if x.val = ⊤ then 5 else min 4 (wt x.val)

private theorem rank_top : rank ⊤ = 5 := by classical simp [rank, top_val]

private theorem rank_low {s : ℕ} (hs : s < 4) (x : Flat) :
    rank x = s ↔ wt x.val = s := by
  classical
  by_cases ht : x.val = ⊤
  · rw [rank, if_pos ht, ht]
    have := top_large
    omega
  · rw [rank, if_neg ht]
    omega

private theorem rank_bot : rank ⊥ = 0 :=
  (rank_low (by decide) _).mpr (by rw [bot_val, bot_weight])

private theorem flat_cases (x : Flat) : x.val = ⊤ ∨ Generator x.val := by
  classical
  by_cases hg : Generator x.val
  · exact Or.inr hg
  have hl : ¬ wt x.val < 4 := fun h => hg (Or.inl h)
  have above (z : Box) (hz : Generator z) (hle : x.val ≤ z) : ∃ c, z = block c := by
    rcases hz with h | h | h
    · have hm := wt_strict.monotone hle
      omega
    · by_cases he : x.val = z
      · exact (hg (he.symm ▸ (show Generator z from Or.inr (Or.inl h)))).elim
      · have hh := wt_strict (lt_of_le_of_ne hle he)
        have := h.1
        omega
    · exact h
  by_cases hex : ∃ c, x.val ≤ block c
  · obtain ⟨c,hc⟩ := hex
    have he : x.val = block c := by
      apply le_antisymm hc
      calc
        block c ≤ hull x.val := by
          apply le_sInf
          intro z hz
          obtain ⟨d,rfl⟩ := above z hz.1 hz.2
          have hcd : c = d := by
            by_contra hn
            have := common_weight hn hc hz.2
            omega
          rw [hcd]
        _ = x.val := x.2
    exact Or.inr (Or.inr (Or.inr ⟨c,he⟩))
  · left
    apply top_unique
    calc
      ⊤ ≤ hull x.val := by
        apply le_sInf
        intro z hz
        obtain ⟨c,rfl⟩ := above z hz.1 hz.2
        exact (hex ⟨c,hz.2⟩).elim
      _ = x.val := x.2

private theorem rank_block (c : Params) : rank (blockFlat c) = 4 := by
  classical
  have hn : (blockFlat c).val ≠ ⊤ := by
    intro he
    have h : wt (block c) = wt ⊤ := congrArg wt he
    rw [block_weight] at h
    have := top_large
    omega
  simp only [rank, if_neg hn]
  change min 4 (wt (block c)) = 4
  rw [block_weight]
  decide

private theorem four_iff (x : Flat) : rank x = 4 ↔
    (wt x.val = 4 ∧ ¬ ∃ c, x.val ≤ block c) ∨ ∃ c, x.val = block c := by
  classical
  constructor
  · intro hx
    rcases flat_cases x with ht | hl | ho | hb
    · simp [rank, ht] at hx
    · have hh := (rank_low hl x).mpr rfl
      omega
    · exact Or.inl ho
    · exact Or.inr hb
  · rintro (⟨hw,_⟩ | ⟨c,hc⟩)
    · have hn : x.val ≠ ⊤ := by
        intro he
        rw [he] at hw
        have := top_large
        omega
      simp [rank, hn, hw]
    · have he : x = blockFlat c := Subtype.ext hc
      rw [he, rank_block]

theorem rank_strict : StrictMono rank := by
  classical
  intro x y hxy
  have hx : x.val ≠ ⊤ := fun he => hxy.not_ge (show y.val ≤ x.val by rw [he]; exact le_top)
  by_cases hy : y.val = ⊤
  · simp only [rank, if_neg hx, if_pos hy]
    omega
  have hlt := wt_strict (show x.val < y.val from hxy)
  have small : wt x.val < 4 := by
    rcases flat_cases y with ht | hl | ⟨ho,_⟩ | ⟨c,hc⟩
    · contradiction
    · omega
    · omega
    · have hxb : x.val ≤ block c := (show x.val ≤ y.val from hxy.le).trans_eq hc
      rcases flat_cases x with ht | hl | ⟨_,hn⟩ | ⟨d,hd⟩
      · contradiction
      · exact hl
      · exact (hn ⟨c,hxb⟩).elim
      · rw [hd, hc, block_weight, block_weight] at hlt
        omega
  simp only [rank, if_neg hx, if_neg hy]
  omega

/- Fast binomial evaluation is used only on the numerical side of the
counting theorem; in particular we never enumerate subsets of 83521 points. -/
def binom (n k : ℕ) := n.descFactorial k / k.factorial

private theorem choose_fast (n k : ℕ) : n.choose k = binom n k := by
  unfold binom
  first
  | exact Nat.choose_eq_descFactorial_div_factorial ..
  | rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_comm k.factorial,
        Nat.mul_div_cancel _ (Nat.factorial_pos _)]
  | exact?

def ways : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 1
  | s :: rs, d, t =>
    ∑ i : Fin (s+1), gauss 17 d i * binom t (s-i.val) * ways rs i (s-i.val)

private def lowLayer {s : ℕ} (hs : s < 4) (z : Flat) :
    (Σ i : Fin (s+1), Below z.val i (s-i.val)) ≃ Layer rank z s where
  toFun b :=
    let x := b.2.val.val
    have hw : wt x = s := by
      change Module.finrank F b.2.val.val.1 + size b.2.val.val.2 = s
      rw [b.2.val.2.1, b.2.val.2.2]
      have := b.1.isLt
      omega
    let y := lowFlat x (hw.trans_lt hs)
    ⟨y, b.2.2, (rank_low hs y).mpr hw⟩
  invFun l := by
    let x := l.val.val
    have hw : Module.finrank F x.1 + size x.2 = s := (rank_low hs l.val).mp l.2.2
    exact ⟨⟨Module.finrank F x.1, by omega⟩, ⟨x,rfl,by dsimp only; omega⟩, l.2.1⟩
  left_inv := by
    rintro ⟨⟨i,hi⟩, ⟨x,hU,hA⟩,hle⟩
    change Module.finrank F x.1 = i at hU
    subst i
    rfl
  right_inv _ := rfl

theorem prefix_count (rs : List ℕ) :
    (∀ s ∈ rs, s < 4) → ∀ z : Flat,
      Nat.card (Flags rank rs z) = ways rs (Module.finrank F z.val.1) (size z.val.2) := by
  induction rs with
  | nil => intro _ z; simp [Flags, ways]
  | cons s rs ih =>
    intro hr z
    have hs : s < 4 := hr s (by simp)
    have ht : ∀ t ∈ rs, t < 4 := fun t h => hr t (List.mem_cons_of_mem _ h)
    let e := lowLayer hs z
    calc
      _ = ∑ i : Fin (s+1), Nat.card (Below z.val i (s-i.val)) * ways rs i (s-i.val) := by
        apply stepCount e
        intro i b
        have hU : Module.finrank F (e ⟨i,b⟩).val.val.1 = i.val := b.val.2.1
        have hA : size (e ⟨i,b⟩).val.val.2 = s-i.val := b.val.2.2
        exact (ih ht _).trans (congrArg₂ (ways rs) hU hA)
      _ = _ := by simp only [ways, below_count, choose_fast]

theorem low_flag_count (rs : List ℕ) (hr : ∀ s ∈ rs, s < 4) :
    Nat.card (Flags rank rs ⊤) = ways rs 8 (17^4) := by
  have h := prefix_count rs hr ⊤
  rw [top_val, top_dim] at h
  exact h.trans (congrArg (ways rs 8) size_top)

private def disjointUnionEquiv {X C : Type*} (P : X → C → Prop)
    (hu : ∀ x c d, P x c → P x d → c = d) :
    (Σ c, {x : X // P x c}) ≃ {x : X // ∃ c, P x c} := by
  let f : (Σ c, {x : X // P x c}) → {x : X // ∃ c, P x c} :=
    fun s => ⟨s.2.val, s.1, s.2.2⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨c,x,hx⟩ ⟨d,y,hy⟩ he
    have ex : x = y := congrArg Subtype.val he
    subst y
    have ec := hu x c d hx hy
    subst d
    rfl
  · rintro ⟨x,c,hc⟩
    exact ⟨⟨c,x,hc⟩,rfl⟩

private theorem captured_count (i j : ℕ) (hij : i+j=4) :
    Nat.card {x : Cell i j // ∃ c, x.val ≤ block c} =
      17^16 * (gauss 17 4 i * Nat.choose 1 j) := by
  let e := disjointUnionEquiv (fun (x : Cell i j) (c : Params) => x.val ≤ block c) (by
    intro x c d hc hd
    by_contra hn
    have hh := common_weight hn hc hd
    rw [wt, x.2.1, x.2.2, hij] at hh
    omega)
  rw [← Nat.card_congr e]
  have h := uniform_card (fun c : Params => Below (block c) i j)
    (gauss 17 4 i * Nat.choose 1 j) (by
      intro c
      rw [below_count, block_dim]
      change _ * (size {c.1}).choose j = _
      rw [size_one])
  simpa only [params_card] using h

private abbrev Old (i j : ℕ) := {x : Cell i j // ¬ ∃ c, x.val ≤ block c}

private theorem old_count (i j : ℕ) (hij : i+j=4) :
    Nat.card (Old i j) =
      gauss 17 8 i * binom (17^4) j - 17^16 * (gauss 17 4 i * binom 1 j) := by
  let e : Cell i j ≃ Below ⊤ i j :=
    { toFun := fun x => ⟨x,le_top⟩
      invFun := Subtype.val
      left_inv _ := rfl
      right_inv _ := rfl }
  have h := (Nat.card_congr e).trans (below_count ⊤ i j)
  change Nat.card _ = gauss 17 (Module.finrank F (⊤ : Box).1) i *
    (size Set.univ).choose j at h
  rw [top_dim, size_top] at h
  exact (complement_count (fun x : Cell i j => ∃ c, x.val ≤ block c)).trans
    (by rw [h, captured_count i j hij]; simp only [choose_fast])

private abbrev Row : Option (Fin 5) → Type
  | none => Params
  | some i => Old i (4-i.val)

private def headMap : (Σ k, Row k) → Layer rank ⊤ 4
  | ⟨none,c⟩ => ⟨blockFlat c,le_top,rank_block c⟩
  | ⟨some i,x⟩ => by
    have hw : wt x.val.val = 4 := by
      rw [wt, x.val.2.1, x.val.2.2]
      have := i.isLt
      omega
    let y : Flat := ⟨x.val.val,hull_gen (Or.inr (Or.inl ⟨hw,x.2⟩))⟩
    exact ⟨y,le_top,(four_iff y).mpr (Or.inl ⟨hw,x.2⟩)⟩

private def headEquiv : (Σ k, Row k) ≃ Layer rank ⊤ 4 := by
  apply Equiv.ofBijective headMap
  constructor
  · rintro ⟨k,x⟩ ⟨l,y⟩ he
    have hv := congrArg (fun h : Layer rank ⊤ 4 => h.val.val) he
    cases k with
    | none =>
      cases l with
      | none =>
        change block x = block y at hv
        have hxy : x = y := by
          by_contra hn
          have h := common_weight hn (le_refl (block x)) hv.le
          rw [block_weight] at h
          omega
        exact congrArg (fun c : Params => Sigma.mk (β := Row) none c) hxy
      | some j =>
        change block x = y.val.val at hv
        exact (y.2 ⟨x,hv.symm.le⟩).elim
    | some i =>
      cases l with
      | none =>
        change x.val.val = block y at hv
        exact (x.2 ⟨y,hv.le⟩).elim
      | some j =>
        change x.val.val = y.val.val at hv
        have hij : i = j := Fin.ext <| x.val.2.1.symm.trans
          ((congrArg (fun z : Box => Module.finrank F z.1) hv).trans y.val.2.1)
        subst j
        exact congrArg (fun b : Old i (4-i.val) => Sigma.mk (β := Row) (some i) b)
          (Subtype.ext (Subtype.ext hv))
  · rintro ⟨x,_,hr⟩
    rcases (four_iff x).mp hr with ⟨hw,hn⟩ | ⟨c,hc⟩
    · change Module.finrank F x.val.1 + size x.val.2 = 4 at hw
      let i : Fin 5 := ⟨Module.finrank F x.val.1, by omega⟩
      let b : Old i (4-i.val) := ⟨⟨x.val,rfl,by dsimp [i]; omega⟩,hn⟩
      exact ⟨⟨some i,b⟩,Subtype.ext (Subtype.ext rfl)⟩
    · exact ⟨⟨none,c⟩,Subtype.ext (Subtype.ext hc.symm)⟩

def highWays (rs : List ℕ) : ℕ :=
  17^16 * ways rs 4 1 +
    ∑ i : Fin 5, (gauss 17 8 i * binom (17^4) (4-i.val) -
      17^16 * (gauss 17 4 i * binom 1 (4-i.val))) * ways rs i (4-i.val)

theorem hyperplane_flag_count (rs : List ℕ) (hr : ∀ s ∈ rs, s < 4) :
    Nat.card (Flags rank (4 :: rs) ⊤) = highWays rs := by
  classical
  letI (k : Option (Fin 5)) : Finite (Row k) := by
    cases k <;> dsimp only [Row] <;> infer_instance
  let a : Option (Fin 5) → ℕ := fun
    | none => ways rs 4 1
    | some i => ways rs i (4-i.val)
  have h := stepCount (s := rs) headEquiv a (by
    intro k b
    have H := prefix_count rs hr (headEquiv ⟨k,b⟩).val
    cases k with
    | none =>
      change Params at b
      have hU : Module.finrank F (headEquiv ⟨none,b⟩).val.val.1 = 4 := block_dim b
      have hA : size (headEquiv ⟨none,b⟩).val.val.2 = 1 := size_one b.1
      exact H.trans (congrArg₂ (ways rs) hU hA)
    | some i =>
      have hU : Module.finrank F (headEquiv ⟨some i,b⟩).val.val.1 = i.val := b.val.2.1
      have hA : size (headEquiv ⟨some i,b⟩).val.val.2 = 4-i.val := b.val.2.2
      exact H.trans (congrArg₂ (ways rs) hU hA))
  have hn : Nat.card (Row none) = 17^16 := params_card
  have hs (i : Fin 5) : Nat.card (Row (some i)) =
      gauss 17 8 i * binom (17^4) (4-i.val) -
      17^16 * (gauss 17 4 i * binom 1 (4-i.val)) :=
    old_count i (4-i.val) (by have := i.isLt; omega)
  simpa only [highWays, Fintype.sum_option, hn, hs, a, Nat.add_comm] using h

/- Stage 2. The Chow polynomial uses the two-register inverse of the
negative reduced kernel (s2-definitions-a8). Its definition does not use
the gamma triple. -/
namespace Chow

open Polynomial
abbrev Pol := Polynomial ℤ
local notation "X₀" => (X : Pol)
local notation "U₀" => (1 + X₀)

def ie {A : Type*} [Sub A] : List ℕ → (List ℕ → A) → A
  | [], f => f []
  | j :: s, f => ie s (fun t => f (j :: t)) - ie s f

private theorem ie_map {A B : Type*} [Sub A] [Sub B] (g : A → B)
    (hg : ∀ a b, g (a-b) = g a - g b) (s : List ℕ) (f : List ℕ → A) :
    ie s (fun t => g (f t)) = g (ie s f) := by
  induction s generalizing f with
  | nil => rfl
  | cons i s ih =>
    change ie s (fun t => g (f (i::t))) - ie s (fun t => g (f t)) =
      g (ie s (fun t => f (i::t)) - ie s f)
    rw [ih (fun t => f (i::t)), ih f, hg]

structure Gamma where
  g0 : ℤ
  g1 : ℤ
  g2 : ℤ
  deriving DecidableEq

def gamma (f : List ℕ → ℤ) : Gamma :=
  ⟨ie [4,3,2,1] f, ie [4,3,2] f + ie [4,3,1] f + ie [4,2,1] f, ie [4,2] f⟩

def Gamma.expand (g : Gamma) : Pol :=
  C g.g0 * U₀^4 + C g.g1 * X₀ * U₀^2 + C g.g2 * X₀^2

def Gamma.disc (g : Gamma) : ℤ := g.g1^2 - 4*g.g0*g.g2

def actual {P : Type*} [Preorder P] (r : P → ℕ) (t : P) (s : List ℕ) : ℤ :=
  Nat.card (Flags r s t)

section Registers

variable {A : Type*} [CommRing A]

private def advance (T : ℕ → A → A) (x : A) (n : ℕ) (s : A × A) (u : A) : A × A :=
  let a := s.1 + T n (u - s.1)
  (-x * a, a - s.2)

private def writeState (T : ℕ → A → A) (x : A) (b : ℕ → A) : ℕ → A × A
  | 0 => (0,0)
  | n+1 =>
    let s := writeState T x b n
    advance T x n s (b n + s.2)

private def chowRow (T : ℕ → A → A) (x : A) (b : ℕ → A) (n : ℕ) : A :=
  b n + (writeState T x b n).2

end Registers

section Layers

variable {P : Type*} [PartialOrder P] [Finite P]

local instance layerFintype (r : P → ℕ) (t : P) (i : ℕ) : Fintype (Layer r t i) :=
  Fintype.ofFinite _

private def L (r : P → ℕ) (i : ℕ) : (P → Pol) →ₗ[Pol] (P → Pol) where
  toFun f t := ∑ p : Layer r t i, f p.val
  map_add' f g := by funext t; simp [Finset.sum_add_distrib]
  map_smul' c f := by
    funext t
    change (∑ p : Layer r t i, c * f p.val) = c * ∑ p : Layer r t i, f p.val
    rw [Finset.mul_sum]

private def D (r : P → ℕ) (i : ℕ) := L r i - LinearMap.id

private def counts (r : P → ℕ) (s : List ℕ) (t : P) : Pol := C (actual r t s)
private def betaP (r : P → ℕ) (s : List ℕ) := ie s (counts r)

private theorem counts_cons (r : P → ℕ) (i : ℕ) (s : List ℕ) :
    counts r (i::s) = L r i (counts r s) := by
  funext t
  change C ((Nat.card (Σ p : Layer r t i, Flags r s p.val) : ℕ) : ℤ) =
    ∑ p : Layer r t i, C ((Nat.card (Flags r s p.val) : ℕ) : ℤ)
  rw [sigma_card, Nat.cast_sum, map_sum]

private theorem betaP_cons (r : P → ℕ) (i : ℕ) (s : List ℕ) :
    betaP r (i::s) = D r i (betaP r s) := by
  change ie s (fun t => counts r (i::t)) - ie s (counts r) =
    L r i (ie s (counts r)) - ie s (counts r)
  simp only [counts_cons]
  rw [ie_map (L r i) (fun _ _ => map_sub _ _ _) s (counts r)]

private theorem betaP_at (r : P → ℕ) (s : List ℕ) (t : P) :
    betaP r s t = C (ie s (actual r t)) := calc
  _ = ie s (fun w => counts r w t) :=
    (ie_map (fun v : P → Pol => v t) (fun _ _ => rfl) s (counts r)).symm
  _ = _ := ie_map (C : ℤ → Pol) (fun _ _ => map_sub _ _ _) s (actual r t)

private def stable {A : Type*} [AddCommGroup A] [Module Pol A] :
    ℕ → (List ℕ → A) → A
  | 0, f => f []
  | 1, f => U₀ • f [1]
  | n+2, f =>
    U₀ • stable (n+1) (fun s => f ((n+2)::s)) +
    X₀ • stable n (fun s => f ((n+2)::s))

private theorem stable_map {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module Pol A] [Module Pol B] (g : A →ₗ[Pol] B) :
    ∀ n (f : List ℕ → A), stable n (fun s => g (f s)) = g (stable n f)
  | 0, _ => rfl
  | 1, f => (g.map_smul _ _).symm
  | n+2, f => by
    simp only [stable, stable_map g (n+1) (fun s => f ((n+2)::s)),
      stable_map g n (fun s => f ((n+2)::s)), map_add, map_smul]

private def H (r : P → ℕ) (n : ℕ) : P → Pol := stable n (betaP r)

private def prev (r : P → ℕ) : ℕ → P → Pol
  | 0 => 0
  | n+1 => H r n

private def xRow (P : Type*) : P → Pol := fun _ => X

private theorem H_zero (r : P → ℕ) : H r 0 = 1 := by
  funext t
  change C ((Nat.card PUnit : ℕ) : ℤ) = (1 : Pol)
  simp

private theorem H_next (r : P → ℕ) (n : ℕ) :
    H r (n+1) = D r (n+1) (U₀ • H r n + X₀ • prev r n) := by
  cases n with
  | zero =>
    change U₀ • betaP r [1] = D r 1 (U₀ • betaP r [] + X₀ • 0)
    rw [betaP_cons]
    simp
  | succ n =>
    change U₀ • stable (n+1) (fun s => betaP r ((n+2)::s)) +
      X₀ • stable n (fun s => betaP r ((n+2)::s)) =
      D r (n+2) (U₀ • stable (n+1) (betaP r) + X₀ • stable n (betaP r))
    simp only [betaP_cons, stable_map, map_add, map_smul]

variable [BoundedOrder P]

private def seed : ℕ → P → Pol
  | 0 => by classical exact fun t => if t = ⊥ then 1 else 0
  | _+1 => 0

private theorem seed_layer (r : P → ℕ) (hb : r ⊥ = 0) : L r 0 seed_zero = 1
    := by
      funext t
      classical
      let b : Layer r t 0 := ⟨⊥,bot_le,hb⟩
      have he (z : Layer r t 0) : z.val = ⊥ ↔ z = b :=
        ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
      change (∑ z : Layer r t 0, if z.val = ⊥ then (1 : Pol) else 0) = 1
      simp [he]
  where
    seed_zero : P → Pol := seed 0

def dualChow (r : P → ℕ) : Pol :=
  chowRow (fun i => L r i) (xRow P) seed (r ⊤) ⊤

private theorem state_flags (r : P → ℕ) (hb : r ⊥ = 0) (n : ℕ) :
    writeState (fun i => L r i) (xRow P) seed (n+1) =
      (-xRow P * (H r n + prev r n), H r n) := by
  induction n with
  | zero =>
    have h : L r 0 (seed 0) = 1 := seed_layer r hb
    simp [writeState, advance, H_zero, prev, h]
  | succ n ih =>
    let x := xRow P
    let u := H r n
    let v := prev r n
    let T := L r (n+1)
    have h : 0 + u - (-x * (u + v)) = (1+x)*u + x*v := by ring
    have k : H r (n+1) = T ((1+x)*u + x*v) - ((1+x)*u + x*v) := H_next r n
    rw [writeState, ih]
    change (-x * (-x * (u+v) + T (0+u-(-x*(u+v)))),
      -x*(u+v) + T (0+u-(-x*(u+v))) - u) = (-x*(H r (n+1)+u), H r (n+1))
    rw [h,k]
    apply Prod.ext <;> dsimp only <;> ring

theorem rank_five (r : P → ℕ) (hb : r ⊥ = 0) (ht : r ⊤ = 5) :
    dualChow r = (gamma (actual r ⊤)).expand := by
  rw [dualChow, ht]
  change (seed 5 + (writeState (fun i => L r i) (xRow P) seed (4+1)).2) ⊤ = _
  rw [state_flags r hb 4]
  simp only [seed, zero_add, H, stable, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    betaP_at, Gamma.expand, gamma, map_add]
  ring

end Layers
end Chow

open Chow

private def census : List ℕ → ℤ
  | 4 :: rs => highWays rs
  | rs => ways rs 8 (17^4)

/- Only the right side is computed by reduction. The two rewrite rules
on the left are cardinality theorems about chains in the intersection lattice. -/
theorem coefficients_q17 :
    gamma (actual rank ⊤) =
      ⟨1367432169863264385040621589, 677031173160167651396287043,
       85823997163784007690567699⟩ := by
  have low (s : List ℕ) (h : s.all (fun i => decide (i < 4)) = true) :
      actual rank ⊤ s = (ways s 8 (17^4) : ℤ) := by
    exact congrArg Int.ofNat (low_flag_count s (by simpa [List.all_eq_true] using h))
  have high (s : List ℕ) (h : s.all (fun i => decide (i < 4)) = true) :
      actual rank ⊤ (4::s) = (highWays s : ℤ) := by
    exact congrArg Int.ofNat (hyperplane_flag_count s (by simpa [List.all_eq_true] using h))
  calc
    _ = gamma census := by
      simp (disch := decide) only [gamma, ie, high, low, census]
    _ = _ := by decide +kernel

end Chow17

open Chow17 Chow17.Chow

theorem dualChow_counterexample_q17 :
    let g := gamma (actual rank (⊤ : Flat))
    dualChow rank = g.expand ∧
      g.disc = -11062769241414341239970603495681493737981374532130995 ∧
      g.disc < 0 := by
  dsimp only
  refine ⟨rank_five rank rank_bot rank_top, ?_⟩
  rw [coefficients_q17]
  decide +kernel

#print axioms Chow17.rank_strict
#print axioms Chow17.low_flag_count
#print axioms Chow17.hyperplane_flag_count
#print axioms Chow17.Chow.rank_five
#print axioms Chow17.coefficients_q17
#print axioms dualChow_counterexample_q17
```

The file derives the three gamma coefficients from flags of the \(q=17\) intersection lattice and gives their exact negative discriminant; I could not run Lean here to confirm compilation.

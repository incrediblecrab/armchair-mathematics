```lean
import Mathlib

noncomputable section

open scoped BigOperators
open Module

namespace CFH17

universe u

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

abbrev Layer {P : Type*} [Preorder P] (r : P → ℕ) (z : P) (i : ℕ) :=
  {x : P // x ≤ z ∧ r x = i}

def Flags {P : Type u} [Preorder P] (r : P → ℕ) : List ℕ → P → Type u
  | [], _ => PUnit
  | i :: s, z => Σ x : Layer r z i, Flags r s x.val

private instance finiteFlags {P : Type*} [Preorder P] [Finite P]
    (r : P → ℕ) (s : List ℕ) (z : P) : Finite (Flags r s z) := by
  induction s generalizing z with
  | nil => exact inferInstanceAs (Finite PUnit)
  | cons i s ih =>
    change Finite (Σ x : Layer r z i, Flags r s x.val)
    letI (x : Layer r z i) : Finite (Flags r s x.val) := ih x.val
    infer_instance

private theorem sigma_card {I : Type*} [Fintype I] (D : I → Type*)
    [∀ i, Finite (D i)] :
    Nat.card (Σ i, D i) = ∑ i, Nat.card (D i) := by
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

private def grow (U : Submodule F V) (v : V) : Submodule F V :=
  U ⊔ Submodule.span F {v}

private theorem grow_le {U H : Submodule F V} (h : U ≤ H) {v : V} (hv : v ∈ H) :
    grow U v ≤ H := by
  refine sup_le h (Submodule.span_le.mpr ?_)
  intro x hx
  exact (show x = v from hx).symm ▸ hv

private theorem grow_dim [FiniteDimensional F V] {U : Submodule F V} {v : V}
    (hv : v ∉ U) : Module.finrank F (grow U v) = Module.finrank F U + 1 := by
  classical
  let L : Submodule F V := Submodule.span F {v}
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact hv U.zero_mem
  have hL : Module.finrank F L = 1 := by
    change Module.finrank F ↥(Submodule.span F ({v} : Set V)) = 1
    first | exact finrank_span_singleton hv0 | exact finrank_span_singleton F hv0 | exact?
  have hI : (U ⊓ L : Submodule F V) = ⊥ := by
    refine le_antisymm ?_ bot_le
    intro x hx
    have hu : x ∈ U := hx.1
    have hl : x ∈ Submodule.span F ({v} : Set V) := hx.2
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hl
    have he : a • v = x := ha
    by_cases h : a = 0
    · have hx0 : x = 0 := by simpa only [h, zero_smul] using he.symm
      exact hx0.symm ▸ (⊥ : Submodule F V).zero_mem
    · rw [← he] at hu
      exact (hv (by simpa [smul_smul, h] using U.smul_mem a⁻¹ hu)).elim
  have hd := Submodule.finrank_sup_add_finrank_inf_eq U L
  rw [hI, hL] at hd
  change Module.finrank F ↥(U ⊔ L : Submodule F V) = Module.finrank F U + 1
  simpa only [finrank_bot, Nat.add_zero] using hd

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
    rw [finish_dim k _ _ h.2, grow_dim h.1]
    omega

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
  apply GaloisField.finrank <;> decide

private theorem cardK : Fintype.card K = 17 ^ 4 := by
  simpa only [cardF, dimK] using (Module.card_eq_pow_finrank :
    Fintype.card K = Fintype.card F ^ Module.finrank F K)

private theorem params_card : Nat.card Params = 17 ^ 16 := by
  simp only [Params, Nat.card_eq_fintype_card, Fintype.card_prod, cardK]
  decide

section Sizes

variable {T : Type*} [Fintype T]

private def members (s : Set T) : Finset T := by classical exact s.toFinset

@[simp] private theorem mem_members {s : Set T} {x : T} : x ∈ members s ↔ x ∈ s := by
  classical
  simp [members]

private theorem coe_members (s : Set T) : (members s : Set T) = s :=
  Set.ext fun _ => mem_members

private theorem members_coe (s : Finset T) : members (s : Set T) = s :=
  Finset.ext fun _ => mem_members

private theorem members_mono {s t : Set T} (h : s ⊆ t) : members s ⊆ members t :=
  fun _ hx => mem_members.mpr (h (mem_members.mp hx))

def size (s : Set T) := (members s).card

private theorem size_ncard (s : Set T) : size s = s.ncard := calc
  _ = (↑(members s) : Set T).ncard := (Set.ncard_coe_finset _).symm
  _ = _ := congrArg Set.ncard (coe_members s)

private theorem size_one (a : T) : size {a} = 1 := by
  rw [size_ncard, Set.ncard_singleton]

private theorem size_empty : size (∅ : Set T) = 0 := by rw [size_ncard, Set.ncard_empty]

private theorem size_insert {a : T} {s : Set T} (h : a ∉ s) :
    size (insert a s) = size s + 1 := by
  classical
  have he : members (insert a s) = insert a (members s) := by ext x; simp
  have hn : a ∉ members s := fun hx => h (mem_members.mp hx)
  simp only [size, he, Finset.card_insert_of_notMem hn]

private theorem size_mono {s t : Set T} (h : s ⊆ t) : size s ≤ size t :=
  Finset.card_le_card (members_mono h)

private theorem eq_of_size {s t : Set T} (h : s ⊆ t) (hn : size t ≤ size s) : s = t := by
  have he : members s = members t := Finset.eq_of_subset_of_card_le (members_mono h) hn
  simpa only [coe_members] using congrArg (fun b : Finset T => (b : Set T)) he

private theorem subsets_count (s : Set T) (j : ℕ) :
    Nat.card {t : Set T // t ⊆ s ∧ size t = j} = (size s).choose j := by
  classical
  let S := (members s).powersetCard j
  let e : {t : Set T // t ⊆ s ∧ size t = j} ≃ ↥S :=
    { toFun := fun t => ⟨members t.val, Finset.mem_powersetCard.mpr
        ⟨members_mono t.2.1, t.2.2⟩⟩
      invFun := fun b => by
        have hb := Finset.mem_powersetCard.mp (show b.val ∈ (members s).powersetCard j from b.2)
        refine ⟨(b.val : Set T), fun _ hx => mem_members.mp (hb.1 hx), ?_⟩
        simpa only [size, members_coe] using hb.2
      left_inv := fun t => Subtype.ext (coe_members _)
      right_inv := fun b => Subtype.ext (members_coe _) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  exact Finset.card_powersetCard _ _

end Sizes

private theorem size_top : size (Set.univ : Set K) = 17 ^ 4 := by
  have h : members (Set.univ : Set K) = Finset.univ := by ext; simp
  simpa only [size, h, Finset.card_univ] using cardK

def wt (x : Box) := Module.finrank F x.1 + size x.2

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
  exact h.ne (Prod.ext (Submodule.eq_of_le_of_finrank_le h.le.1 (by omega))
    (eq_of_size h.le.2 (by omega)))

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

def block (c : Params) : Box := ((graph c).range, {c.1})

private theorem block_mem (c : Params) (z : V) :
    z ∈ (block c).1 ↔ z.2 = value c z.1 := by
  constructor
  · rintro ⟨t, ht⟩
    rw [← ht, graph_apply]
  · intro h
    exact ⟨z.1, Prod.ext rfl h.symm⟩

private theorem block_dim (c : Params) : Module.finrank F (block c).1 = 4 := by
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
    ⟨fun z => z.val.1, fun z w he =>
      Subtype.ext (Prod.ext he ((yc z).trans ((congrArg (value c) he).trans (yc w).symm)))⟩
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
      exact ha ((show t = c.1 from hc.2 ht).symm.trans (show t = d.1 from hd.2 ht))
    simpa only [he, size_empty, Nat.add_zero] using h3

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

private theorem hull_idem (x : Box) : hull (hull x) = hull x :=
  le_antisymm (le_sInf fun _ hz => hull_le hz.1 (hull_le hz.1 hz.2)) (le_hull _)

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
private def blockFlat (c : Params) : Flat :=
  ⟨block c, hull_gen (Or.inr (Or.inr ⟨c,rfl⟩))⟩

private theorem top_val : (⊤ : Flat).val = ⊤ := by
  let t : Flat := ⟨⊤, top_unique (le_hull _)⟩
  exact top_unique (show t ≤ ⊤ from le_top)

private theorem bot_weight : wt (⊥ : Box) = 0 := by
  change Module.finrank F (⊥ : Submodule F V) + size (∅ : Set K) = 0
  simp [size_empty]

private theorem bot_val : (⊥ : Flat).val = ⊥ := by
  let b := lowFlat (⊥ : Box) (by rw [bot_weight]; decide)
  exact bot_unique (show (⊥ : Flat) ≤ b from bot_le)

private theorem top_dim : Module.finrank F (⊤ : Box).1 = 8 := by
  change Module.finrank F (⊤ : Submodule F (K × K)) = 8
  simp [Module.finrank_prod, dimK]

private theorem top_large : 5 < wt (⊤ : Box) := by
  change 5 < Module.finrank F (⊤ : Box).1 + size (Set.univ : Set K)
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

def binom (n k : ℕ) := n.descFactorial k / k.factorial

private theorem choose_fast (n k : ℕ) : n.choose k = binom n k :=
  Nat.choose_eq_descFactorial_div_factorial ..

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

private def capturedEquiv (i j : ℕ) (hij : i+j=4) :
    (Σ c : Params, Below (block c) i j) ≃ {x : Cell i j // ∃ c, x.val ≤ block c} := by
  let f : (Σ c : Params, Below (block c) i j) → {x : Cell i j // ∃ c, x.val ≤ block c} :=
    fun s => ⟨s.2.val, s.1, s.2.2⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨c,x,hx⟩ ⟨d,y,hy⟩ he
    have ex : x = y := congrArg Subtype.val he
    subst y
    have ec : c = d := by
      by_contra hn
      have hh := common_weight hn hx hy
      rw [wt, x.2.1, x.2.2, hij] at hh
      omega
    subst d
    rfl
  · rintro ⟨x,c,hc⟩
    exact ⟨⟨c,x,hc⟩,rfl⟩

private theorem captured_count (i j : ℕ) (hij : i+j=4) :
    Nat.card {x : Cell i j // ∃ c, x.val ≤ block c} =
      17^16 * (gauss 17 4 i * Nat.choose 1 j) := by
  rw [← Nat.card_congr (capturedEquiv i j hij), ← params_card]
  apply uniform_card
  intro c
  rw [below_count, block_dim]
  change _ * (size {c.1}).choose j = _
  rw [size_one]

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
    (size (Set.univ : Set K)).choose j at h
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

abbrev Pol := Polynomial ℤ

def ie : List ℕ → (List ℕ → ℤ) → ℤ
  | [], f => f []
  | i :: s, f => ie s (fun t => f (i :: t)) - ie s f

structure Gamma where
  g0 : ℤ
  g1 : ℤ
  g2 : ℤ
  deriving DecidableEq

def gamma (f : List ℕ → ℤ) : Gamma :=
  ⟨ie [4,3,2,1] f, ie [4,3,2] f + ie [4,3,1] f + ie [4,2,1] f, ie [4,2] f⟩

def Gamma.expand (g : Gamma) : Pol :=
  Polynomial.C g.g0 * (1 + Polynomial.X)^4 +
  Polynomial.C g.g1 * Polynomial.X * (1 + Polynomial.X)^2 +
  Polynomial.C g.g2 * Polynomial.X^2

def Gamma.disc (g : Gamma) : ℤ := g.g1^2 - 4 * g.g0 * g.g2

section Chow

variable {P : Type*} [PartialOrder P] [Fintype P]

def flagCount (r : P → ℕ) (rs : List ℕ) (t : P) : ℤ := Nat.card (Flags r rs t)

private def flagRow (r : P → ℕ) (rs : List ℕ) : P → Pol :=
  fun t => Polynomial.C (flagCount r rs t)

private def visit (r : P → ℕ) (i : ℕ) : (P → Pol) →ₗ[Pol] (P → Pol) := by
  classical
  exact
    { toFun := fun f t => ∑ y : Layer r t i, f y.val
      map_add' := by intro f g; funext t; simp [Finset.sum_add_distrib]
      map_smul' := by
        intro c f
        funext t
        change (∑ y : Layer r t i, c * f y.val) = c * ∑ y : Layer r t i, f y.val
        rw [Finset.mul_sum] }

private theorem visit_flag (r : P → ℕ) (i : ℕ) (rs : List ℕ) :
    visit r i (flagRow r rs) = flagRow r (i :: rs) := by
  classical
  funext t
  change (∑ y : Layer r t i, (Polynomial.C (Nat.card (Flags r rs y.val) : ℤ) : Pol)) =
    Polynomial.C (Nat.card (Σ y : Layer r t i, Flags r rs y.val) : ℤ)
  rw [sigma_card]
  simp

private def bottom (P : Type*) [Bot P] (x : P) : Pol := by
  classical exact if x = ⊥ then 1 else 0

variable [BoundedOrder P]

private theorem visit_bottom (r : P → ℕ) (hb : r ⊥ = 0) :
    visit r 0 (bottom P) = flagRow r [] := by
  classical
  funext t
  let o : Layer r t 0 := ⟨⊥, bot_le, hb⟩
  have he (y : Layer r t 0) : y.val = ⊥ ↔ y = o :=
    ⟨fun h => Subtype.ext h, fun h => h ▸ rfl⟩
  change (∑ y : Layer r t 0, if y.val = ⊥ then (1 : Pol) else 0) = _
  simp [he, flagRow, flagCount, Flags]

private def seed (P : Type*) [Bot P] : ℕ → P → Pol
  | 0 => bottom P
  | _ + 1 => 0

private def advance (r : P → ℕ) (i : ℕ)
    (s : (P → Pol) × (P → Pol)) (b : P → Pol) : (P → Pol) × (P → Pol) :=
  let v := s.1 + visit r i (b - s.1)
  ((-Polynomial.X : Pol) • v, v - s.2)

private def writeState (r : P → ℕ) (b : ℕ → P → Pol) : ℕ → (P → Pol) × (P → Pol)
  | 0 => (0,0)
  | i+1 =>
    let s := writeState r b i
    advance r i s (b i + s.2)

private def chowRow (r : P → ℕ) (b : ℕ → P → Pol) (i : ℕ) : P → Pol :=
  b i + (writeState r b i).2

/-- The bottom-to-top entry of the stage-2 incidence inverse. -/
def dualChow (r : P → ℕ) : Pol := chowRow r (seed P) (r ⊤) ⊤

def dualGamma (r : P → ℕ) : Gamma := gamma (fun rs => flagCount r rs ⊤)

theorem rank_five_expansion (r : P → ℕ) (hb : r ⊥ = 0) (ht : r ⊤ = 5) :
    dualChow r = (dualGamma r).expand := by
  rw [dualChow, ht]
  simp only [chowRow, writeState, advance, seed, zero_add, add_zero, sub_zero,
    map_add, map_sub, map_smul, visit_bottom r hb, visit_flag]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    flagRow, dualGamma, Gamma.expand, gamma, ie, map_add, map_sub]
  ring

end Chow

noncomputable instance flatEnumeration : Fintype Flat := Fintype.ofFinite _

theorem coefficients_q17 :
    dualGamma rank =
      ⟨1367432169863264385040621589, 677031173160167651396287043,
       85823997163784007690567699⟩ := by
  have low (s : List ℕ) (h : s.all (fun i => decide (i < 4)) = true) :
      flagCount rank s ⊤ = (ways s 8 (17^4) : ℤ) := by
    exact congrArg Int.ofNat (low_flag_count s (by simpa [List.all_eq_true] using h))
  have high (s : List ℕ) (h : s.all (fun i => decide (i < 4)) = true) :
      flagCount rank (4::s) ⊤ = (highWays s : ℤ) := by
    exact congrArg Int.ofNat (hyperplane_flag_count s (by simpa [List.all_eq_true] using h))
  simp (disch := decide) only [dualGamma, gamma, ie, high, low] <;> decide +kernel

theorem dualChow_counterexample_q17 :
    dualChow rank = (dualGamma rank).expand ∧
      (dualGamma rank).disc = -11062769241414341239970603495681493737981374532130995 ∧
      (dualGamma rank).disc < 0 := by
  refine ⟨rank_five_expansion rank rank_bot rank_top, ?_⟩
  rw [coefficients_q17]
  decide +kernel

abbrev Chart (k : Type*) := Σ j : Fin 8, Fin j.val → k
abbrev Ground (k l : Type*) := Chart k ⊕ l
abbrev E17 := Ground F K

private def coords (p : Chart F) (j : Fin 8) : F :=
  if h : j.val < p.1.val then p.2 ⟨j.val, h⟩ else if j = p.1 then 1 else 0

private theorem chart_tests_le {U W : Submodule F (Fin 8 → F)}
    (h : ∀ p : Chart F, coords p ∈ U → coords p ∈ W) : U ≤ W := by
  classical
  intro x hx
  by_cases h0 : x = 0
  · rw [h0]
    exact W.zero_mem
  let s := Finset.univ.filter (fun j : Fin 8 => x j ≠ 0)
  have hs : s.Nonempty := by
    by_contra hn
    apply h0
    funext j
    change x j = 0
    by_contra hj
    exact hn ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let i := s.max' hs
  have him : i ∈ s := Finset.max'_mem s hs
  have hi : x i ≠ 0 := (Finset.mem_filter.mp him).2
  let p : Chart F := ⟨i, fun j => (x i)⁻¹ * x ⟨j.val, j.isLt.trans i.isLt⟩⟩
  have hn : coords p = (x i)⁻¹ • x := by
    funext j
    by_cases hj : j.val < i.val
    · simp [coords, p, hj, Pi.smul_apply, smul_eq_mul]
    · by_cases he : j = i
      · subst j
        simp [coords, p, hi, Pi.smul_apply, smul_eq_mul]
      · have hz : x j = 0 := by
          by_contra hne
          have hm : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
          have hle : j ≤ i := Finset.le_max' s j hm
          exact hj (show j < i from lt_of_le_of_ne hle he)
        simp [coords, p, hj, he, hz, Pi.smul_apply, smul_eq_mul]
  have hp : coords p ∈ U := by rw [hn]; exact U.smul_mem _ hx
  simpa only [hn, smul_smul, mul_inv_cancel₀ hi, one_smul] using W.smul_mem (x i) (h p hp)

private def frame : (Fin 8 → F) ≃ₗ[F] V :=
  ((Module.finBasis F V).reindex
    (finCongr (show Module.finrank F V = 8 by simp [V, Module.finrank_prod, dimK]))).equivFun.symm

private def point : E17 → Box
  | .inl p => (Submodule.span F {frame (coords p)}, ∅)
  | .inr a => (⊥, {a})

private def carrier (b : Box) : Set E17 := {e | point e ≤ b}

private theorem geo_mem (b : Box) (p : Chart F) :
    Sum.inl p ∈ carrier b ↔ frame (coords p) ∈ b.1 := by
  change (Submodule.span F {frame (coords p)} ≤ b.1 ∧ (∅ : Set K) ⊆ b.2) ↔ _
  simp [Submodule.span_le]

private theorem aux_mem (b : Box) (a : K) :
    Sum.inr a ∈ carrier b ↔ a ∈ b.2 := by
  change ((⊥ : Submodule F V) ≤ b.1 ∧ ({a} : Set K) ⊆ b.2) ↔ _
  simp

private theorem carrier_le {b d : Box} : carrier b ⊆ carrier d ↔ b ≤ d := by
  constructor
  · intro h
    constructor
    · have hh : b.1.comap frame.toLinearMap ≤ d.1.comap frame.toLinearMap :=
        chart_tests_le fun p hp => (geo_mem d p).mp (h ((geo_mem b p).mpr hp))
      intro v hv
      obtain ⟨x,rfl⟩ := frame.surjective v
      exact hh (show x ∈ b.1.comap frame.toLinearMap from hv)
    · intro a ha
      exact (aux_mem d a).mp (h ((aux_mem b a).mpr ha))
  · intro h e he
    exact (show point e ≤ b from he).trans h

private def sp (s : Set E17) : Flat :=
  ⟨hull (sSup (point '' s)), hull_idem _⟩

private theorem sp_le {s : Set E17} {z : Flat} : sp s ≤ z ↔ s ⊆ carrier z.val := by
  constructor
  · intro h e he
    exact (le_sSup (show point e ∈ point '' s from ⟨e,he,rfl⟩)).trans
      ((le_hull _).trans (show (sp s).val ≤ z.val from h))
  · intro h
    have h' : sSup (point '' s) ≤ z.val := by
      apply sSup_le
      rintro _ ⟨e,he,rfl⟩
      exact h he
    exact (hull_mono h').trans_eq z.2

private theorem unit_sp (s : Set E17) : s ⊆ carrier (sp s).val := sp_le.mp le_rfl

private theorem sp_mono {s t : Set E17} (h : s ⊆ t) : sp s ≤ sp t :=
  sp_le.mpr (h.trans (unit_sp t))

private theorem sp_carrier (z : Flat) : sp (carrier z.val) = z :=
  le_antisymm (sp_le.mpr (fun _ hx => hx)) (carrier_le.mp (unit_sp _))

private def R (s : Set E17) := rank (sp s)

private theorem R_mono {s t : Set E17} (h : s ⊆ t) : R s ≤ R t :=
  rank_strict.monotone (sp_mono h)

private theorem R_zero : R ∅ = 0 := by
  have h : sp ∅ = ⊥ := bot_unique (sp_le.mpr (Set.empty_subset _))
  simp only [R, h, rank_bot]

private theorem R_full : R Set.univ = 5 := by
  have h : sp Set.univ = ⊤ := top_unique
    (show (⊤ : Flat) ≤ sp Set.univ from
      (sp_carrier ⊤) ▸ sp_mono (Set.subset_univ (carrier (⊤ : Flat).val)))
  simp only [R, h, rank_top]

private theorem bound_box {b : Box} (h : wt b ≤ 4) :
    ∃ z : Flat, b ≤ z.val ∧ rank z ≤ wt b := by
  classical
  rcases lt_or_eq_of_le h with hl | he
  · exact ⟨lowFlat b hl, le_rfl, ((rank_low hl _).mpr rfl).le⟩
  · by_cases hc : ∃ c, b ≤ block c
    · obtain ⟨c,hc⟩ := hc
      exact ⟨blockFlat c, hc, (rank_block c).le.trans he.ge⟩
    · let z : Flat := ⟨b,hull_gen (Or.inr (Or.inl ⟨he,hc⟩))⟩
      exact ⟨z,le_rfl, ((four_iff z).mpr (Or.inl ⟨he,hc⟩)).le.trans he.ge⟩

private theorem wt_adjoin (b : Box) (e : E17) : wt (b ⊔ point e) ≤ wt b + 1 := by
  classical
  cases e with
  | inl p =>
    let v := frame (coords p)
    change Module.finrank F (grow b.1 v) + size (b.2 ∪ ∅) ≤
      Module.finrank F b.1 + size b.2 + 1
    rw [Set.union_empty]
    by_cases hv : v ∈ b.1
    · have he : grow b.1 v = b.1 :=
        le_antisymm (grow_le le_rfl hv) le_sup_left
      rw [he]
      omega
    · rw [grow_dim hv]
      omega
  | inr a =>
    change Module.finrank F ↥(b.1 ⊔ (⊥ : Submodule F V)) + size (b.2 ∪ {a}) ≤
      Module.finrank F b.1 + size b.2 + 1
    have he : b.2 ∪ {a} = insert a b.2 := by ext; simp [or_comm]
    rw [sup_bot_eq, he]
    by_cases ha : a ∈ b.2
    · rw [Set.insert_eq_of_mem ha]
      omega
    · rw [size_insert ha]
      omega

private theorem insert_sub {A : Type*} {a : A} {s t : Set A}
    (ha : a ∈ t) (hs : s ⊆ t) : insert a s ⊆ t := by
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl | hx
  · exact ha
  · exact hs hx

private theorem R_insert_le (e : E17) (s : Set E17) : R (insert e s) ≤ R s + 1 := by
  classical
  by_cases hs : R s < 4
  · have hw : wt (sp s).val = R s := (rank_low hs (sp s)).mp rfl
    let b := (sp s).val ⊔ point e
    have hb : wt b ≤ R s + 1 := (wt_adjoin _ _).trans_eq (congrArg (· + 1) hw)
    obtain ⟨z,hz,hr⟩ := bound_box (b := b) (by omega)
    have hsz : sp (insert e s) ≤ z := by
      apply sp_le.mpr
      exact insert_sub ((le_sup_right : point e ≤ b).trans hz)
        ((unit_sp s).trans (carrier_le.mpr ((le_sup_left : (sp s).val ≤ b).trans hz)))
    exact (rank_strict.monotone hsz).trans (hr.trans hb)
  · have h : R (insert e s) ≤ 5 :=
      (rank_strict.monotone (le_top : sp (insert e s) ≤ ⊤)).trans_eq rank_top
    omega

private theorem augment_rank {s t : Set E17} (h : R s < R t) :
    ∃ e ∈ t \ s, R (insert e s) = R s + 1 := by
  classical
  have hn : ¬ t ⊆ carrier (sp s).val := fun ht =>
    h.not_ge (rank_strict.monotone (sp_le.mpr ht))
  obtain ⟨e,het,he⟩ : ∃ e ∈ t, e ∉ carrier (sp s).val := by
    by_contra! hall
    exact hn hall
  have hlt : sp s < sp (insert e s) := lt_of_le_of_ne
    (sp_mono (Set.subset_insert _ _)) (by
      intro hh
      apply he
      rw [hh]
      exact unit_sp _ (Set.mem_insert _ _))
  have hl : R s < R (insert e s) := rank_strict hlt
  have hu := R_insert_le e s
  exact ⟨e,⟨het, fun hes => he (unit_sp s hes)⟩,by omega⟩

private def Independent (s : Set E17) : Prop := R s = size s

private theorem independent_empty : Independent ∅ := R_zero.trans size_empty.symm

private theorem union_bound (s : Set E17) (d : Finset E17) :
    R (s ∪ (d : Set E17)) ≤ R s + d.card := by
  classical
  induction d using Finset.induction_on with
  | empty => simp
  | @insert a d ha ih =>
    have he : s ∪ ((insert a d : Finset E17) : Set E17) = insert a (s ∪ (d : Set E17)) := by
      ext x
      simp only [Set.mem_union, Finset.mem_coe, Finset.mem_insert, Set.mem_insert_iff]
      tauto
    rw [he, Finset.card_insert_of_notMem ha]
    have hh := R_insert_le a (s ∪ (d : Set E17))
    omega

private theorem independent_down {s t : Set E17} (ht : Independent t) (h : s ⊆ t) :
    Independent s := by
  classical
  let d := members t \ members s
  have he : s ∪ (d : Set E17) = t := by
    ext x
    have hx : x ∈ s → x ∈ t := fun hs => h hs
    simp only [d, Set.mem_union, Finset.mem_coe, Finset.mem_sdiff, mem_members]
    tauto
  have hc : d.card + size s = size t :=
    Finset.card_sdiff_add_card_eq_card (members_mono h)
  have h1 := union_bound s d
  rw [he] at h1
  have h2 := union_bound (∅ : Set E17) (members s)
  rw [coe_members, Set.empty_union, R_zero, zero_add] at h2
  change R s ≤ size s at h2
  change R t = size t at ht
  change R s = size s
  omega

private theorem augment_indep {s t : Set E17} (hs : Independent s) (h : R s < R t) :
    ∃ e ∈ t \ s, Independent (insert e s) ∧ R (insert e s) = R s + 1 := by
  obtain ⟨e,he,hr⟩ := augment_rank h
  exact ⟨e,he,hr.trans ((congrArg (· + 1) hs).trans (size_insert he.2).symm),hr⟩

private theorem extend (s t : Set E17) (hs : Independent s) (hst : s ⊆ t) :
    ∃ j, s ⊆ j ∧ j ⊆ t ∧ Independent j ∧ R j = R t := by
  classical
  by_cases he : R s = R t
  · exact ⟨s,(fun _ hx => hx),hst,hs,he⟩
  · have hl := lt_of_le_of_ne (R_mono hst) he
    obtain ⟨a,ha,hi,hr⟩ := augment_indep hs hl
    obtain ⟨j,h₁,h₂,h₃,h₄⟩ := extend (insert a s) t hi (insert_sub ha.1 hst)
    exact ⟨j,(Set.subset_insert a s).trans h₁,h₂,h₃,h₄⟩
termination_by R t - R s
decreasing_by omega

private theorem maximal_in {s t : Set E17} (hs : Independent s) (hst : s ⊆ t)
    (hr : R s = R t) : Maximal (fun j => Independent j ∧ j ⊆ t) s := by
  refine ⟨⟨hs,hst⟩, ?_⟩
  intro j hj hsj
  have hj' : Independent j ∧ j ⊆ t := by assumption
  have hsj' : s ⊆ j := by assumption
  have hc : size j ≤ size s :=
    hj'.1.ge.trans ((R_mono hj'.2).trans (hr.ge.trans hs.le))
  exact (eq_of_size hsj' hc).ge

private theorem exists_max_in {s t : Set E17} (hs : Independent s) (hst : s ⊆ t) :
    ∃ j, s ⊆ j ∧ Maximal (fun j => Independent j ∧ j ⊆ t) j := by
  obtain ⟨j,hsj,hjt,hj,hr⟩ := extend s t hs hst
  exact ⟨j,hsj,maximal_in hj hjt hr⟩

private theorem maximal_full {s : Set E17} (hs : Independent s) :
    Maximal Independent s ↔ R s = R Set.univ := by
  constructor
  · intro hm
    by_contra hn
    have hl := lt_of_le_of_ne (R_mono (Set.subset_univ s)) hn
    obtain ⟨a,ha,hi,_⟩ := augment_indep hs hl
    have hsub : insert a s ⊆ s := hm.2 hi (Set.subset_insert _ _)
    exact ha.2 (hsub (Set.mem_insert _ _))
  · intro hr
    have hm := maximal_in hs (Set.subset_univ s) hr
    simpa only [Set.subset_univ, and_true] using hm

private theorem augment_max {s b : Set E17} (hs : Independent s)
    (hn : ¬ Maximal Independent s) (hb : Maximal Independent b) :
    ∃ e ∈ b \ s, Independent (insert e s) := by
  have he := (maximal_full hb.1).mp hb
  have hl := lt_of_le_of_ne (R_mono (Set.subset_univ s))
    (fun h => hn ((maximal_full hs).mpr h))
  obtain ⟨a,ha,hi,_⟩ := augment_indep hs (hl.trans_eq he.symm)
  exact ⟨a,ha,hi⟩

/-- Package the independence axioms before specializing the ground type, so
elaboration of the constructor does not unfold the finite field or its lattice. -/
open Matroid in
private def fromIndependence {A : Type*} [Finite A] (P : Set A → Prop)
    (h0 : P ∅)
    (down : ∀ {I J}, P J → I ⊆ J → P I)
    (aug : ∀ {I B}, P I → ¬ Maximal P I → Maximal P B →
      ∃ e ∈ B \ I, P (insert e I))
    (extendP : ∀ {I X}, P I → I ⊆ X →
      ∃ J, I ⊆ J ∧ Maximal (fun T => P T ∧ T ⊆ X) J) :
    IndepMatroid A := by
  classical
  have extendP' {I X : Set A} (hi : P I) (hx : I ⊆ X) :
      ∃ J, I ⊆ J ∧ Maximal (fun T => T ⊆ X ∧ P T) J := by
    simpa only [and_comm] using extendP hi hx
  constructor
  case E => exact Set.univ
  case Indep => exact P
  all_goals
    intros
    first
    | exact h0
    | apply down <;> assumption
    | apply aug <;> assumption
    | apply extendP <;> assumption
    | apply extendP' <;> assumption
    | exact Set.subset_univ _
    | trivial
    | have hm := extendP (by assumption) (by assumption)
      simpa only [and_comm] using hm
    | exact?

def exampleMatroid : Matroid E17 :=
  (fromIndependence Independent independent_empty
    (fun hj h => independent_down hj h)
    (fun hi hn hb => augment_max hi hn hb)
    (fun hi hx => exists_max_in hi hx)).matroid

private theorem ground_eq : exampleMatroid.E = Set.univ := rfl

private theorem basis_from_max {A : Type*} (M : Matroid A) {j s : Set A}
    (hm : Maximal (fun i => M.Indep i ∧ i ⊆ s) j) (hE : s ⊆ M.E) :
    M.IsBasis j s := by
  first
  | exact ⟨hm,hE⟩
  | exact ⟨hE,hm⟩
  | exact hm
  | exact?

private theorem basis_of_full {j s : Set E17} (hj : Independent j) (hjs : j ⊆ s)
    (hr : R j = R s) : exampleMatroid.IsBasis j s :=
  basis_from_max _ (maximal_in hj hjs hr) (Set.subset_univ _)

theorem example_eRk (s : Set E17) : exampleMatroid.eRk s = (R s : ℕ∞) := by
  obtain ⟨j,_,hjs,hj,hr⟩ := extend ∅ s independent_empty (Set.empty_subset _)
  have hb := basis_of_full hj hjs hr
  have hf := Set.toFinite j
  have hn : j.ncard = R s := (size_ncard j).symm.trans (hj.symm.trans hr)
  calc
    _ = j.encard := hb.encard_eq_eRk.symm
    _ = (j.ncard : ℕ∞) := hf.cast_ncard_eq.symm
    _ = _ := congrArg (fun n : ℕ => (n : ℕ∞)) hn

private theorem subset_cl (s : Set E17) : s ⊆ exampleMatroid.closure s := by
  have he : s ⊆ exampleMatroid.E := Set.subset_univ _
  first
  | exact exampleMatroid.subset_closure s he
  | exact exampleMatroid.subset_closure s
  | exact?

theorem example_closure (s : Set E17) : exampleMatroid.closure s = carrier (sp s).val := by
  let t := carrier (sp s).val
  have hst : s ⊆ t := unit_sp s
  have ht : sp t = sp s := sp_carrier _
  have hrt : R t = R s := congrArg rank ht
  obtain ⟨j,_,hjs,hj,hr⟩ := extend ∅ s independent_empty (Set.empty_subset _)
  have h₁ := (basis_of_full hj hjs hr).closure_eq_closure
  have h₂ := (basis_of_full hj (hjs.trans hst) (hr.trans hrt.symm)).closure_eq_closure
  have hcl : exampleMatroid.closure t = exampleMatroid.closure s := h₂.symm.trans h₁
  refine le_antisymm ?_ (show t ⊆ exampleMatroid.closure s from (subset_cl t).trans hcl.le)
  have he := exampleMatroid.eRk_closure_eq s
  rw [example_eRk, example_eRk] at he
  have hr' : R (exampleMatroid.closure s) = R s := by exact_mod_cast he
  have hsp : sp s = sp (exampleMatroid.closure s) := by
    by_contra hn
    exact (rank_strict (lt_of_le_of_ne (sp_mono (subset_cl s)) hn)).ne hr'.symm
  rw [hsp]
  exact unit_sp _

abbrev FlatSets {E : Type*} (M : Matroid E) := {s : Set E // M.IsFlat s}

private theorem flat_test {A : Type*} (M : Matroid A) (s : Set A) (hg : s ⊆ M.E) :
    M.IsFlat s ↔ M.closure s = s := by
  first
  | exact Iff.rfl
  | exact M.isFlat_iff_closure_eq
  | exact M.isFlat_iff_closure_eq s
  | exact?
  | constructor
    · intro h
      first | exact h.closure | exact?
    · intro h
      rw [← h]
      first | exact M.closure_isFlat _ | exact?

def flatsIso : Flat ≃o FlatSets exampleMatroid where
  toFun z := ⟨carrier z.val, (flat_test _ _ (Set.subset_univ _)).mpr
    (by rw [example_closure, sp_carrier])⟩
  invFun s := sp s.val
  left_inv z := sp_carrier z
  right_inv s := Subtype.ext ((example_closure s.val).symm.trans
    ((flat_test _ _ (Set.subset_univ _)).mp s.2))
  map_rel_iff' := by intro x y; exact carrier_le

theorem rank_preserved (z : Flat) : exampleMatroid.eRk (flatsIso z).val = (rank z : ℕ∞) := by
  rw [example_eRk]
  change ((rank (sp (carrier z.val)) : ℕ) : ℕ∞) = _
  rw [sp_carrier]

private theorem eRk_ground_eq {A : Type*} (M : Matroid A) : M.eRk M.E = M.eRank := by
  first | exact M.eRk_ground | solve | simp
        | exact?

theorem example_rank_five : exampleMatroid.eRank = 5 := by
  rw [← eRk_ground_eq, ground_eq, example_eRk, R_full] <;> rfl

/-- Compute on a presentation of the flat lattice. The rank supplied to the
incidence inverse is pulled back from the actual matroid flats. -/
def matroidDualChow {E P : Type*} [PartialOrder P] [BoundedOrder P] [Fintype P]
    (M : Matroid E) (e : P ≃o FlatSets M) : Pol :=
  dualChow (fun z => (M.eRk (e z).val).toNat)

theorem realized_polynomial : matroidDualChow exampleMatroid flatsIso = dualChow rank := by
  unfold matroidDualChow
  apply congrArg dualChow
  funext z
  rw [rank_preserved]
  rfl

end CFH17

open CFH17 in
theorem caiolo_ferroni_hoster_conjecture_false :
    ∃ M : Matroid (Ground (ZMod 17) (GaloisField 17 4)),
      M.E = Set.univ ∧ M.eRank = 5 ∧
      ∃ e : Flat ≃o FlatSets M,
        (∀ z, M.eRk (e z).val = (rank z : ℕ∞)) ∧
        ∃ g : Gamma, matroidDualChow M e = g.expand ∧
          g.disc = -11062769241414341239970603495681493737981374532130995 ∧
          g.disc < 0 := by
  exact ⟨exampleMatroid, ground_eq, example_rank_five, flatsIso, rank_preserved,
    dualGamma rank, realized_polynomial.trans dualChow_counterexample_q17.1,
    dualChow_counterexample_q17.2⟩

end

#print axioms CFH17.low_flag_count
#print axioms CFH17.hyperplane_flag_count
#print axioms CFH17.rank_five_expansion
#print axioms CFH17.coefficients_q17
#print axioms CFH17.dualChow_counterexample_q17
#print axioms CFH17.example_eRk
#print axioms CFH17.example_closure
#print axioms CFH17.flatsIso
#print axioms CFH17.rank_preserved
#print axioms CFH17.example_rank_five
#print axioms CFH17.realized_polynomial
#print axioms caiolo_ferroni_hoster_conjecture_false
```

The theorem exhibits a rank-five matroid at \(q=17\) whose flat-lattice dual Chow polynomial has negative gamma discriminant; I could not run the final Lean compilation here.

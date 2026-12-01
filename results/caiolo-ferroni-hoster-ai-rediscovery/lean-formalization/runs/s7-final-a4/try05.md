```lean
import Mathlib

noncomputable section

open scoped BigOperators
open Module

namespace CFH17

universe u

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

abbrev Layer {P : Type*} [Preorder P] (r : P → ℕ) (z : P) (i : ℕ) :=
  {x : P // x ≤ z ∧ r x = i}

/-- The entries of a flag are actual elements of the poset, largest first. -/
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

/- Count independent ordered vectors twice: by successive choices and by final span. -/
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
    first | exact finrank_span_singleton hv0 | exact finrank_span_singleton F hv0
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

private instance prime17 : Fact (Nat.Prime 17) := ⟨by decide⟩

abbrev F := ZMod 17
abbrev K := GaloisField 17 4
abbrev V := K × K
abbrev Box := Submodule F V × Set K
abbrev Params := K × K × K × K

private instance : Fintype K := Fintype.ofEquiv _ (Module.finBasis F K).equivFun.symm.toEquiv

private theorem cardF : Fintype.card F = 17 := ZMod.card _

private theorem dimK : Module.finrank F K = 4 := by
  apply GaloisField.finrank <;> decide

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
      have ht₁ : t = c.1 := hc.2 ht
      have ht₂ : t = d.1 := hd.2 ht
      exact ha (ht₁.symm.trans ht₂)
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

private def closeBox (x : Box) : Flat :=
  ⟨hull x, le_antisymm
    (le_sInf fun _ hz => hull_le hz.1 (hull_le hz.1 hz.2)) (le_hull _)⟩

private theorem closeBox_le {x : Box} {y : Flat} : closeBox x ≤ y ↔ x ≤ y.val :=
  ⟨fun h => (le_hull x).trans h, fun h => (hull_mono h).trans_eq y.2⟩

private def lowFlat (x : Box) (h : wt x < 4) : Flat := ⟨x, hull_gen (Or.inl h)⟩

private def blockFlat (c : Params) : Flat :=
  ⟨block c, hull_gen (Or.inr (Or.inr ⟨c,rfl⟩))⟩

private theorem bot_weight : wt (⊥ : Box) = 0 := by
  change Module.finrank F (⊥ : Submodule F V) + size ∅ = 0
  simp [size_empty]

instance : BoundedOrder Flat where
  top := ⟨⊤, top_unique (le_hull _)⟩
  le_top x := (le_top : x.val ≤ (⊤ : Box))
  bot := lowFlat ⊥ (by rw [bot_weight]; decide)
  bot_le x := (bot_le : (⊥ : Box) ≤ x.val)

private theorem top_val : (⊤ : Flat).val = (⊤ : Box) := rfl
private theorem bot_val : (⊥ : Flat).val = (⊥ : Box) := rfl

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

private abbrev Head : Option (Fin 5) → Type
  | none => Params
  | some i => Old i (4-i.val)

private def headMap : (Σ k, Head k) → Layer rank ⊤ 4
  | ⟨none,c⟩ => ⟨blockFlat c,le_top,rank_block c⟩
  | ⟨some i,x⟩ => by
    have hw : wt x.val.val = 4 := by
      rw [wt, x.val.2.1, x.val.2.2]
      have := i.isLt
      omega
    let y : Flat := ⟨x.val.val,hull_gen (Or.inr (Or.inl ⟨hw,x.2⟩))⟩
    exact ⟨y,le_top,(four_iff y).mpr (Or.inl ⟨hw,x.2⟩)⟩

private def headEquiv : (Σ k, Head k) ≃ Layer rank ⊤ 4 := by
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
        exact congrArg (fun c : Params => Sigma.mk (β := Head) none c) hxy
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
        exact congrArg (fun b : Old i (4-i.val) => Sigma.mk (β := Head) (some i) b)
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
  letI (k : Option (Fin 5)) : Finite (Head k) := by
    cases k <;> dsimp only [Head] <;> infer_instance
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
  have hn : Nat.card (Head none) = 17^16 := params_card
  have hs (i : Fin 5) : Nat.card (Head (some i)) =
      gauss 17 8 i * binom (17^4) (4-i.val) -
      17^16 * (gauss 17 4 i * binom 1 (4-i.val)) :=
    old_count i (4-i.val) (by have := i.isLt; omega)
  simpa only [highWays, Fintype.sum_option, hn, hs, a, Nat.add_comm] using h

/- Vector labels allow loops and parallel copies. The proof below identifies
the entire ordered set of flats with the one just enumerated. -/
abbrev Ground := V ⊕ K

private def points (x : Box) : Set Ground := Sum.elim (fun v => v ∈ x.1) (fun a => a ∈ x.2)

private def raw (S : Set Ground) : Box :=
  (Submodule.span F (Sum.inl ⁻¹' S), Sum.inr ⁻¹' S)

private theorem raw_le {S : Set Ground} {x : Box} : raw S ≤ x ↔ S ⊆ points x := by
  constructor
  · intro h e he
    cases e with
    | inl v => exact h.1 (Submodule.subset_span he)
    | inr a => exact h.2 he
  · intro h
    exact ⟨Submodule.span_le.mpr (fun v hv => h (show Sum.inl v ∈ S from hv)),
      fun a ha => h (show Sum.inr a ∈ S from ha)⟩

private theorem raw_points (x : Box) : raw (points x) = x :=
  Prod.ext (Submodule.span_eq _) rfl

private theorem points_le {x y : Box} : points x ⊆ points y ↔ x ≤ y := by
  rw [← raw_le, raw_points]

private def spanFlat (S : Set Ground) : Flat := closeBox (raw S)

private theorem span_le {S : Set Ground} {x : Flat} :
    spanFlat S ≤ x ↔ S ⊆ points x.val := closeBox_le.trans raw_le

private theorem sub_span (S : Set Ground) : S ⊆ points (spanFlat S).val := span_le.mp le_rfl

private theorem span_mono {I J : Set Ground} (h : I ⊆ J) : spanFlat I ≤ spanFlat J :=
  span_le.mpr (h.trans (sub_span J))

private theorem span_points (x : Flat) : spanFlat (points x.val) = x := by
  apply Subtype.ext
  change hull (raw (points x.val)) = x.val
  rw [raw_points, x.property]

private theorem points_top : points (⊤ : Box) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro e
  cases e with
  | inl v => change v ∈ (⊤ : Submodule F V); simp
  | inr a => exact Set.mem_univ a

private def rho (S : Set Ground) := rank (spanFlat S)

private theorem rho_empty : rho ∅ = 0 := by
  have h : spanFlat ∅ = ⊥ := bot_unique (span_le.mpr (Set.empty_subset _))
  exact (congrArg rank h).trans rank_bot

private theorem rho_univ : rho Set.univ = 5 := by
  have he : points (⊤ : Flat).val = Set.univ := points_top
  unfold rho
  rw [← he, span_points, rank_top]

private theorem rho_mono {I J : Set Ground} (h : I ⊆ J) : rho I ≤ rho J :=
  rank_strict.monotone (span_mono h)

private def adjoin (x : Box) : Ground → Box
  | .inl v => (grow x.1 v, x.2)
  | .inr a => (x.1, insert a x.2)

private theorem adjoin_le (x y : Box) (e : Ground) :
    adjoin x e ≤ y ↔ x ≤ y ∧ e ∈ points y := by
  cases e with
  | inl v =>
    constructor
    · intro h
      exact ⟨⟨(show x.1 ≤ grow x.1 v from le_sup_left).trans h.1, h.2⟩,
        h.1 ((show Submodule.span F {v} ≤ grow x.1 v from le_sup_right)
          (Submodule.subset_span (by simp)))⟩
    · rintro ⟨h,hv⟩
      exact ⟨grow_le h.1 hv, h.2⟩
  | inr a =>
    constructor
    · intro h
      exact ⟨⟨h.1, (Set.subset_insert _ _).trans h.2⟩, h.2 (Set.mem_insert _ _)⟩
    · rintro ⟨h,ha⟩
      exact ⟨h.1, Set.insert_subset ha h.2⟩

private theorem adjoin_wt (x : Box) (e : Ground) : wt (adjoin x e) ≤ wt x + 1 := by
  classical
  cases e with
  | inl v =>
    change Module.finrank F (grow x.1 v) + size x.2 ≤ Module.finrank F x.1 + size x.2 + 1
    by_cases hv : v ∈ x.1
    · have hg : grow x.1 v = x.1 := le_antisymm (grow_le le_rfl hv) le_sup_left
      rw [hg]
      omega
    · rw [grow_dim hv]
      omega
  | inr a =>
    have hm : members (insert a x.2) = insert a (members x.2) := by ext; simp
    change Module.finrank F x.1 + (members (insert a x.2)).card ≤
      Module.finrank F x.1 + (members x.2).card + 1
    rw [hm]
    have h : (insert a (members x.2)).card ≤ (members x.2).card + 1 :=
      Finset.card_insert_le _ _
    omega

private theorem closeBox_bound (x : Box) (hw : wt x ≤ 4) : rank (closeBox x) ≤ wt x := by
  by_cases hl : wt x < 4
  · have e : closeBox x = lowFlat x hl := Subtype.ext (hull_gen (Or.inl hl))
    rw [e]
    exact ((rank_low hl _).mpr rfl).le
  have h4 : wt x = 4 := by omega
  by_cases hb : ∃ c, x ≤ block c
  · obtain ⟨c,hc⟩ := hb
    have hs : closeBox x ≤ blockFlat c := closeBox_le.mpr hc
    exact (rank_strict.monotone hs).trans_eq ((rank_block c).trans h4.symm)
  · let z : Flat := ⟨x,hull_gen (Or.inr (Or.inl ⟨h4,hb⟩))⟩
    have he : closeBox x = z := Subtype.ext z.2
    rw [he,h4]
    exact ((four_iff z).mpr (Or.inl ⟨h4,hb⟩)).le

private theorem insert_bound (e : Ground) (S : Set Ground) : rho (insert e S) ≤ rho S + 1 := by
  let x := spanFlat S
  by_cases h : rank x < 4
  · have hx : wt x.val = rank x := (rank_low h x).mp rfl
    let y := closeBox (adjoin x.val e)
    have hy : adjoin x.val e ≤ y.val := le_hull _
    obtain ⟨hxy,he⟩ := (adjoin_le x.val y.val e).mp hy
    have hs : spanFlat (insert e S) ≤ y :=
      span_le.mpr (Set.insert_subset he ((sub_span S).trans (points_le.mpr hxy)))
    have hw := adjoin_wt x.val e
    have hb : wt (adjoin x.val e) ≤ 4 := by omega
    exact (rank_strict.monotone hs).trans
      ((closeBox_bound _ hb).trans (by simpa only [hx] using hw))
  · have hm := rho_mono (Set.subset_univ (insert e S))
    rw [rho_univ] at hm
    change rho (insert e S) ≤ rank x + 1
    omega

private theorem insert_eq_iff (p : Ground) (S : Set Ground) :
    rho (insert p S) = rho S ↔ p ∈ points (spanFlat S).val := by
  have hle := span_mono (Set.subset_insert p S)
  constructor
  · intro h
    have e : spanFlat S = spanFlat (insert p S) := by
      by_contra hn
      exact (rank_strict (lt_of_le_of_ne hle hn)).ne h.symm
    rw [e]
    exact sub_span _ (Set.mem_insert p S)
  · intro hp
    exact congrArg rank (le_antisymm
      (span_le.mpr (Set.insert_subset hp (sub_span S))) hle)

private theorem raise_rank {I S : Set Ground} (h : rho I < rho S) :
    ∃ p ∈ S, p ∉ I ∧ rho (insert p I) = rho I + 1 := by
  classical
  have hn : ¬ S ⊆ points (spanFlat I).val :=
    fun hs => h.not_ge (rank_strict.monotone (span_le.mpr hs))
  obtain ⟨p,hp,hnp⟩ := Set.not_subset.mp hn
  have hh := (insert_eq_iff p I).not.mpr hnp
  have hl := rho_mono (Set.subset_insert p I)
  have hu := insert_bound p I
  exact ⟨p,hp,fun he => hnp (sub_span I he),by omega⟩

private theorem union_bound (I T : Set Ground) : rho (I ∪ T) ≤ rho I + T.ncard := by
  classical
  have aux (s : Finset Ground) : rho (I ∪ (s : Set Ground)) ≤ rho I + s.card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hp ih =>
      have he : I ∪ (↑(insert p s) : Set Ground) = insert p (I ∪ (s : Set Ground)) := by
        ext t
        simp [or_comm, or_left_comm, or_assoc]
      rw [he]
      have hh := insert_bound p (I ∪ (s : Set Ground))
      simp only [Finset.card_insert_of_notMem hp]
      omega
  have he : (↑T.toFinset : Set Ground) = T := by simp
  have hc : T.toFinset.card = T.ncard := by rw [← Set.ncard_coe_finset, he]
  simpa only [he,hc] using aux T.toFinset

private theorem rho_card (I : Set Ground) : rho I ≤ I.ncard := by
  simpa [rho_empty] using union_bound ∅ I

private def Ind (I : Set Ground) : Prop := rho I = I.ncard
private def Base (I : Set Ground) : Prop := Ind I ∧ rho I = 5

private theorem ind_down {I J : Set Ground} (h : I ⊆ J) (hj : Ind J) : Ind I := by
  have he : I ∪ (J \ I) = J := by
    ext x
    simp only [Set.mem_union,Set.mem_sdiff]
    constructor
    · exact fun a => a.elim (fun hi => h hi) And.left
    · intro hx
      by_cases hi : x ∈ I <;> simp [hi,hx]
  have hd : (J \ I).ncard = J.ncard - I.ncard := Set.ncard_sdiff h
  have hb := union_bound I (J \ I)
  rw [he, hd] at hb
  have hh := rho_card I
  have hc := Set.ncard_le_ncard h
  change rho J = J.ncard at hj
  unfold Ind
  omega

private theorem card_insert {p : Ground} {S : Set Ground} (hp : p ∉ S) :
    (insert p S).ncard = S.ncard + 1 := Set.ncard_insert_of_notMem hp

private theorem extend_ind (I S : Set Ground) (hI : Ind I) (hle : I ⊆ S) :
    ∃ J, I ⊆ J ∧ J ⊆ S ∧ Ind J ∧ rho J = rho S := by
  suffices H : ∀ n J, rho S - rho J = n → Ind J → J ⊆ S →
      ∃ T, J ⊆ T ∧ T ⊆ S ∧ Ind T ∧ rho T = rho S from H _ _ rfl hI hle
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro J hn hj hs
    rcases (rho_mono hs).lt_or_eq with hr | hr
    · obtain ⟨p,hp,hout,hinc⟩ := raise_rank hr
      have hi : Ind (insert p J) := hinc.trans
        ((congrArg (· + 1) hj).trans (card_insert hout).symm)
      obtain ⟨T,hT,hTS,hTi,hTr⟩ := ih (rho S - rho (insert p J)) (by omega)
        (insert p J) rfl hi (Set.insert_subset hp hs)
      exact ⟨T,(Set.subset_insert p J).trans hT,hTS,hTi,hTr⟩
    · exact ⟨J,(fun _ hx => hx),hs,hj,hr⟩

private theorem ind_iff_base (I : Set Ground) : Ind I ↔ ∃ B, Base B ∧ I ⊆ B := by
  constructor
  · intro hI
    obtain ⟨B,hIB,_,hi,hr⟩ := extend_ind I _ hI (Set.subset_univ I)
    exact ⟨B,⟨hi,hr.trans rho_univ⟩,hIB⟩
  · rintro ⟨B,hB,h⟩
    exact ind_down h hB.1

private theorem base_exists : ∃ B, Base B := by
  obtain ⟨B,hB,_⟩ := (ind_iff_base ∅).mp (by simp [Ind,rho_empty])
  exact ⟨B,hB⟩

private theorem exchange_base {B C : Set Ground} (hB : Base B) (hC : Base C)
    {e : Ground} (he : e ∈ B \ C) :
    ∃ f ∈ C \ B, Base (insert f (B \ {e})) := by
  let I := B \ {e}
  have hi : Ind I := ind_down Set.sdiff_subset hB.1
  have hn : e ∉ I := fun h => h.2 rfl
  have heq : insert e I = B := by
    ext p
    by_cases h : p = e <;> simp [I,h,he.1]
  have hc := card_insert hn
  rw [heq] at hc
  have ri : rho I = 4 := by
    have a : rho I = I.ncard := hi
    have b : rho B = B.ncard := hB.1
    have c := hB.2
    omega
  obtain ⟨f,hf,hout,hr⟩ := raise_rank (I := I) (S := C) (by rw [ri,hC.2]; decide)
  have hfb : f ∉ B := by
    intro h
    exact hout ⟨h,fun he' => he.2 ((show f = e from he') ▸ hf)⟩
  exact ⟨f,⟨hf,hfb⟩,hr.trans ((congrArg (· + 1) hi).trans (card_insert hout).symm),
    by rw [hr,ri]⟩

private theorem max_inside (P : Set Ground → Prop) {I X : Set Ground}
    (hi : P I) (hx : I ⊆ X) :
    ∃ J, I ⊆ J ∧ Maximal (fun T => P T ∧ T ⊆ X) J := by
  classical
  let s := Finset.univ.filter (fun J : Set Ground => I ⊆ J ∧ P J ∧ J ⊆ X)
  have mem (J : Set Ground) : J ∈ s ↔ I ⊆ J ∧ P J ∧ J ⊆ X := by simp [s]
  obtain ⟨J,hJ,hm⟩ := Finset.exists_max_image s Set.ncard
    (show s.Nonempty from ⟨I,(mem I).mpr ⟨(fun _ h => h),hi,hx⟩⟩)
  obtain ⟨hIJ,hp,hx'⟩ := (mem J).mp hJ
  refine ⟨J,hIJ,⟨hp,hx'⟩,?_⟩
  intro T ht hJT
  have ht' := hm T ((mem T).mpr ⟨hIJ.trans hJT,ht⟩)
  by_contra hn
  have hlt := Set.ncard_lt_ncard (lt_of_le_not_ge hJT hn) (Set.toFinite _)
  omega

private theorem ind_maximality (X : Set Ground) : Matroid.ExistsMaximalSubsetProperty Ind X := by
  classical
  first
  | unfold Matroid.ExistsMaximalSubsetProperty
    intro I
    intros
    obtain ⟨J,hIJ,hm⟩ := max_inside Ind (I := I) (X := X) (by aesop) (by aesop)
    have hJ : Ind J := hm.1.1
    have hX : J ⊆ X := hm.1.2
    have hmax {T : Set Ground} (hp : Ind T) (ht : T ⊆ X) (h : J ⊆ T) : T ⊆ J :=
      hm.2 ⟨hp,ht⟩ h
    have hrev : Maximal (fun T => T ⊆ X ∧ Ind T) J := by
      simpa only [and_comm] using hm
    first
    | exact ⟨J,hIJ,hm⟩
    | exact ⟨J,hIJ,hrev⟩
    | refine ⟨J, ?_⟩
      simp only [Maximal, Set.mem_setOf_eq] at *
      aesop (add safe apply le_antisymm)
  | have hfin := X.toFinite
    exact?

def counterMatroid : Matroid Ground := by
  classical
  constructor
  case E => exact Set.univ
  case IsBase => exact Base
  try case Indep => exact Ind
  case maximality => exact fun X _ => ind_maximality X
  all_goals first
    | exact base_exists
    | exact fun _ => ind_iff_base _
    | exact fun _ _ => Set.subset_univ _
    | (repeat' intro; solve_by_elim [exchange_base])
    | exact?

private theorem model_ground : counterMatroid.E = Set.univ := rfl

private theorem model_ind (I : Set Ground) : counterMatroid.Indep I ↔ Ind I := Iff.rfl

private theorem encard_nat (S : Set Ground) : S.encard = (S.ncard : ℕ∞) :=
  S.toFinite.cast_ncard_eq.symm

theorem model_rank (S : Set Ground) : counterMatroid.eRk S = (rho S : ℕ∞) := by
  have hE : S ⊆ counterMatroid.E := Set.subset_univ _
  obtain ⟨I,hI⟩ := counterMatroid.exists_isBasis S hE
  have hi : Ind I := (model_ind _).mp hI.indep
  have hc : I.encard = counterMatroid.eRk S := hI.encard_eq_eRk
  obtain ⟨J,_,hJS,hJ,hr⟩ := extend_ind ∅ S (by simp [Ind,rho_empty]) (Set.empty_subset _)
  have hJi := (model_ind J).mpr hJ
  have hJc : counterMatroid.eRk J = J.encard := hJi.eRk_eq_encard
  have hIJ : I ⊆ S := hI.subset
  apply le_antisymm
  · rw [← hc, encard_nat, ← (show rho I = I.ncard from hi)]
    exact_mod_cast rho_mono hIJ
  · rw [← hr, show rho J = J.ncard from hJ, ← encard_nat, ← hJc]
    exact counterMatroid.eRk_mono hJS

private theorem model_closure (S : Set Ground) :
    counterMatroid.closure S = points (spanFlat S).val := by
  ext p
  have hp : p ∈ counterMatroid.E := Set.mem_univ _
  have step : p ∈ counterMatroid.closure S ↔
      counterMatroid.eRk (insert p S) = counterMatroid.eRk S := by
    constructor
    · intro h
      have he : counterMatroid.closure (insert p S) = counterMatroid.closure S :=
        Matroid.closure_insert_eq_of_mem_closure h
      have ec (T : Set Ground) : counterMatroid.eRk (counterMatroid.closure T) =
          counterMatroid.eRk T := by first | solve | simp | exact?
      rw [← ec (insert p S), he, ec]
    · intro he
      by_contra hn
      have hd : p ∈ counterMatroid.E \ counterMatroid.closure S := ⟨hp,hn⟩
      have inc : counterMatroid.eRk (insert p S) = counterMatroid.eRk S + 1 :=
        Matroid.eRk_insert_eq_add_one hd
      rw [he, model_rank] at inc
      exact (show rho S ≠ rho S + 1 by omega) (by exact_mod_cast inc)
  rw [step, model_rank, model_rank, ← insert_eq_iff]
  simp

abbrev Flats {E : Type*} (M : Matroid E) := {S : Set E // M.IsFlat S}

def bottomFlat {E : Type*} (M : Matroid E) : Flats M := ⟨_, M.isFlat_closure ∅⟩
def topFlat {E : Type*} (M : Matroid E) : Flats M := ⟨M.E, M.ground_isFlat⟩
def matRank {E : Type*} (M : Matroid E) (x : Flats M) := (M.eRk x.val).toNat

def flatIso : Flat ≃o Flats counterMatroid where
  toFun x := ⟨points x.val, by
    have he := model_closure (points x.val)
    rw [span_points] at he
    exact he ▸ counterMatroid.isFlat_closure (points x.val)⟩
  invFun S := spanFlat S.val
  left_inv := span_points
  right_inv S := by
    apply Subtype.ext
    change points (spanFlat S.val).val = S.val
    rw [← model_closure]
    have hs := S.property
    first | exact hs.closure | exact hs.closure_eq | exact?
  map_rel_iff' := points_le

private theorem iso_rank (x : Flat) : matRank counterMatroid (flatIso x) = rank x := by
  change (counterMatroid.eRk (points x.val)).toNat = _
  simp [model_rank,rho,span_points]

private theorem iso_top : flatIso ⊤ = topFlat counterMatroid := Subtype.ext points_top

private theorem iso_bot : flatIso ⊥ = bottomFlat counterMatroid := by
  apply Subtype.ext
  change points (⊥ : Flat).val = counterMatroid.closure ∅
  have e : spanFlat ∅ = ⊥ := bot_unique (span_le.mpr (Set.empty_subset _))
  rw [model_closure,e]

private def layerIso {P Q : Type} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) {r : P → ℕ} {s : Q → ℕ} (h : ∀ x, s (e x) = r x) (t : P) (i : ℕ) :
    Layer r t i ≃ Layer s (e t) i where
  toFun x := ⟨e x.val,e.monotone x.2.1,(h _).trans x.2.2⟩
  invFun y := ⟨e.symm y.val,by simpa using e.symm.monotone y.2.1,
    by simpa using (h (e.symm y.val)).symm.trans (by simpa using y.2.2)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply _)
  right_inv y := Subtype.ext (e.apply_symm_apply _)

private def flagsIso {P Q : Type} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) {r : P → ℕ} {s : Q → ℕ} (h : ∀ x, s (e x) = r x) :
    (l : List ℕ) → (t : P) → Flags r l t ≃ Flags s l (e t)
  | [], _ => Equiv.refl _
  | i :: l, t => Equiv.sigmaCongr (layerIso e h t i) (fun x => flagsIso e h l x.val)

namespace Incidence

open Polynomial
open scoped Classical

abbrev Pol := Polynomial ℤ
abbrev Row (P : Type*) := P → Pol
local notation "X₀" => (Polynomial.X : Pol)

variable {P : Type*} [PartialOrder P] [Finite P]

private instance layerEnum (r : P → ℕ) (t : P) (i : ℕ) : Fintype (Layer r t i) :=
  Fintype.ofFinite _

private instance predEnum (t : P) : Fintype {p : P // p < t} := Fintype.ofFinite _

/-- Right incidence convolution on rows, splitting off the diagonal. -/
def rightMul (k : P → P → Pol) (f : Row P) (t : P) : Pol :=
  f t * k t t + ∑ p : {p : P // p < t}, f p.val * k p.val t

def zeta (r : P → ℕ) (c : Pol) : Row P → Row P :=
  rightMul (fun p t => c ^ (r t - r p))

/-- Right multiplication by `(χ.rev).sgn = Z(-X)⁻¹ Z(-1)`. -/
def characteristic (r : P → ℕ) (f : Row P) : Row P :=
  zeta r (-1) (Function.invFun (zeta r (-X₀)) f)

/-- Right multiplication by the negative reduced kernel, with unit diagonal:
`(1-X)(-κ̄) = κ - Xδ`. -/
def negativeReduced (r : P → ℕ) (f : Row P) (t : P) : Pol :=
  Function.invFun (fun q : Pol => (1-X₀)*q) (characteristic r f t - X₀ * f t)

def unitRow (o : P) (p : P) : Pol := if p = o then 1 else 0

/-- CFH Definitions 2.4 and 3.1: the `(o,t)` entry of the inverse of `-κ̄`. -/
def paperDualChow (r : P → ℕ) (o t : P) : Pol :=
  Function.invFun (negativeReduced r) (unitRow o) t

private def L (r : P → ℕ) (i : ℕ) : Row P →ₗ[Pol] Row P where
  toFun f t := ∑ p : Layer r t i, f p.val
  map_add' f g := by funext t; simp [Finset.sum_add_distrib]
  map_smul' c f := by
    funext t
    change (∑ p : Layer r t i, c * f p.val) = c * ∑ p : Layer r t i, f p.val
    rw [Finset.mul_sum]

private theorem L_congr (r : P → ℕ) (i : ℕ) {f g : Row P}
    (h : ∀ p, r p = i → f p = g p) : L r i f = L r i g := by
  funext t
  exact Finset.sum_congr rfl (fun (p : Layer r t i) _ => h _ p.2.2)

private def predLayers (r : P → ℕ) (hr : StrictMono r) (t : P) :
    (Σ i : Fin (r t), Layer r t i.val) ≃ {p : P // p < t} where
  toFun z := ⟨z.2.val, lt_of_le_of_ne z.2.2.1 (fun he => by
    have hrt : r t = z.1.val := he ▸ z.2.2.2
    exact z.1.isLt.ne hrt.symm)⟩
  invFun p := ⟨⟨r p.val,hr p.2⟩,p.val,p.2.le,rfl⟩
  left_inv := by
    rintro ⟨⟨i,hi⟩,p,hpt,hp⟩
    subst i
    rfl
  right_inv _ := rfl

private theorem sum_pred (r : P → ℕ) (hr : StrictMono r) (t : P) (f : Row P) :
    (∑ p : {p : P // p < t}, f p.val) =
      ∑ i : Fin (r t), ∑ p : Layer r t i.val, f p.val := by
  let e := predLayers r hr t
  calc
    _ = ∑ z : Σ i : Fin (r t), Layer r t i.val, f (e z).val :=
      (e.sum_comp (fun p : {p : P // p < t} => f p.val)).symm
    _ = _ := by rw [Fintype.sum_sigma]

variable {S : Type*}

private def scan (r : P → ℕ) (step : ℕ → S → Row P → S)
    (s : S) (b : Row P) : ℕ → S
  | 0 => s
  | n+1 => step n (scan r step s b n) (L r n b)

private def emit (r : P → ℕ) (out : S → Row P) (v : ℕ → S) : Row P :=
  fun t => out (v (r t)) t

private theorem layer_emit (r : P → ℕ) (out : S → Row P) (v : ℕ → S) (n : ℕ) :
    L r n (emit r out v) = L r n (out (v n)) := by
  apply L_congr
  intro p hp
  simp [emit,hp]

private def undoStep (r : P → ℕ) (step : ℕ → S → Row P → S)
    (out : S → Row P) (n : ℕ) (s : S) (u : Row P) : S :=
  step n s (u - L r n (out s))

private theorem scan_undo (r : P → ℕ) (step : ℕ → S → Row P → S)
    (out : S → Row P) (s : S) (b : Row P) :
    scan r (undoStep r step out) s (b + emit r out (scan r step s b)) = scan r step s b := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => simp [scan, undoStep, ih, layer_emit]

private theorem scan_redo (r : P → ℕ) (step : ℕ → S → Row P → S)
    (out : S → Row P) (s : S) (h : Row P) :
    scan r step s (h - emit r out (scan r (undoStep r step out) s h)) =
      scan r (undoStep r step out) s h := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => simp only [scan, ih, map_sub, layer_emit, undoStep]

private def sweep (r : P → ℕ) (step : ℕ → S → Row P → S)
    (out : S → Row P) (s : S) : Row P ≃ Row P where
  toFun b := b + emit r out (scan r step s b)
  invFun h := h - emit r out (scan r (undoStep r step out) s h)
  left_inv b := by simp [scan_undo]
  right_inv h := by simp [scan_redo]

private def weighted (r : P → ℕ) (a : Pol) : Row P ≃ Row P :=
  sweep r (fun _ s u => a • (s + u)) id 0

private def history (r : P → ℕ) (a : Pol) (f : Row P) : ℕ → Row P :=
  scan r (fun _ s u => a • (s + u)) 0 f

private theorem history_sum (r : P → ℕ) (a : Pol) (f : Row P) (t : P) (n : ℕ) :
    history r a f n t = ∑ i : Fin n, a ^ (n-i.val) * L r i.val f t := by
  induction n with
  | zero => simp [history,scan]
  | succ n ih =>
    change a * (history r a f n t + L r n f t) = _
    rw [ih,mul_add,Finset.mul_sum,Fin.sum_univ_castSucc]
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro i _
      change a * (a^(n-i.val) * L r i.val f t) =
        a^(n+1-i.val) * L r i.val f t
      have := i.isLt
      rw [show n+1-i.val = (n-i.val)+1 by omega,pow_succ]
      ring
    · change a * L r n f t = a^(n+1-n) * L r n f t
      simp

private theorem zeta_eq (r : P → ℕ) (hr : StrictMono r) (a : Pol) :
    zeta r a = ⇑(weighted r a) := by
  funext f t
  change f t * a^(r t - r t) +
    (∑ p : {p : P // p < t}, f p.val * a^(r t-r p.val)) =
    f t + history r a f (r t) t
  rw [history_sum, sum_pred r hr t (fun p => f p * a^(r t-r p))]
  simp only [Nat.sub_self,pow_zero,mul_one]
  apply congrArg (f t + ·)
  apply Finset.sum_congr rfl
  intro i _
  change _ = a^(r t-i.val) * ∑ p : Layer r t i.val, f p.val
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [p.2.2,mul_comm]

private def pairStep (r : P → ℕ) (n : ℕ) (s : Row P × Row P) (u : Row P) :
    Row P × Row P :=
  let v := u + L r n s.2 - s.2
  (v, (1 + X₀) • v + X₀ • s.1)

private def states (r : P → ℕ) (b : Row P) : ℕ → Row P × Row P :=
  scan r (pairStep r) (0,0) b

private def transfer (r : P → ℕ) : Row P ≃ Row P :=
  sweep r (pairStep r) Prod.fst (0,0)

private def auxRow (r : P → ℕ) (b : Row P) : Row P :=
  b + emit r Prod.snd (states r b)

private theorem histories (r : P → ℕ) (b : Row P) (n : ℕ) :
    history r (-X₀) (auxRow r b) n = (states r b n).1 - (states r b n).2 ∧
    history r (-1) (auxRow r b) n = X₀ • (states r b n).1 - (states r b n).2 := by
  induction n with
  | zero => simp [history, states, scan]
  | succ n ih =>
    have hl : L r n (auxRow r b) = L r n b + L r n (states r b n).2 := by
      simp [auxRow, layer_emit]
    change (-X₀) • (history r (-X₀) (auxRow r b) n + L r n (auxRow r b)) = _ ∧
      (-1 : Pol) • (history r (-1) (auxRow r b) n + L r n (auxRow r b)) = _
    rw [ih.1, ih.2, hl]
    constructor <;> funext t <;>
      simp only [states, scan, pairStep, Pi.smul_apply, smul_eq_mul,
        Pi.add_apply, Pi.sub_apply] <;> ring

private theorem characteristic_transfer (r : P → ℕ) (hr : StrictMono r) (b : Row P) :
    characteristic r (transfer r b) = X₀ • transfer r b + (1-X₀) • b := by
  have hv : weighted r (-X₀) (auxRow r b) = transfer r b := by
    funext t
    change auxRow r b t + history r (-X₀) (auxRow r b) (r t) t =
      b t + (states r b (r t)).1 t
    rw [(histories r b (r t)).1]
    change (b t + (states r b (r t)).2 t) +
      ((states r b (r t)).1 t - (states r b (r t)).2 t) = _
    ring
  have hi := Function.leftInverse_invFun (weighted r (-X₀)).injective (auxRow r b)
  rw [hv] at hi
  unfold characteristic
  rw [zeta_eq r hr (-1),zeta_eq r hr (-X₀),hi]
  funext t
  change auxRow r b t + history r (-1) (auxRow r b) (r t) t =
    X₀ * (b t + (states r b (r t)).1 t) + (1-X₀) * b t
  rw [(histories r b (r t)).2]
  change (b t + (states r b (r t)).2 t) +
    (X₀ * (states r b (r t)).1 t - (states r b (r t)).2 t) = _
  ring

private theorem reduced_transfer (r : P → ℕ) (hr : StrictMono r) (b : Row P) :
    negativeReduced r (transfer r b) = b := by
  have hn : (1-X₀) ≠ 0 := by
    intro h
    have e := congrArg (Polynomial.eval (0 : ℤ)) h
    norm_num at e
  have inj : Function.Injective (fun q : Pol => (1-X₀)*q) := fun _ _ h => mul_left_cancel₀ hn h
  funext t
  have he : characteristic r (transfer r b) t - X₀ * transfer r b t = (1-X₀)*b t := by
    rw [characteristic_transfer r hr]
    change X₀ * transfer r b t + (1-X₀)*b t - X₀ * transfer r b t = _
    ring
  unfold negativeReduced
  rw [he]
  exact Function.leftInverse_invFun inj _

theorem reduction_exact (r : P → ℕ) (hr : StrictMono r) (f : Row P) (t : P) :
    (1-X₀) * negativeReduced r f t = characteristic r f t - X₀ * f t := by
  obtain ⟨b,rfl⟩ := (transfer r).surjective f
  rw [reduced_transfer r hr,characteristic_transfer r hr]
  change _ = X₀ * transfer r b t + (1-X₀)*b t - X₀ * transfer r b t
  ring

private theorem paper_transfer (r : P → ℕ) (hr : StrictMono r) (o t : P) :
    paperDualChow r o t = transfer r (unitRow o) t := by
  have eqn : negativeReduced r = ⇑(transfer r).symm := by
    funext f
    obtain ⟨b,rfl⟩ := (transfer r).surjective f
    rw [reduced_transfer r hr,Equiv.symm_apply_apply]
  unfold paperDualChow
  rw [eqn]
  have e := Function.leftInverse_invFun (transfer r).symm.injective (transfer r (unitRow o))
  rw [Equiv.symm_apply_apply] at e
  exact congrFun e t

def ie {A : Type*} [Sub A] : List ℕ → (List ℕ → A) → A
  | [], f => f []
  | i :: s, f => ie s (fun t => f (i :: t)) - ie s f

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
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq

def gamma (f : List ℕ → ℤ) : Gamma :=
  ⟨ie [4,3,2,1] f, ie [4,3,2] f + ie [4,3,1] f + ie [4,2,1] f, ie [4,2] f⟩

def Gamma.expand (g : Gamma) : Pol :=
  C g.a * (1+X₀)^4 + C g.b * X₀ * (1+X₀)^2 + C g.c * X₀^2

def actual (r : P → ℕ) (t : P) (s : List ℕ) : ℤ := Nat.card (Flags r s t)

private def counts (r : P → ℕ) (s : List ℕ) (t : P) : Pol := C (actual r t s)
private def betaP (r : P → ℕ) (s : List ℕ) := ie s (counts r)
private def D (r : P → ℕ) (i : ℕ) := L r i - LinearMap.id

private theorem counts_cons (r : P → ℕ) (i : ℕ) (s : List ℕ) :
    counts r (i::s) = L r i (counts r s) := by
  funext t
  change C ((Nat.card (Σ p : Layer r t i, Flags r s p.val) : ℕ) : ℤ) =
    ∑ p : Layer r t i, C ((Nat.card (Flags r s p.val) : ℕ) : ℤ)
  rw [sigma_card, Nat.cast_sum, map_sum]

private theorem betaP_cons (r : P → ℕ) (i : ℕ) (s : List ℕ) :
    D r i (betaP r s) = betaP r (i::s) := by
  change L r i (ie s (counts r)) - ie s (counts r) =
    ie s (fun t => counts r (i::t)) - ie s (counts r)
  simp only [counts_cons]
  rw [ie_map (L r i) (fun _ _ => map_sub _ _ _) s (counts r)]

private theorem betaP_at (r : P → ℕ) (s : List ℕ) (t : P) :
    betaP r s t = C (ie s (actual r t)) := calc
  _ = ie s (fun w => counts r w t) :=
    (ie_map (fun v : Row P => v t) (fun _ _ => rfl) s (counts r)).symm
  _ = _ := ie_map (C : ℤ → Pol) (fun _ _ => map_sub _ _ _) s (actual r t)

private def rows (r : P → ℕ) : ℕ → Row P × Row P
  | 0 => (betaP r [], (1+X₀) • betaP r [])
  | n+1 =>
    let a := D r (n+1) (rows r n).2
    (a, (1+X₀) • a + X₀ • (rows r n).1)

private theorem state_rows (r : P → ℕ) (o : P) (ho : r o = 0) (hle : ∀ p, o ≤ p) (n : ℕ) :
    states r (unitRow o) (n+1) = rows r n := by
  have seed0 : L r 0 (unitRow o) = betaP r [] := by
    funext t
    let b : Layer r t 0 := ⟨o,hle t,ho⟩
    have he (z : Layer r t 0) : z.val = o ↔ z = b :=
      ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
    change (∑ z : Layer r t 0, if z.val = o then (1 : Pol) else 0) =
      C ((Nat.card PUnit : ℕ) : ℤ)
    simp [he]
  have seedN (i : ℕ) : L r (i+1) (unitRow o) = 0 := by
    funext t
    apply Finset.sum_eq_zero
    intro z _
    have hn : (z : Layer r t (i+1)).val ≠ o := by
      intro h
      have hr := z.property.2
      rw [h,ho] at hr
      omega
    simp [unitRow,hn]
  induction n with
  | zero => simp [states,scan,pairStep,rows,seed0]
  | succ n ih =>
    change pairStep r (n+1) (states r (unitRow o) (n+1)) (L r (n+1) (unitRow o)) = _
    rw [ih,seedN]
    simp only [pairStep,zero_add,rows,D,LinearMap.sub_apply,LinearMap.id_apply]

theorem paper_rank_five (r : P → ℕ) (hr : StrictMono r) (o t : P)
    (ho : r o = 0) (hle : ∀ p, o ≤ p) (ht : r t = 5) :
    paperDualChow r o t = (gamma (actual r t)).expand := by
  have hn : t ≠ o := fun h => by rw [h,ho] at ht; contradiction
  rw [paper_transfer r hr]
  change unitRow o t + (states r (unitRow o) (r t)).1 t = _
  rw [ht,state_rows r o ho hle 4]
  simp only [unitRow,if_neg hn,zero_add,rows,map_add,map_smul,betaP_cons,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,betaP_at,Gamma.expand,gamma]
  ring

end Incidence

open Incidence

private abbrev A : ℕ := 1367432169863264385040621589
private abbrev B : ℕ := 677031173160167651396287043
private abbrev Cc : ℕ := 85823997163784007690567699

private theorem coefficients : gamma (actual rank ⊤) = ⟨A,B,Cc⟩ := by
  have low (s : List ℕ) (h : s.all (fun i => decide (i < 4)) = true) :
      actual rank ⊤ s = (ways s 8 (17^4) : ℤ) := by
    exact congrArg Int.ofNat (low_flag_count s (by simpa using h))
  have high (s : List ℕ) (h : s.all (fun i => decide (i < 4)) = true) :
      actual rank ⊤ (4::s) = (highWays s : ℤ) := by
    exact congrArg Int.ofNat (hyperplane_flag_count s (by simpa using h))
  simp (disch := decide) only [gamma,ie,high,low] <;> decide +kernel

theorem paper_polynomial :
    paperDualChow (matRank counterMatroid) (bottomFlat counterMatroid) (topFlat counterMatroid) =
      (Gamma.mk A B Cc).expand := by
  rw [← iso_bot,← iso_top]
  have hle (p : Flats counterMatroid) : flatIso ⊥ ≤ p := by
    obtain ⟨q,rfl⟩ := flatIso.surjective p
    exact flatIso.monotone bot_le
  have hr : StrictMono (matRank counterMatroid) := by
    intro p q hpq
    obtain ⟨x,rfl⟩ := flatIso.surjective p
    obtain ⟨y,rfl⟩ := flatIso.surjective q
    rw [iso_rank,iso_rank]
    exact rank_strict (flatIso.lt_iff_lt.mp hpq)
  rw [paper_rank_five _ hr _ _ ((iso_rank _).trans rank_bot) hle ((iso_rank _).trans rank_top)]
  have he : actual (matRank counterMatroid) (flatIso ⊤) = actual rank ⊤ := by
    funext s
    exact congrArg Int.ofNat (Nat.card_congr (flagsIso flatIso iso_rank s ⊤)).symm
  rw [he,coefficients]

private def quartic {R : Type*} [CommRing R] (x : R) : R :=
  (A : R)*(1+x)^4 + (B : R)*x*(1+x)^2 + (Cc : R)*x^2

private theorem no_real_root (x : ℝ) : quartic x ≠ 0 := by
  intro h
  by_cases hx : x = 0
  · subst x
    norm_num [quartic,A] at h
  · have hd : 0 < (4*(A : ℝ)*Cc - (B : ℝ)^2) := by norm_num [A,B,Cc]
    have hp := mul_pos hd (sq_pos_of_ne_zero hx)
    have he : (2*(A : ℝ)*(1+x)^2 + B*x)^2 +
        (4*(A : ℝ)*Cc - (B : ℝ)^2)*x^2 = 0 := by
      unfold quartic at h
      linear_combination 4*(A : ℝ)*h
    linarith [sq_nonneg (2*(A : ℝ)*(1+x)^2 + B*x)]

private theorem quartic_root : ∃ z : ℂ, z.im ≠ 0 ∧ quartic z = 0 := by
  let f : Polynomial ℂ := quartic Polynomial.X
  have ev (x : ℂ) : f.eval x = quartic x := by simp [f,quartic]
  have hn : f.natDegree ≠ 0 := by
    intro h
    have hc : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h
    have e : f.eval 0 = f.eval 1 := by rw [hc]; simp
    rw [ev,ev] at e
    norm_num [quartic,A,B,Cc] at e
  have hd : f.degree ≠ 0 := by
    intro h
    apply hn
    first
    | exact Polynomial.natDegree_eq_zero_of_degree_le_zero h.le
    | simpa [Polynomial.natDegree,h]
    | exact?
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root f hd
  have h : quartic z = 0 := (ev z).symm.trans hz
  refine ⟨z,?_,h⟩
  intro hi
  have he : (↑z.re : ℂ) = z := Complex.ext (by simp) (by simp [hi])
  rw [← he] at h
  apply no_real_root z.re
  unfold quartic at h ⊢
  exact_mod_cast h

end CFH17

open CFH17 CFH17.Incidence

theorem caiolo_ferroni_hoster_7_3_false :
    ∃ M : Matroid Ground, M.E = Set.univ ∧ M.E.Finite ∧ M.eRk M.E = 5 ∧
      ∃ z : ℂ, z.im ≠ 0 ∧
        (paperDualChow (matRank M) (bottomFlat M) (topFlat M)).eval₂
          (Int.castRingHom ℂ) z = 0 := by
  refine ⟨counterMatroid,model_ground,Set.toFinite _,?_,?_⟩
  · rw [model_ground,model_rank,rho_univ] <;> rfl
  · obtain ⟨z,hi,h⟩ := quartic_root
    refine ⟨z,hi,?_⟩
    rw [paper_polynomial]
    simpa [Gamma.expand,quartic,Polynomial.eval₂_add,Polynomial.eval₂_mul,
      Polynomial.eval₂_pow] using h

end

#print axioms CFH17.rank_strict
#print axioms CFH17.prefix_count
#print axioms CFH17.low_flag_count
#print axioms CFH17.hyperplane_flag_count
#print axioms CFH17.model_rank
#print axioms CFH17.flatIso
#print axioms CFH17.Incidence.reduction_exact
#print axioms CFH17.Incidence.paper_rank_five
#print axioms CFH17.paper_polynomial
#print axioms caiolo_ferroni_hoster_7_3_false
```

The theorem exhibits a finite rank-five Mathlib matroid whose incidence-algebra dual Chow polynomial has a nonreal complex root, contradicting CFH Conjecture 7.3.

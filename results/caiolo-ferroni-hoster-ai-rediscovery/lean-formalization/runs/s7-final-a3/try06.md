```lean
import Mathlib

noncomputable section

open scoped BigOperators Classical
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
      invFun := fun x => if h : P x then .inl ⟨x,h⟩ else .inr ⟨x,h⟩
      left_inv := by rintro (⟨x,h⟩ | ⟨x,h⟩) <;> simp [h]
      right_inv := by intro x; by_cases h : P x <;> simp [h] }
  have h := Nat.card_congr e
  rw [Nat.card_sum] at h
  omega

private theorem stepCount {P I : Type*} [Preorder P] [Finite P] [Fintype I]
    {r : P → ℕ} {z : P} {i : ℕ} {s : List ℕ} {D : I → Type*}
    [∀ j, Finite (D j)] (e : (Σ j, D j) ≃ Layer r z i) (a : I → ℕ)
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

-- Count ordered independent tuples, and then partition them by final span.
private def draws (q d : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, i => (q^d - q^i) * draws q d k (i+1)

private def gauss (q d k : ℕ) := draws q d k 0 / draws q k k 0

private theorem draws_pos {q : ℕ} (hq : 1 < q) (d k i : ℕ) (h : i+k ≤ d) :
    0 < draws q d k i := by
  induction k generalizing i with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    have hp : q^i < q^d := (pow_right_strictMono₀ hq) (by omega)
    exact Nat.mul_pos (Nat.sub_pos_of_lt hp) (ih (i+1) (by omega))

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
  have hI : U ⊓ L = ⊥ := by
    refine le_antisymm ?_ bot_le
    intro x hx
    have hu : x ∈ U := hx.1
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp
      (show x ∈ Submodule.span F ({v} : Set V) from hx.2)
    have he : a • v = x := ha
    by_cases h : a = 0
    · have hx0 : x = 0 := by simpa only [h,zero_smul] using he.symm
      exact hx0.symm ▸ (⊥ : Submodule F V).zero_mem
    · rw [← he] at hu
      exact (hv (by simpa [smul_smul,h] using U.smul_mem a⁻¹ hu)).elim
  have hd := Submodule.finrank_sup_add_finrank_inf_eq U L
  rw [hI,hL] at hd
  change Module.finrank F ↥(U ⊔ L : Submodule F V) = Module.finrank F U + 1
  simpa only [finrank_bot,Nat.add_zero] using hd

private def Tuples (V : Type u) : ℕ → Type u
  | 0 => PUnit
  | k+1 => V × Tuples V k

private instance tuplesFinite [Finite V] (k : ℕ) : Finite (Tuples V k) := by
  induction k with
  | zero => exact inferInstanceAs (Finite PUnit)
  | succ k ih =>
    letI : Finite (Tuples V k) := ih
    exact inferInstanceAs (Finite (V × Tuples V k))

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
    rw [finish_dim k _ _ h.2,grow_dim h.1]
    omega

private abbrev Words (k : ℕ) (U H : Submodule F V) :=
  {l : Tuples V k // good k U l ∧ finish k U l ≤ H}

private def wordCons (k : ℕ) (U H : Submodule F V) :
    (Σ v : {v : V // v ∈ H ∧ v ∉ U}, Words k (grow U v.val) H) ≃ Words (k+1) U H where
  toFun w := ⟨(w.1.val,w.2.val),⟨w.1.2.2,w.2.2.1⟩,w.2.2.2⟩
  invFun w := by
    have hv : w.val.1 ∈ grow U w.val.1 :=
      (show Submodule.span F {w.val.1} ≤ grow U w.val.1 from le_sup_right)
        (Submodule.subset_span (by simp))
    have hle : grow U w.val.1 ≤ H := (le_finish k _ w.val.2).trans w.2.2
    exact ⟨⟨w.val.1,hle hv,w.2.1.1⟩,w.val.2,w.2.1.2,w.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype F] [Fintype V] [FiniteDimensional F V]

private theorem vector_choices {U H : Submodule F V} (h : U ≤ H) :
    Nat.card {v : V // v ∈ H ∧ v ∉ U} =
      Fintype.card F ^ Module.finrank F H - Fintype.card F ^ Module.finrank F U := by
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
  have hc (Z : Submodule F V) : Nat.card Z = Fintype.card F ^ Module.finrank F Z := by
    rw [Nat.card_eq_fintype_card]
    exact Module.card_eq_pow_finrank
  rw [Nat.card_congr e,complement_count P,Nat.card_congr eU,hc H,hc U]

private theorem word_card (k : ℕ) (U H : Submodule F V) (h : U ≤ H) :
    Nat.card (Words k U H) =
      draws (Fintype.card F) (Module.finrank F H) k (Module.finrank F U) := by
  induction k generalizing U with
  | zero =>
    let e : Words 0 U H ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨PUnit.unit,trivial,h⟩
        left_inv := by rintro ⟨⟨⟩,_⟩; rfl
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
      _ = _ := by simp only [vector_choices h,draws,a]

private def wordPartition (k : ℕ) (H : Submodule F V) :
    (Σ S : SubspacesBelow H k, Words k ⊥ S.val) ≃ Words k ⊥ H where
  toFun w := ⟨w.2.val,w.2.2.1,w.2.2.2.trans w.1.2.1⟩
  invFun w :=
    ⟨⟨finish k (⊥ : Submodule F V) w.val,w.2.2,by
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

private theorem subspaces_count (H : Submodule F V) (k : ℕ) :
    Nat.card (SubspacesBelow H k) = gauss (Fintype.card F) (Module.finrank F H) k := by
  let q := Fintype.card F
  have hc : Nat.card (SubspacesBelow H k) * draws q k k 0 =
      draws q (Module.finrank F H) k 0 := calc
    _ = Nat.card (Σ S : SubspacesBelow H k, Words k ⊥ S.val) :=
      (uniform_card _ _ (fun S : SubspacesBelow H k => by
        simpa [q,S.2.2] using word_card k (⊥ : Submodule F V) S.val bot_le)).symm
    _ = Nat.card (Words k ⊥ H) := Nat.card_congr (wordPartition k H)
    _ = _ := by simpa [q] using word_card k (⊥ : Submodule F V) H bot_le
  change _ = draws q (Module.finrank F H) k 0 / draws q k k 0
  rw [← hc,Nat.mul_div_cancel _ (draws_pos Fintype.one_lt_card k k 0 (by omega))]

end Subspaces

instance prime17 : Fact (Nat.Prime 17) := ⟨by decide⟩

abbrev F := ZMod 17
abbrev K := GaloisField 17 4
abbrev V := K × K
abbrev Ground := V ⊕ K
abbrev Box := Submodule F V × Set K
abbrev Params := K × K × K × K

local instance : Fintype K := Fintype.ofEquiv _ (Module.finBasis F K).equivFun.symm.toEquiv

private theorem cardF : Fintype.card F = 17 := ZMod.card _
private theorem dimK : Module.finrank F K = 4 := by
  apply GaloisField.finrank <;> decide

private theorem cardK : Fintype.card K = 17^4 := by
  simpa only [cardF,dimK] using (Module.card_eq_pow_finrank :
    Fintype.card K = Fintype.card F ^ Module.finrank F K)

private theorem params_card : Nat.card Params = 17^16 := by
  simp only [Params,Nat.card_eq_fintype_card,Fintype.card_prod,cardK]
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

private def size (s : Set K) := (members s).card
private def wt (x : Box) := Module.finrank F x.1 + size x.2

private theorem size_one (a : K) : size {a} = 1 := by
  classical
  have h : members {a} = {a} := by ext; simp
  simp [size,h]

private theorem size_top : size Set.univ = 17^4 := by
  have h : members Set.univ = Finset.univ := by ext; simp
  simpa only [size,h,Finset.card_univ] using cardK

private theorem size_empty : size ∅ = 0 := by
  have h : members ∅ = ∅ := by ext; simp
  simp [size,h]

private theorem size_mono {s t : Set K} (h : s ⊆ t) : size s ≤ size t :=
  Finset.card_le_card (members_mono h)

private theorem subsets_count (s : Set K) (j : ℕ) :
    Nat.card {t : Set K // t ⊆ s ∧ size t = j} = (size s).choose j := by
  classical
  let S := (members s).powersetCard j
  let e : {t : Set K // t ⊆ s ∧ size t = j} ≃ ↥S :=
    { toFun := fun t => ⟨members t.val,Finset.mem_powersetCard.mpr
        ⟨members_mono t.2.1,t.2.2⟩⟩
      invFun := fun b => by
        have hb := Finset.mem_powersetCard.mp (show b.val ∈ (members s).powersetCard j from b.2)
        refine ⟨(b.val : Set K),fun _ hx => mem_members.mp (hb.1 hx),?_⟩
        simpa only [size,members_coe] using hb.2
      left_inv := fun t => Subtype.ext (coe_members _)
      right_inv := fun b => Subtype.ext (members_coe _) }
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]
  exact Finset.card_powersetCard _ _

private abbrev Cell (i j : ℕ) := {x : Box // Module.finrank F x.1 = i ∧ size x.2 = j}
private abbrev Below (z : Box) (i j : ℕ) := {x : Cell i j // x.val ≤ z}

private theorem below_count (z : Box) (i j : ℕ) :
    Nat.card (Below z i j) = gauss 17 (Module.finrank F z.1) i * (size z.2).choose j := by
  let e : Below z i j ≃ SubspacesBelow z.1 i × {A : Set K // A ⊆ z.2 ∧ size A = j} :=
    { toFun := fun x => (⟨x.val.val.1,x.2.1,x.val.2.1⟩,⟨x.val.val.2,x.2.2,x.val.2.2⟩)
      invFun := fun ⟨U,A⟩ => ⟨⟨(U.val,A.val),U.2.2,A.2.2⟩,U.2.1,A.2.1⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [Nat.card_congr e,Nat.card_prod,subspaces_count,subsets_count,cardF]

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
  c.2.1*t + c.2.2.1*t^17 + c.2.2.2*t^289 + c.1*t^4913

private def powerMap (i : ℕ) : K →ₗ[F] K where
  toFun t := t ^ (17^i)
  map_add' x y := by
    induction i with
    | zero => simp
    | succ i ih =>
      simp only [pow_succ 17 i,pow_mul,ih]
      exact (frobenius K 17).map_add _ _
  map_smul' c x := by
    have hf : (algebraMap F K c)^17 = algebraMap F K c := by
      rw [← map_pow]
      exact congrArg (algebraMap F K) (by simpa only [cardF] using FiniteField.pow_card c)
    have h : (algebraMap F K c) ^ (17^i) = algebraMap F K c := by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ 17 i,pow_mul,ih,hf]
    simp only [RingHom.id_apply,Algebra.smul_def,mul_pow,h]

private def graph (c : Params) : K →ₗ[F] V :=
  (LinearMap.id : K →ₗ[F] K).prod
    (c.2.1 • (LinearMap.id : K →ₗ[F] K) + c.2.2.1 • powerMap 1 +
      c.2.2.2 • powerMap 2 + c.1 • powerMap 3)

private theorem graph_apply (c : Params) (t : K) : graph c t = (t,value c t) := rfl

def block (c : Params) : Box := ((graph c).range,{c.1})

private theorem block_mem (c : Params) (z : V) :
    z ∈ (block c).1 ↔ z.2 = value c z.1 := by
  change z ∈ (graph c).range ↔ _
  constructor
  · rintro ⟨t,ht⟩
    rw [← ht,graph_apply]
  · intro h
    exact ⟨z.1,Prod.ext rfl h.symm⟩

private theorem block_dim (c : Params) : Module.finrank F (block c).1 = 4 := by
  have hi : Function.Injective (graph c) := fun _ _ h => congrArg Prod.fst h
  exact (LinearEquiv.ofInjective _ hi).finrank_eq.symm.trans dimK

private theorem block_weight (c : Params) : wt (block c) = 5 := by
  change Module.finrank F (block c).1 + size {c.1} = 5
  rw [block_dim,size_one]

private def poly (c : Params) : Polynomial K :=
  Polynomial.monomial 1 c.2.1 + Polynomial.monomial 17 c.2.2.1 +
    Polynomial.monomial 289 c.2.2.2 + Polynomial.monomial 4913 c.1

private theorem poly_eval (c : Params) (t : K) : (poly c).eval t = value c t := by
  simp only [poly,value,Polynomial.eval_add,Polynomial.eval_monomial,pow_one]

private theorem poly_injective : Function.Injective poly := by
  rintro ⟨a,u,v,w⟩ ⟨b,i,j,k⟩ h
  have ha := congrArg (fun p : Polynomial K => p.coeff 4913) h
  have hu := congrArg (fun p : Polynomial K => p.coeff 1) h
  have hv := congrArg (fun p : Polynomial K => p.coeff 17) h
  have hw := congrArg (fun p : Polynomial K => p.coeff 289) h
  norm_num [poly,Polynomial.coeff_monomial] at ha hu hv hw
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
    simp [poly,Polynomial.coeff_monomial,h1,h2,h3,h4]
  · simp [poly,Polynomial.coeff_monomial,h1,h2,h3,ha]

private theorem common_weight {c d : Params} (hne : c ≠ d) {x : Box}
    (hc : x ≤ block c) (hd : x ≤ block d) : wt x ≤ 3 := by
  classical
  have yc (z : x.1) : z.val.2 = value c z.val.1 := (block_mem c _).mp (hc.1 z.2)
  have yd (z : x.1) : z.val.2 = value d z.val.1 := (block_mem d _).mp (hd.1 z.2)
  let f : x.1 ↪ K :=
    ⟨fun z => z.val.1,fun z w he =>
      Subtype.ext (Prod.ext he ((yc z).trans ((congrArg (value c) he).trans (yc w).symm)))⟩
  let P := poly c - poly d
  have hp : P ≠ 0 := sub_ne_zero.mpr (fun he => hne (poly_injective he))
  have hs : Finset.univ.map f ⊆ P.roots.toFinset := by
    intro t ht
    obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp ht
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hp).mpr
    change (poly c - poly d).eval z.val.1 = 0
    rw [Polynomial.eval_sub,poly_eval,poly_eval,← yc z,← yd z,sub_self]
  have lb : 17 ^ Module.finrank F x.1 ≤ P.natDegree := calc
    _ = Fintype.card x.1 := by
      simpa only [cardF] using (Module.card_eq_pow_finrank :
        Fintype.card x.1 = Fintype.card F ^ Module.finrank F x.1).symm
    _ = (Finset.univ.map f).card := by simp
    _ ≤ P.roots.toFinset.card := Finset.card_le_card hs
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' _
  have dim_le (k : ℕ) (h : P.natDegree ≤ 17^k) : Module.finrank F x.1 ≤ k := by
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
    simpa only [he,size_empty,Nat.add_zero] using h3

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

private def lowFlat (x : Box) (h : wt x < 4) : Flat := ⟨x,hull_gen (Or.inl h)⟩
private def blockFlat (c : Params) : Flat :=
  ⟨block c,hull_gen (Or.inr (Or.inr ⟨c,rfl⟩))⟩

private theorem bot_weight : wt (⊥ : Box) = 0 := by
  change Module.finrank F (⊥ : Submodule F V) + size ∅ = 0
  simp [size_empty]

instance flatBounds : BoundedOrder Flat where
  top := ⟨⊤,top_unique (le_hull _)⟩
  bot := lowFlat ⊥ (by rw [bot_weight]; decide)
  le_top x := (le_top : x.val ≤ ⊤)
  bot_le x := (bot_le : ⊥ ≤ x.val)

private theorem top_dim : Module.finrank F (⊤ : Box).1 = 8 := by
  change Module.finrank F (⊤ : Submodule F (K × K)) = 8
  simp [Module.finrank_prod,dimK]

private theorem top_large : 5 < wt (⊤ : Box) := by
  change 5 < Module.finrank F (⊤ : Box).1 + size Set.univ
  rw [top_dim,size_top]
  decide

def rank (x : Flat) := if x.val = ⊤ then 5 else min 4 (wt x.val)
private theorem rank_top : rank ⊤ = 5 := if_pos rfl

private theorem rank_low {s : ℕ} (hs : s < 4) (x : Flat) :
    rank x = s ↔ wt x.val = s := by
  by_cases ht : x.val = ⊤
  · rw [rank,if_pos ht,ht]
    have := top_large
    omega
  · rw [rank,if_neg ht]
    omega

private theorem rank_bot : rank ⊥ = 0 := (rank_low (by decide) _).mpr bot_weight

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
  have hn : (blockFlat c).val ≠ ⊤ := by
    intro he
    have h : wt (block c) = wt ⊤ := congrArg wt he
    rw [block_weight] at h
    have := top_large
    omega
  simp only [rank,if_neg hn]
  change min 4 (wt (block c)) = 4
  rw [block_weight]
  decide

private theorem four_iff (x : Flat) : rank x = 4 ↔
    (wt x.val = 4 ∧ ¬ ∃ c, x.val ≤ block c) ∨ ∃ c, x.val = block c := by
  constructor
  · intro hx
    rcases flat_cases x with ht | hl | ho | hb
    · simp [rank,ht] at hx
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
      simp [rank,hn,hw]
    · have he : x = blockFlat c := Subtype.ext hc
      rw [he,rank_block]

theorem rank_strict : StrictMono rank := by
  intro x y hxy
  have hx : x.val ≠ ⊤ := fun he => hxy.not_ge (show y.val ≤ x.val by rw [he]; exact le_top)
  by_cases hy : y.val = ⊤
  · simp only [rank,if_neg hx,if_pos hy]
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
      · rw [hd,hc,block_weight,block_weight] at hlt
        omega
  simp only [rank,if_neg hx,if_neg hy]
  omega

private def binom (n k : ℕ) := n.descFactorial k / k.factorial
private theorem choose_fast (n k : ℕ) : n.choose k = binom n k :=
  Nat.choose_eq_descFactorial_div_factorial ..

private def ways : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 1
  | s :: rs, d, t =>
    ∑ i : Fin (s+1), gauss 17 d i * binom t (s-i.val) * ways rs i (s-i.val)

private def lowLayer {s : ℕ} (hs : s < 4) (z : Flat) :
    (Σ i : Fin (s+1), Below z.val i (s-i.val)) ≃ Layer rank z s where
  toFun b :=
    let x := b.2.val.val
    have hw : wt x = s := by
      change Module.finrank F b.2.val.val.1 + size b.2.val.val.2 = s
      rw [b.2.val.2.1,b.2.val.2.2]
      have := b.1.isLt
      omega
    let y := lowFlat x (hw.trans_lt hs)
    ⟨y,b.2.2,(rank_low hs y).mpr hw⟩
  invFun l := by
    let x := l.val.val
    have hw : Module.finrank F x.1 + size x.2 = s := (rank_low hs l.val).mp l.2.2
    exact ⟨⟨Module.finrank F x.1,by omega⟩,⟨x,rfl,by dsimp only; omega⟩,l.2.1⟩
  left_inv := by
    rintro ⟨⟨i,hi⟩,⟨x,hU,hA⟩,hle⟩
    change Module.finrank F x.1 = i at hU
    subst i
    rfl
  right_inv _ := rfl

private theorem prefix_count (rs : List ℕ) :
    (∀ s ∈ rs, s < 4) → ∀ z : Flat,
      Nat.card (Flags rank rs z) = ways rs (Module.finrank F z.val.1) (size z.val.2) := by
  induction rs with
  | nil => intro _ z; simp [Flags,ways]
  | cons s rs ih =>
    intro hr z
    have hs := hr s (by simp)
    have ht : ∀ t ∈ rs, t < 4 := fun t h => hr t (List.mem_cons_of_mem _ h)
    let e := lowLayer hs z
    calc
      _ = ∑ i : Fin (s+1), Nat.card (Below z.val i (s-i.val)) * ways rs i (s-i.val) := by
        apply stepCount e
        intro i b
        have hU : Module.finrank F (e ⟨i,b⟩).val.val.1 = i.val := b.val.2.1
        have hA : size (e ⟨i,b⟩).val.val.2 = s-i.val := b.val.2.2
        exact (ih ht _).trans (congrArg₂ (ways rs) hU hA)
      _ = _ := by simp only [ways,below_count,choose_fast]

private theorem low_flag_count (rs : List ℕ) (hr : ∀ s ∈ rs, s < 4) :
    Nat.card (Flags rank rs ⊤) = ways rs 8 (17^4) :=
  (prefix_count rs hr ⊤).trans (congrArg₂ (ways rs) top_dim size_top)

private def capturedEquiv (i j : ℕ) (hij : i+j=4) :
    (Σ c : Params, Below (block c) i j) ≃ {x : Cell i j // ∃ c, x.val ≤ block c} := by
  let f : (Σ c : Params, Below (block c) i j) → {x : Cell i j // ∃ c, x.val ≤ block c} :=
    fun s => ⟨s.2.val,s.1,s.2.2⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨c,x,hx⟩ ⟨d,y,hy⟩ he
    have ex : x = y := congrArg Subtype.val he
    subst y
    have ec : c = d := by
      by_contra hn
      have hh := common_weight hn hx hy
      rw [wt,x.2.1,x.2.2,hij] at hh
      omega
    subst d
    rfl
  · rintro ⟨x,c,hc⟩
    exact ⟨⟨c,x,hc⟩,rfl⟩

private abbrev Old (i j : ℕ) := {x : Cell i j // ¬ ∃ c, x.val ≤ block c}
private def oldWays (i j : ℕ) :=
  gauss 17 8 i * binom (17^4) j - 17^16 * (gauss 17 4 i * binom 1 j)

private theorem old_count (i j : ℕ) (hij : i+j=4) : Nat.card (Old i j) = oldWays i j := by
  let e : Cell i j ≃ Below ⊤ i j :=
    { toFun := fun x => ⟨x,le_top⟩
      invFun := Subtype.val
      left_inv _ := rfl
      right_inv _ := rfl }
  have h := (Nat.card_congr e).trans (below_count ⊤ i j)
  change Nat.card _ = gauss 17 (Module.finrank F (⊤ : Box).1) i * (size Set.univ).choose j at h
  rw [top_dim,size_top] at h
  have bad : Nat.card {x : Cell i j // ∃ c, x.val ≤ block c} =
      17^16 * (gauss 17 4 i * Nat.choose 1 j) := by
    rw [← Nat.card_congr (capturedEquiv i j hij),← params_card]
    apply uniform_card
    intro c
    rw [below_count,block_dim]
    change _ * (size {c.1}).choose j = _
    rw [size_one]
  exact (complement_count (fun x : Cell i j => ∃ c, x.val ≤ block c)).trans
    (by rw [h,bad]; simp only [oldWays,choose_fast])

private abbrev Head : Option (Fin 5) → Type
  | none => Params
  | some i => Old i (4-i.val)

private def headMap : (Σ k, Head k) → Layer rank ⊤ 4
  | ⟨none,c⟩ => ⟨blockFlat c,le_top,rank_block c⟩
  | ⟨some i,x⟩ => by
    have hw : wt x.val.val = 4 := by
      rw [wt,x.val.2.1,x.val.2.2]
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
      let i : Fin 5 := ⟨Module.finrank F x.val.1,by omega⟩
      let b : Old i (4-i.val) := ⟨⟨x.val,rfl,by dsimp [i]; omega⟩,hn⟩
      exact ⟨⟨some i,b⟩,Subtype.ext (Subtype.ext rfl)⟩
    · exact ⟨⟨none,c⟩,Subtype.ext (Subtype.ext hc.symm)⟩

private def highWays (rs : List ℕ) :=
  17^16 * ways rs 4 1 + ∑ i : Fin 5, oldWays i (4-i.val) * ways rs i (4-i.val)

private theorem hyperplane_flag_count (rs : List ℕ) (hr : ∀ s ∈ rs, s < 4) :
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
  have hs (i : Fin 5) : Nat.card (Head (some i)) = oldWays i (4-i.val) :=
    old_count i (4-i.val) (by have := i.isLt; omega)
  simpa only [highWays,Fintype.sum_option,hn,hs,a,Nat.add_comm] using h

-- Vector labels retain parallel copies and the zero loop. The comparison
-- below is with the actual flats of the resulting Mathlib matroid.
private def points (x : Box) : Set Ground :=
  Sum.elim (fun v => v ∈ x.1) (fun a => a ∈ x.2)

private theorem points_le {x y : Box} : points x ⊆ points y ↔ x ≤ y := by
  constructor
  · intro h
    exact ⟨fun v hv => h (show Sum.inl v ∈ points x from hv),
      fun a ha => h (show Sum.inr a ∈ points x from ha)⟩
  · intro h p hp
    cases p with
    | inl v => exact h.1 hp
    | inr a => exact h.2 hp

private def boxSpan (S : Set Ground) : Box :=
  (Submodule.span F (Sum.inl ⁻¹' S),Sum.inr ⁻¹' S)

private theorem span_le {S : Set Ground} {x : Box} : boxSpan S ≤ x ↔ S ⊆ points x := by
  constructor
  · intro h p hp
    cases p with
    | inl v => exact h.1 (Submodule.subset_span (show v ∈ Sum.inl ⁻¹' S from hp))
    | inr a => exact h.2 hp
  · intro h
    exact ⟨Submodule.span_le.mpr (fun v hv => h (show Sum.inl v ∈ S from hv)),
      fun a ha => h (show Sum.inr a ∈ S from ha)⟩

private def close (S : Set Ground) : Flat :=
  ⟨hull (boxSpan S),le_antisymm
    (le_sInf fun _ hz => hull_le hz.1 (hull_le hz.1 hz.2)) (le_hull _)⟩

private theorem close_le {S : Set Ground} {x : Flat} : close S ≤ x ↔ S ⊆ points x.val :=
  ⟨fun h => span_le.mp ((le_hull _).trans h),
   fun h => (hull_mono (span_le.mpr h)).trans_eq x.2⟩

private def Cset (S : Set Ground) := points (close S).val
private def R (S : Set Ground) := rank (close S)

private theorem extensive (S : Set Ground) : S ⊆ Cset S := close_le.mp le_rfl
private theorem close_mono {S T : Set Ground} (h : S ⊆ T) : close S ≤ close T :=
  close_le.mpr (h.trans (extensive T))
private theorem R_mono {S T : Set Ground} (h : S ⊆ T) : R S ≤ R T :=
  rank_strict.monotone (close_mono h)
private theorem close_points (x : Flat) : close (points x.val) = x :=
  le_antisymm (close_le.mpr (fun _ hx => hx)) (points_le.mp (extensive _))
private theorem empty_close : close ∅ = ⊥ := bot_unique (close_le.mpr (Set.empty_subset _))
private theorem R_empty : R ∅ = 0 := (congrArg rank empty_close).trans rank_bot

private theorem points_top : points (⊤ : Box) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro p
  cases p with
  | inl v =>
    change v ∈ (⊤ : Submodule F V)
    trivial
  | inr a => exact Set.mem_univ a

private theorem R_univ : R Set.univ = 5 := by
  rw [R,← points_top]
  exact (congrArg rank (close_points ⊤)).trans rank_top

private theorem R_bound (S : Set Ground) : R S ≤ 5 :=
  (rank_strict.monotone (le_top : close S ≤ ⊤)).trans_eq rank_top

private theorem R_points_le (x : Box) : R (points x) ≤ wt x := by
  by_cases h : wt x < 4
  · let z := lowFlat x h
    change rank (close (points z.val)) ≤ wt x
    rw [close_points]
    exact ((rank_low h z).mpr rfl).le
  by_cases h4 : wt x = 4
  · by_cases hc : ∃ c, x ≤ block c
    · obtain ⟨c,hc⟩ := hc
      have he : close (points x) ≤ blockFlat c := close_le.mpr (points_le.mpr hc)
      exact (rank_strict.monotone he).trans_eq ((rank_block c).trans h4.symm)
    · let z : Flat := ⟨x,hull_gen (Or.inr (Or.inl ⟨h4,hc⟩))⟩
      change rank (close (points z.val)) ≤ wt x
      rw [close_points]
      exact (((four_iff z).mpr (Or.inl ⟨h4,hc⟩)).trans h4.symm).le
  · have := R_bound (points x)
    omega

private theorem add_box (x : Box) (p : Ground) :
    ∃ y : Box, x ≤ y ∧ p ∈ points y ∧ wt y ≤ wt x + 1 := by
  classical
  cases p with
  | inl v =>
    by_cases hv : v ∈ x.1
    · exact ⟨x,le_rfl,hv,Nat.le_succ _⟩
    · let y : Box := (grow x.1 v,x.2)
      refine ⟨y,⟨le_sup_left,le_rfl⟩,?_,?_⟩
      · exact (show Submodule.span F {v} ≤ grow x.1 v from le_sup_right)
          (Submodule.subset_span (by simp))
      · change Module.finrank F (grow x.1 v) + size x.2 ≤ Module.finrank F x.1 + size x.2 + 1
        rw [grow_dim hv]
        omega
  | inr a =>
    let y : Box := (x.1,insert a x.2)
    refine ⟨y,⟨le_rfl,Set.subset_insert _ _⟩,Set.mem_insert _ _,?_⟩
    have he : members (insert a x.2) = insert a (members x.2) := by ext; simp
    change Module.finrank F x.1 + (members (insert a x.2)).card ≤
      Module.finrank F x.1 + (members x.2).card + 1
    rw [he]
    have := Finset.card_insert_le a (members x.2)
    omega

private theorem R_step (S : Set Ground) (p : Ground) : R (insert p S) ≤ R S + 1 := by
  by_cases hs : R S < 4
  · have hw : wt (close S).val = R S := (rank_low hs _).mp rfl
    obtain ⟨y,hxy,hp,hy⟩ := add_box (close S).val p
    have hsub : insert p S ⊆ points y :=
      Set.insert_subset hp ((extensive S).trans (points_le.mpr hxy))
    exact (R_mono hsub).trans ((R_points_le y).trans (by omega))
  · have := R_bound (insert p S)
    omega

private theorem R_insert_eq {S : Set Ground} {p : Ground} :
    R (insert p S) = R S ↔ p ∈ Cset S := by
  have hle := close_mono (Set.subset_insert p S)
  constructor
  · intro he
    have h : close S = close (insert p S) :=
      hle.eq_of_not_lt (fun hl => (rank_strict hl).ne he.symm)
    have hp := extensive (insert p S) (Set.mem_insert p S)
    change p ∈ points (close (insert p S)).val at hp
    rwa [← h] at hp
  · intro hp
    exact congrArg rank (le_antisymm (close_le.mpr (Set.insert_subset hp (extensive S))) hle)

private theorem R_rise {S : Set Ground} {p : Ground} (h : p ∉ Cset S) :
    R (insert p S) = R S + 1 := by
  have hne := mt R_insert_eq.mp h
  have := R_mono (Set.subset_insert p S)
  have := R_step S p
  omega

private theorem loss {S T : Set Ground} (hst : S ⊆ T) :
    R T + S.ncard ≤ R S + T.ncard := by
  classical
  have aux (D : Finset Ground) :
      R (S ∪ (D : Set Ground)) + S.ncard ≤ R S + (S ∪ (D : Set Ground)).ncard := by
    induction D using Finset.induction_on with
    | empty => simp
    | @insert p D hp ih =>
      have he : S ∪ (↑(insert p D) : Set Ground) = insert p (S ∪ (D : Set Ground)) := by
        ext x
        simp only [Finset.coe_insert,Set.mem_union,Set.mem_insert_iff]
        tauto
      rw [he]
      by_cases h : p ∈ S ∪ (D : Set Ground)
      · simpa only [Set.insert_eq_of_mem h] using ih
      · rw [Set.ncard_insert_of_notMem h]
        have := R_step (S ∪ (D : Set Ground)) p
        omega
  simpa [Set.union_eq_right.mpr hst] using aux T.toFinset

private theorem R_le_card (S : Set Ground) : R S ≤ S.ncard := by
  simpa [R_empty] using loss (Set.empty_subset S)

private def Independent (I : Set Ground) := I.ncard = R I
private def Base (B : Set Ground) := Independent B ∧ R B = 5

private theorem hereditary {I J : Set Ground} (hIJ : I ⊆ J) (hJ : Independent J) :
    Independent I := by
  have h := loss hIJ
  have := R_le_card I
  change J.ncard = R J at hJ
  unfold Independent
  omega

private theorem ind_insert {I : Set Ground} (hI : Independent I) {p : Ground}
    (hp : p ∉ Cset I) : Independent (insert p I) := by
  have hn : p ∉ I := fun h => hp (extensive I h)
  unfold Independent at *
  rw [Set.ncard_insert_of_notMem hn,R_rise hp,hI]

private theorem outside {I X : Set Ground} (h : R I < R X) : ∃ p ∈ X, p ∉ Cset I := by
  by_contra! hn
  exact h.not_ge (rank_strict.monotone (close_le.mpr hn : close X ≤ close I))

private theorem extendInd (I X : Set Ground) (hi : Independent I) (hs : I ⊆ X) :
    ∃ J, I ⊆ J ∧ J ⊆ X ∧ Independent J ∧ R J = R X := by
  by_cases he : R I = R X
  · exact ⟨I,(fun _ hx => hx),hs,hi,he⟩
  have hl := lt_of_le_of_ne (R_mono hs) he
  obtain ⟨p,hp,hout⟩ := outside hl
  have hr := R_rise hout
  obtain ⟨J,hIJ,hJX,hJ,hR⟩ :=
    extendInd (insert p I) X (ind_insert hi hout) (Set.insert_subset hp hs)
  exact ⟨J,(Set.subset_insert p I).trans hIJ,hJX,hJ,hR⟩
termination_by R X - R I
decreasing_by omega

private theorem maximal_ind {J X : Set Ground} (hs : J ⊆ X) (hi : Independent J)
    (hr : R J = R X) : Maximal (fun Y => Independent Y ∧ Y ⊆ X) J := by
  refine ⟨⟨hi,hs⟩,?_⟩
  intro Y hY hJY
  have h₁ := R_mono hY.2
  have h₂ : Y.ncard = R Y := hY.1
  have h₃ : J.ncard = R J := hi
  have he : J = Y := by
    by_contra hn
    have hlt := Set.ncard_lt_ncard (lt_of_le_of_ne hJY hn) (Set.toFinite Y)
    omega
  exact he.ge

private theorem maximal_ext {I X : Set Ground} (hi : Independent I) (hs : I ⊆ X) :
    ∃ J, I ⊆ J ∧ Maximal (fun Y => Independent Y ∧ Y ⊆ X) J := by
  obtain ⟨J,hIJ,hJX,hJ,hr⟩ := extendInd I X hi hs
  exact ⟨J,hIJ,maximal_ind hJX hJ hr⟩

private theorem empty_ind : Independent ∅ := by simp [Independent,R_empty]

private theorem base_char (I : Set Ground) :
    Independent I ↔ ∃ B, Base B ∧ I ⊆ B := by
  constructor
  · intro h
    obtain ⟨B,hIB,_,hB,hr⟩ := extendInd I Set.univ h (Set.subset_univ _)
    exact ⟨B,⟨hB,hr.trans R_univ⟩,hIB⟩
  · rintro ⟨B,hB,h⟩
    exact hereditary h hB.1

private theorem base_exchange {B D : Set Ground} (hB : Base B) (hD : Base D)
    {e : Ground} (he : e ∈ B \ D) :
    ∃ f ∈ D \ B, Base (insert f (B \ {e})) := by
  classical
  let I := B \ {e}
  have hIB : I ⊆ B := Set.sdiff_subset
  have hi := hereditary hIB hB.1
  have hI : e ∉ I := by simp [I]
  have heB : insert e I = B := by
    ext x
    simp only [I,Set.mem_insert_iff,Set.mem_sdiff,Set.mem_singleton_iff]
    by_cases hh : x = e
    · subst x; simp [he.1]
    · simp [hh]
  have hc : I.ncard + 1 = B.ncard := by rw [← Set.ncard_insert_of_notMem hI,heB]
  have hcB : B.ncard = 5 := hB.1.trans hB.2
  have hcI : I.ncard = R I := hi
  have hr : R I = 4 := by omega
  obtain ⟨f,hf,hout⟩ := outside (I := I) (X := D) (by rw [hr,hD.2]; decide)
  have hfB : f ∉ B := by
    intro hh
    have hfe : f ≠ e := fun h => he.2 (h ▸ hf)
    exact hout (extensive I ⟨hh,hfe⟩)
  exact ⟨f,⟨hf,hfB⟩,ind_insert hi hout,by rw [R_rise hout,hr]⟩

private theorem maximality_on (X : Set Ground) :
    Matroid.ExistsMaximalSubsetProperty Independent X := by
  unfold Matroid.ExistsMaximalSubsetProperty
  intro I
  intros
  obtain ⟨J,hIJ,hm⟩ := maximal_ext (I := I) (X := X) (by first | assumption | tauto)
    (by first | assumption | tauto)
  have hJ := hm.1
  refine ⟨J,?_⟩
  first
  | exact ⟨hm,hIJ⟩
  | exact ⟨hIJ,hm⟩
  | simpa only [and_comm] using And.intro hIJ hm
  | simpa only [and_comm] using And.intro hm hIJ
  | unfold Maximal at *; aesop

def exampleMatroid : Matroid Ground := by
  classical
  have hex : ∃ B, Base B := by
    obtain ⟨B,h,_⟩ := (base_char ∅).mp empty_ind
    exact ⟨B,h⟩
  apply Matroid.mk (E := Set.univ) (Indep := Independent) (IsBase := Base)
  case maximality => exact fun X _ => maximality_on X
  all_goals first
    | exact hex
    | exact base_char
    | solve | intros; apply base_exchange <;> assumption
    | solve | intros; exact Set.subset_univ _
    | solve | intros; apply base_char

private theorem example_ground : exampleMatroid.E = Set.univ := rfl

/-- Finite matroid rank: maximum cardinality of an independent subset. -/
def matroidRank {E : Type*} [Finite E] (M : Matroid E) (X : Set E) : ℕ :=
  sSup {n : ℕ | ∃ I : Set E, M.Indep I ∧ I ⊆ X ∧ I.ncard = n}

private theorem example_rank (X : Set Ground) : matroidRank exampleMatroid X = R X := by
  let T : Set ℕ := {n | ∃ I : Set Ground, exampleMatroid.Indep I ∧ I ⊆ X ∧ I.ncard = n}
  have bound : ∀ n ∈ T, n ≤ R X := by
    rintro _ ⟨I,hi,hs,rfl⟩
    exact (show I.ncard = R I from hi).le.trans (R_mono hs)
  obtain ⟨I,_,hs,hi,hr⟩ := extendInd ∅ X empty_ind (Set.empty_subset _)
  have hm : R X ∈ T := ⟨I,hi,hs,hi.trans hr⟩
  change sSup T = R X
  exact le_antisymm (csSup_le ⟨_,hm⟩ bound)
    (le_csSup (show BddAbove T from ⟨R X,fun n hn => bound n hn⟩) hm)

private theorem basis_of_full {I X : Set Ground} (hi : Independent I) (hs : I ⊆ X)
    (hr : R I = R X) : exampleMatroid.IsBasis I X :=
  ⟨maximal_ind hs hi hr,Set.subset_univ _⟩

private theorem basis_cl {I S : Set Ground} (h : exampleMatroid.IsBasis I S) :
    exampleMatroid.closure I = exampleMatroid.closure S := h.closure_eq_closure

private theorem sub_cl (T : Set Ground) : T ⊆ exampleMatroid.closure T :=
  exampleMatroid.subset_closure T (show T ⊆ exampleMatroid.E from Set.subset_univ _)

private theorem example_closure (S : Set Ground) : exampleMatroid.closure S = Cset S := by
  obtain ⟨I,_,hs,hi,hr⟩ := extendInd ∅ S empty_ind (Set.empty_subset _)
  have hb := basis_of_full hi hs hr
  have hi' : exampleMatroid.Indep I := hi
  have ec : close I = close S :=
    (close_mono hs).eq_of_not_lt (fun h => (rank_strict h).ne hr)
  ext p
  constructor
  · intro hp
    by_contra hn
    have hnI : p ∉ Cset I := by simpa only [Cset,ec] using hn
    have hbI : exampleMatroid.IsBasis I (exampleMatroid.closure I) := hi'.isBasis_closure
    have hm : Maximal (fun J => exampleMatroid.Indep J ∧ J ⊆ exampleMatroid.closure I) I := hbI.1
    have hpI : p ∈ exampleMatroid.closure I := by rwa [basis_cl hb]
    have hJ : exampleMatroid.Indep (insert p I) ∧ insert p I ⊆ exampleMatroid.closure I :=
      ⟨ind_insert hi hnI,Set.insert_subset hpI (sub_cl I)⟩
    have hback : insert p I ⊆ I := hm.2 hJ (Set.subset_insert p I)
    exact hnI (extensive I (hback (Set.mem_insert p I)))
  · intro hp
    have hR : R I = R (insert p S) := hr.trans (R_insert_eq.mpr hp).symm
    have hb' := basis_of_full hi (hs.trans (Set.subset_insert p S)) hR
    have hp' := sub_cl (insert p S) (Set.mem_insert p S)
    rwa [← basis_cl hb',basis_cl hb] at hp'

abbrev Flats {E : Type*} (M : Matroid E) := {S : Set E // M.IsFlat S}

private theorem isFlat_fixed (S : Set Ground) : exampleMatroid.IsFlat S ↔ Cset S = S := by
  rw [← example_closure]
  exact Matroid.isFlat_iff_closure_eq

def flatIso : Flat ≃o Flats exampleMatroid where
  toFun x := ⟨points x.val,(isFlat_fixed _).mpr
    (congrArg (fun z : Flat => points z.val) (close_points x))⟩
  invFun s := close s.val
  left_inv := close_points
  right_inv s := Subtype.ext ((isFlat_fixed _).mp s.2)
  map_rel_iff' := points_le

theorem flatIso_rank (x : Flat) : matroidRank exampleMatroid (flatIso x).val = rank x :=
  (example_rank _).trans (congrArg rank (close_points x))

private theorem flag_transport {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [Finite P] [Finite Q] (e : P ≃o Q) (r : P → ℕ) (v : Q → ℕ)
    (hr : ∀ p, v (e p) = r p) (rs : List ℕ) (z : P) :
    Nat.card (Flags r rs z) = Nat.card (Flags v rs (e z)) := by
  classical
  induction rs generalizing z with
  | nil => simp [Flags]
  | cons i rs ih =>
    letI : Fintype (Layer r z i) := Fintype.ofFinite _
    letI : Fintype (Layer v (e z) i) := Fintype.ofFinite _
    let g : Layer r z i ≃ Layer v (e z) i :=
      e.toEquiv.subtypeEquiv (fun x => by
        change (x ≤ z ∧ r x = i) ↔ (e x ≤ e z ∧ v (e x) = i)
        rw [e.le_iff_le,hr])
    change Nat.card (Σ x : Layer r z i, Flags r rs x.val) =
      Nat.card (Σ x : Layer v (e z) i, Flags v rs x.val)
    rw [sigma_card,sigma_card]
    exact (Finset.sum_congr rfl (fun x _ => ih x.val)).trans
      (g.sum_comp (fun x : Layer v (e z) i => Nat.card (Flags v rs x.val)))

namespace Incidence

abbrev A := Polynomial ℤ
abbrev Row (P : Type*) := P → A
local notation "X₀" => (Polynomial.X : A)

variable {P : Type*} [Fintype P] [PartialOrder P]

private def below (t : P) := Finset.univ.filter (· < t)

/-- Right incidence convolution with a unit-diagonal interval function. -/
def act (r : P → ℕ) (w : ℕ → A) (f : Row P) (t : P) : A :=
  f t + ∑ p ∈ below t, w (r t - r p) * f p

def revWeight (d : ℕ) : A := (-X₀)^d
def signWeight (d : ℕ) : A := (-1)^d

/-- Since `χ = ζ⁻¹ ζ.rev`, its signed reverse is `Z(-X)⁻¹ Z(-1)`. -/
def signedReverse (r : P → ℕ) (f : Row P) : Row P :=
  act r signWeight (Function.invFun (act r revWeight) f)

private def quotient (v : A) := Function.invFun (fun u : A => (1-X₀)*u) v

/-- Convolution by the negative reduced kernel, with its diagonal included:
`(1-X)(-κ̄) = κ - Xδ`. -/
def negativeReduced (r : P → ℕ) (f : Row P) (t : P) : A :=
  quotient (signedReverse r f t - X₀ * f t)

def delta (s : P) (t : P) : A := if t = s then 1 else 0

/-- CFH Definitions 2.4 and 3.1: the `(s,t)` entry of `-κ̄⁻¹` for
the signed reverse characteristic kernel. -/
def paperDualChow (r : P → ℕ) (s t : P) : A :=
  Function.invFun (negativeReduced r) (delta s) t

private def solve (r : P → ℕ) (hr : StrictMono r) (w : ℕ → A)
    (b : Row P) (t : P) : A :=
  b t - ∑ p : P, if _h : p < t then w (r t - r p) * solve r hr w b p else 0
termination_by r t
decreasing_by apply hr; assumption

private theorem solve_entry (r : P → ℕ) (hr : StrictMono r) (w : ℕ → A)
    (b : Row P) (t : P) :
    solve r hr w b t = b t - ∑ p ∈ below t, w (r t - r p) * solve r hr w b p := by
  rw [solve]
  simp [below,Finset.sum_filter]

private theorem solve_act (r : P → ℕ) (hr : StrictMono r) (w : ℕ → A)
    (f : Row P) : solve r hr w (act r w f) = f := by
  suffices h : ∀ n : ℕ, ∀ t : P, r t = n → solve r hr w (act r w f) t = f t by
    funext t
    exact h _ t rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t ht
    have hs : (∑ p ∈ below t, w (r t - r p) * solve r hr w (act r w f) p) =
        ∑ p ∈ below t, w (r t - r p) * f p := by
      apply Finset.sum_congr rfl
      intro p hp
      have hpt : p < t := (Finset.mem_filter.mp hp).2
      have hlt := hr hpt
      rw [ih (r p) (by omega) p rfl]
    rw [solve_entry,hs]
    unfold act
    abel

private def tri (r : P → ℕ) (hr : StrictMono r) (w : ℕ → A) : Row P ≃ Row P where
  toFun := act r w
  invFun := solve r hr w
  left_inv := solve_act r hr w
  right_inv b := by
    funext t
    change solve r hr w b t + _ = b t
    rw [solve_entry]
    abel

private theorem kernel_on_rev (r : P → ℕ) (hr : StrictMono r) (f : Row P) :
    signedReverse r (act r revWeight f) = act r signWeight f := by
  have hi : Function.Injective (act r revWeight) := (tri r hr revWeight).injective
  exact congrArg (act r signWeight) (Function.leftInverse_invFun hi f)

private theorem quotient_mul (u : A) : quotient ((1-X₀)*u) = u := by
  have hn : (1-X₀ : A) ≠ 0 := by
    intro h
    have e := congrArg (fun p : A => p.eval 0) h
    simp at e
  exact Function.leftInverse_invFun
    (show Function.Injective (fun p : A => (1-X₀)*p) from
      fun _ _ h => mul_left_cancel₀ hn h) u

private def G : ℕ → A
  | 0 => 1
  | n+1 => revWeight (n+1) - G n

private theorem G_reduce (n : ℕ) : (1-X₀) * G n = signWeight n - X₀ * revWeight n := by
  induction n with
  | zero => simp [G,revWeight,signWeight]
  | succ n ih =>
    change (1-X₀) * (revWeight (n+1) - G n) = _
    rw [mul_sub,ih]
    simp only [revWeight,signWeight,pow_succ]
    ring

private theorem G_act (r : P → ℕ) (f : Row P) (t : P) :
    (1-X₀) * act r G f t = act r signWeight f t - X₀ * act r revWeight f t := by
  simp only [act,mul_add,Finset.mul_sum,← mul_assoc,G_reduce]
  simp only [sub_mul,one_mul,Finset.sum_sub_distrib]
  abel

private theorem reduced_on_rev (r : P → ℕ) (hr : StrictMono r) (f : Row P) :
    negativeReduced r (act r revWeight f) = act r G f := by
  funext t
  unfold negativeReduced
  rw [kernel_on_rev r hr,← G_act,quotient_mul]

theorem negativeReduced_bijective (r : P → ℕ) (hr : StrictMono r) :
    Function.Bijective (negativeReduced r) := by
  have h : negativeReduced r = ⇑((tri r hr revWeight).symm.trans (tri r hr G)) := by
    funext f
    obtain ⟨u,hu⟩ := (tri r hr revWeight).surjective f
    subst f
    exact (reduced_on_rev r hr u).trans
      (congrArg (act r G) ((tri r hr revWeight).symm_apply_apply u).symm)
  rw [h]
  exact ((tri r hr revWeight).symm.trans (tri r hr G)).bijective

theorem reduction_identity (r : P → ℕ) (hr : StrictMono r) (f : Row P) (t : P) :
    (1-X₀) * negativeReduced r f t = signedReverse r f t - X₀ * f t := by
  obtain ⟨u,hu⟩ := (tri r hr revWeight).surjective f
  change act r revWeight u = f at hu
  subst f
  rw [reduced_on_rev r hr,kernel_on_rev r hr,G_act]

private def layer (r : P → ℕ) (i : ℕ) (t : P) :=
  Finset.univ.filter (fun p : P => r p = i ∧ p ≤ t)

private def L (r : P → ℕ) (i : ℕ) : Row P →ₗ[A] Row P where
  toFun f t := ∑ p ∈ layer r i t, f p
  map_add' _ _ := by funext t; simp [Finset.sum_add_distrib]
  map_smul' c f := by
    funext t
    change (∑ p ∈ layer r i t, c * f p) = c * ∑ p ∈ layer r i t, f p
    rw [Finset.mul_sum]

private def diag (r : P → ℕ) (f : ℕ → Row P) (t : P) := f (r t) t

private def history (r : P → ℕ) (c : A) (f : ℕ → Row P) : ℕ → Row P
  | 0 => 0
  | n+1 => fun t => c * (history r c f n t + L r n (f n) t)

private theorem history_sum (r : P → ℕ) (c : A) (f : ℕ → Row P) (n : ℕ) (t : P) :
    history r c f n t =
      ∑ p : P, if r p < n ∧ p ≤ t then c^(n-r p) * f (r p) p else 0 := by
  induction n with
  | zero => simp [history]
  | succ n ih =>
    change c * (history r c f n t + ∑ p ∈ layer r n t, f n p) = _
    rw [ih,layer,Finset.sum_filter,← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : r p < n
    · have hs : n+1-r p = (n-r p)+1 := by omega
      have hn : r p ≠ n := by omega
      by_cases ht : p ≤ t <;>
        simp [hp,hn,ht,Nat.lt_succ_of_lt hp,hs,pow_succ] <;> ring
    · by_cases he : r p = n
      · by_cases ht : p ≤ t <;> simp [he,ht]
      · have hn : ¬ r p < n+1 := by omega
        simp [hp,he,hn]

private theorem act_diag (r : P → ℕ) (hr : StrictMono r) (c : A) (f : ℕ → Row P) (t : P) :
    act r (fun d => c^d) (diag r f) t = diag r f t + history r c f (r t) t := by
  rw [act,below,Finset.sum_filter,history_sum]
  apply congrArg (fun v : A => diag r f t + v)
  apply Finset.sum_congr rfl
  intro p _
  have h : (r p < r t ∧ p ≤ t) ↔ p < t :=
    ⟨fun ⟨hl,he⟩ => lt_of_le_of_ne he (fun e => hl.ne (congrArg r e)),
      fun hl => ⟨hr hl,hl.le⟩⟩
  simp only [h,diag]

private def write (r : P → ℕ) (b : ℕ → Row P) : ℕ → Row P × Row P
  | 0 => (0,0)
  | n+1 =>
    let s := write r b n
    let v := s.1 + L r n (b n + s.2 - s.1)
    ((-X₀) • v,v - s.2)

private def output (r : P → ℕ) (b : ℕ → Row P) (n : ℕ) := b n + (write r b n).2
private def aug (r : P → ℕ) (b : ℕ → Row P) (n : ℕ) := output r b n - (write r b n).1

private theorem histories (r : P → ℕ) (b : ℕ → Row P) (n : ℕ) (t : P) :
    history r (-X₀) (aug r b) n t = (write r b n).1 t ∧
    history r (-1) (aug r b) n t =
      (write r b n).1 t + (X₀-1) * (write r b n).2 t := by
  induction n with
  | zero => simp [history,write]
  | succ n ih =>
    let s := write r b n
    let v := L r n (aug r b n) t
    change (-X₀) * (history r (-X₀) (aug r b) n t + v) = (-X₀) * (s.1 t + v) ∧
      (-1 : A) * (history r (-1) (aug r b) n t + v) =
        (-X₀) * (s.1 t + v) + (X₀-1) * ((s.1 t + v) - s.2 t)
    rw [ih.1,ih.2]
    constructor <;> dsimp only [s] <;> ring

private theorem reduced_output (r : P → ℕ) (hr : StrictMono r) (b : ℕ → Row P) :
    negativeReduced r (diag r (output r b)) = diag r b := by
  have he : act r revWeight (diag r (aug r b)) = diag r (output r b) := by
    funext t
    change act r (fun d => (-X₀)^d) (diag r (aug r b)) t = _
    rw [act_diag r hr,(histories r b (r t) t).1]
    exact sub_add_cancel _ _
  have hk : signedReverse r (diag r (output r b)) = act r signWeight (diag r (aug r b)) := by
    rw [← he,kernel_on_rev r hr]
  funext t
  unfold negativeReduced
  rw [hk]
  change quotient (act r (fun d => (-1 : A)^d) (diag r (aug r b)) t -
    X₀ * diag r (output r b) t) = _
  rw [act_diag r hr,(histories r b (r t) t).2]
  apply Eq.trans _ (quotient_mul (diag r b t))
  apply congrArg quotient
  simp only [diag,aug,output,Pi.sub_apply,Pi.add_apply]
  ring

private def seed (s : P) : ℕ → Row P
  | 0 => delta s
  | _+1 => 0

theorem paper_eq_register (r : P → ℕ) (hr : StrictMono r) (s t : P) (hs : r s = 0) :
    paperDualChow r s t = output r (seed s) (r t) t := by
  have hd : diag r (seed s) = delta s := by
    funext p
    by_cases h : p = s
    · subst p
      simp [diag,hs,seed]
    · cases he : r p <;> simp [diag,seed,delta,he,h]
  have h := Function.leftInverse_invFun (negativeReduced_bijective r hr).1
    (diag r (output r (seed s)))
  rw [reduced_output r hr,hd] at h
  exact congrFun h t

def actual {Q : Type*} [Preorder Q] (r : Q → ℕ) (t : Q) (rs : List ℕ) : ℤ :=
  Nat.card (Flags r rs t)

private def counts (r : P → ℕ) (rs : List ℕ) (t : P) : A := Polynomial.C (actual r t rs)

private theorem L_counts (r : P → ℕ) (i : ℕ) (rs : List ℕ) :
    L r i (counts r rs) = counts r (i :: rs) := by
  classical
  funext t
  let s := layer r i t
  let e : ↥s ≃ Layer r t i :=
    { toFun := fun p => ⟨p.val,(Finset.mem_filter.mp p.2).2.2,(Finset.mem_filter.mp p.2).2.1⟩
      invFun := fun p => ⟨p.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,p.2.2,p.2.1⟩⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  letI : Fintype (Layer r t i) := Fintype.ofFinite _
  change (∑ p ∈ s, counts r rs p) =
    Polynomial.C (↑(Nat.card (Σ p : Layer r t i, Flags r rs p.val)) : ℤ)
  rw [sigma_card,Nat.cast_sum,map_sum]
  calc
    _ = ∑ p : ↥s, counts r rs p.val := (Finset.sum_attach s (counts r rs)).symm
    _ = _ := e.sum_comp (fun p : Layer r t i => counts r rs p.val)

private theorem L_delta (r : P → ℕ) (s : P) (hs : r s = 0) (hle : ∀ t, s ≤ t) :
    L r 0 (delta s) = counts r [] := by
  funext t
  change (∑ p ∈ layer r 0 t, if p = s then (1 : A) else 0) = _
  simp [layer,hs,hle,counts,actual,Flags]

def ie : List ℕ → (List ℕ → ℤ) → ℤ
  | [], f => f []
  | i :: rs, f => ie rs (fun u => f (i::u)) - ie rs f

structure Gamma where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq

def gamma (f : List ℕ → ℤ) : Gamma :=
  ⟨ie [4,3,2,1] f,ie [4,3,2] f + ie [4,3,1] f + ie [4,2,1] f,ie [4,2] f⟩

def Gamma.expand (g : Gamma) : A :=
  Polynomial.C g.a * (1+X₀)^4 +
  Polynomial.C g.b * X₀ * (1+X₀)^2 + Polynomial.C g.c * X₀^2

theorem paper_rank_five (r : P → ℕ) (hr : StrictMono r) (s t : P)
    (hs : r s = 0) (hle : ∀ p, s ≤ p) (ht : r t = 5) :
    paperDualChow r s t = (gamma (actual r t)).expand := by
  rw [paper_eq_register r hr s t hs,ht]
  simp only [output,write,seed,zero_add,add_zero,sub_zero,map_add,map_sub,map_smul,
    L_delta r s hs hle,L_counts]
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,counts,
    Gamma.expand,gamma,ie,map_add,map_sub]
  ring

end Incidence

open Incidence

def cert : Gamma :=
  ⟨1367432169863264385040621589,677031173160167651396287043,85823997163784007690567699⟩

theorem coefficients_q17 : gamma (actual rank ⊤) = cert := by
  have low (s : List ℕ) (h : s.all (fun i => decide (i < 4)) = true) :
      actual rank ⊤ s = (ways s 8 (17^4) : ℤ) :=
    congrArg Int.ofNat (low_flag_count s (by simpa [List.all_eq_true] using h))
  have high (s : List ℕ) (h : s.all (fun i => decide (i < 4)) = true) :
      actual rank ⊤ (4::s) = (highWays s : ℤ) :=
    congrArg Int.ofNat (hyperplane_flag_count s (by simpa [List.all_eq_true] using h))
  simp (disch := decide) only [gamma,ie,high,low] <;> decide +kernel

noncomputable instance flatEnumeration {E : Type*} [Finite E] (M : Matroid E) :
    Fintype (Flats M) := Fintype.ofFinite _

def bottomFlat {E : Type*} (M : Matroid E) : Flats M :=
  ⟨M.closure ∅,M.isFlat_closure ∅⟩

def topFlat {E : Type*} (M : Matroid E) : Flats M :=
  ⟨M.E,M.ground_isFlat⟩

theorem matroid_paper_certificate :
    paperDualChow (fun U : Flats exampleMatroid => matroidRank exampleMatroid U.val)
      (bottomFlat exampleMatroid) (topFlat exampleMatroid) = cert.expand := by
  let v (U : Flats exampleMatroid) := matroidRank exampleMatroid U.val
  have hr : StrictMono v := by
    intro U W h
    obtain ⟨u,rfl⟩ := flatIso.surjective U
    obtain ⟨w,rfl⟩ := flatIso.surjective W
    change matroidRank exampleMatroid (flatIso u).val < matroidRank exampleMatroid (flatIso w).val
    rw [flatIso_rank,flatIso_rank]
    exact rank_strict (flatIso.lt_iff_lt.mp h)
  have eb : flatIso ⊥ = bottomFlat exampleMatroid := by
    apply Subtype.ext
    change points (⊥ : Flat).val = exampleMatroid.closure ∅
    rw [example_closure]
    exact congrArg (fun p : Flat => points p.val) empty_close.symm
  have et : flatIso ⊤ = topFlat exampleMatroid := Subtype.ext points_top
  have hbottom (p : Flats exampleMatroid) : flatIso ⊥ ≤ p := by
    obtain ⟨u,rfl⟩ := flatIso.surjective p
    exact flatIso.monotone bot_le
  have hf : actual v (flatIso ⊤) = actual rank ⊤ := by
    funext rs
    exact congrArg Int.ofNat (flag_transport flatIso rank v flatIso_rank rs ⊤).symm
  change paperDualChow v _ _ = _
  rw [← eb,← et,paper_rank_five v hr _ _ ((flatIso_rank ⊥).trans rank_bot)
    hbottom ((flatIso_rank ⊤).trans rank_top),hf,coefficients_q17]

private theorem nonreal_cert :
    ∃ z : ℂ, z.im ≠ 0 ∧ cert.expand.eval₂ (Int.castRingHom ℂ) z = 0 := by
  let P := cert.expand.map (Int.castRingHom ℂ)
  have ev (z : ℂ) : P.eval z =
      (cert.a : ℂ)*(1+z)^4 + (cert.b : ℂ)*z*(1+z)^2 + (cert.c : ℂ)*z^2 := by
    simp [P,Gamma.expand,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow]
  have hn : P.natDegree ≠ 0 := by
    intro h
    have hc : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h
    have he : P.eval 0 = P.eval 1 := by rw [hc]; simp
    rw [ev,ev] at he
    norm_num [cert] at he
  have hP : P ≠ 0 := fun h => hn (by simp [h])
  have hnat : 0 < P.natDegree := Nat.pos_of_ne_zero hn
  have hd : 0 < P.degree := by
    rw [Polynomial.degree_eq_natDegree hP]
    exact_mod_cast hnat
  have hd' := ne_of_gt hd
  obtain ⟨z,hz⟩ : ∃ z : ℂ, P.IsRoot z := by
    apply IsAlgClosed.exists_root <;> assumption
  change P.eval z = 0 at hz
  refine ⟨z,?_,?_⟩
  · intro hi
    have ez : (↑z.re : ℂ) = z := by apply Complex.ext <;> simp [hi]
    have hv := (ev z).symm.trans hz
    let x := z.re
    have hcast : (cert.a : ℂ)*(1+(x : ℂ))^4 + (cert.b : ℂ)*(x : ℂ)*(1+(x : ℂ))^2 +
        (cert.c : ℂ)*(x : ℂ)^2 = 0 := by
      change (cert.a : ℂ)*(1+(z.re : ℂ))^4 + (cert.b : ℂ)*(z.re : ℂ)*(1+(z.re : ℂ))^2 +
        (cert.c : ℂ)*(z.re : ℂ)^2 = 0
      rwa [ez]
    have h : (cert.a : ℝ)*(1+x)^4 + (cert.b : ℝ)*x*(1+x)^2 + (cert.c : ℝ)*x^2 = 0 := by
      exact_mod_cast hcast
    by_cases hx : x = 0
    · norm_num [hx,cert] at h
    have hp : 0 < 4*(cert.a : ℝ)*(cert.c : ℝ) - (cert.b : ℝ)^2 := by norm_num [cert]
    have hpos := mul_pos hp (sq_pos_of_ne_zero hx)
    have he : (2*(cert.a : ℝ)*(1+x)^2 + (cert.b : ℝ)*x)^2 +
        (4*(cert.a : ℝ)*(cert.c : ℝ) - (cert.b : ℝ)^2)*x^2 = 0 := by
      linear_combination 4 * (cert.a : ℝ) * h
    exact (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) hpos)) he
  · simpa only [P,Polynomial.eval_map] using hz

end CFH17

open CFH17 in
theorem caiolo_ferroni_hoster_7_3_false :
    ∃ M : Matroid ((GaloisField 17 4 × GaloisField 17 4) ⊕ GaloisField 17 4),
      M.E = Set.univ ∧ M.E.Finite ∧ matroidRank M M.E = 5 ∧
      (∀ B, M.IsBase B → B.ncard = 5) ∧
      ∃ z : ℂ, z.im ≠ 0 ∧
        (Incidence.paperDualChow (fun U : Flats M => matroidRank M U.val)
          (bottomFlat M) (topFlat M)).eval₂ (Int.castRingHom ℂ) z = 0 := by
  refine ⟨exampleMatroid,example_ground,Set.toFinite _,(example_rank _).trans R_univ,?_,?_⟩
  · intro B hB
    change Base B at hB
    exact hB.1.trans hB.2
  · rw [matroid_paper_certificate]
    exact nonreal_cert

end

#print axioms CFH17.rank_strict
#print axioms CFH17.flatIso_rank
#print axioms CFH17.Incidence.reduction_identity
#print axioms CFH17.Incidence.negativeReduced_bijective
#print axioms CFH17.Incidence.paper_eq_register
#print axioms CFH17.Incidence.paper_rank_five
#print axioms CFH17.coefficients_q17
#print axioms CFH17.matroid_paper_certificate
#print axioms caiolo_ferroni_hoster_7_3_false
```

The theorem gives a finite rank-five Mathlib matroid whose lattice of flats has a nonreal root of the incidence-algebra dual Chow polynomial, contradicting CFH Conjecture 7.3.

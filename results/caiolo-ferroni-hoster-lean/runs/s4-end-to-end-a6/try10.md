```lean
import Mathlib

noncomputable section

namespace Q17

open scoped BigOperators
open Module

universe u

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

def auxSize {T : Type*} (A : Set T) : ℕ := Nat.card A

section Subsets

variable {T : Type*} [Fintype T]

private def members (A : Set T) : Finset T := by
  classical
  exact A.toFinset

private theorem mem_members {A : Set T} {x : T} : x ∈ members A ↔ x ∈ A := by
  classical
  simp [members]

private theorem coe_members (A : Set T) : (members A : Set T) = A :=
  Set.ext fun _ => mem_members

private theorem members_coe (a : Finset T) : members (a : Set T) = a :=
  Finset.ext fun _ => mem_members

private theorem members_card (A : Set T) : (members A).card = auxSize A := by
  classical
  let e : ↥(members A) ≃ A :=
    { toFun := fun x => ⟨x.val, mem_members.mp x.2⟩
      invFun := fun x => ⟨x.val, mem_members.mpr x.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  calc
    _ = Nat.card ↥(members A) := by simp only [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ = _ := Nat.card_congr e

private theorem members_mono {A B : Set T} (h : A ⊆ B) : members A ⊆ members B :=
  fun _ hx => mem_members.mpr (h (mem_members.mp hx))

private theorem aux_mono {A B : Set T} (h : A ⊆ B) : auxSize A ≤ auxSize B := by
  rw [← members_card A, ← members_card B]
  exact Finset.card_le_card (members_mono h)

private theorem size_one (a : T) : auxSize ({a} : Set T) = 1 := by
  classical
  have h : members ({a} : Set T) = {a} := by
    apply Finset.ext
    intro x
    simp [mem_members]
  rw [← members_card, h, Finset.card_singleton]

private theorem size_univ : auxSize (Set.univ : Set T) = Fintype.card T := by
  let e : ↥(Set.univ : Set T) ≃ T :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, Set.mem_univ _⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  exact (Nat.card_congr e).trans Nat.card_eq_fintype_card

private theorem subsets_below_count (A : Set T) (j : ℕ) :
    Nat.card {B : Set T // B ⊆ A ∧ auxSize B = j} = (auxSize A).choose j := by
  classical
  let S := Finset.powersetCard j (members A)
  let e : {B : Set T // B ⊆ A ∧ auxSize B = j} ≃ ↥S :=
    { toFun := fun B => ⟨members B.val, Finset.mem_powersetCard.mpr
        ⟨members_mono B.2.1, (members_card _).trans B.2.2⟩⟩
      invFun := fun b => by
        have hb := Finset.mem_powersetCard.mp (show b.val ∈ (members A).powersetCard j from b.2)
        refine ⟨(b.val : Set T), fun _ hx => mem_members.mp (hb.1 hx), ?_⟩
        rw [← members_card, members_coe]
        exact hb.2
      left_inv := fun B => Subtype.ext (coe_members B.val)
      right_inv := fun b => Subtype.ext (members_coe b.val) }
  calc
    _ = Nat.card ↥S := Nat.card_congr e
    _ = S.card := by simp only [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ = _ := by rw [show S = Finset.powersetCard j (members A) from rfl,
      Finset.card_powersetCard, members_card]

end Subsets

/- Count independent tuples twice: first by successive choices, then by
their final span. This supplies the Gaussian factors in the flag count. -/

def factors (q d : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, r => (q ^ (d - r) - 1) * factors q d k (r + 1)

def gauss (q d k : ℕ) : ℕ := factors q d k 0 / factors q k k 0

private def draws (q d : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, r => (q ^ d - q ^ r) * draws q d k (r + 1)

private def scale (q : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, r => q ^ r * scale q k (r + 1)

private theorem draws_factor {q : ℕ} (hq : 1 < q) (d k r : ℕ) :
    draws q d k r = scale q k r * factors q d k r := by
  induction k generalizing r with
  | zero => simp [draws, scale, factors]
  | succ k ih =>
    have step : q ^ d - q ^ r = q ^ r * (q ^ (d - r) - 1) := by
      by_cases h : r ≤ d
      · have he : r + (d - r) = d := by omega
        first
        | rw [Nat.mul_sub, mul_one, ← pow_add, he]
        | rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, he]
        | rw [mul_tsub, mul_one, ← pow_add, he]
      · have h' : d ≤ r := by omega
        have hp : q ^ d ≤ q ^ r := (pow_right_strictMono₀ hq).monotone h'
        simp [Nat.sub_eq_zero_of_le hp, Nat.sub_eq_zero_of_le h']
    simp only [draws, scale, factors, step, ih]
    ac_rfl

private theorem scale_pos {q : ℕ} (hq : 0 < q) (k r : ℕ) : 0 < scale q k r := by
  induction k generalizing r with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos (pow_pos hq _) (ih _)

private theorem factors_pos {q : ℕ} (hq : 1 < q) (d k r : ℕ) (h : r + k ≤ d) :
    0 < factors q d k r := by
  induction k generalizing r with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    have he : 0 < d - r := by omega
    have hp : q ^ 0 < q ^ (d - r) := (pow_right_strictMono₀ hq) he
    rw [pow_zero] at hp
    exact Nat.mul_pos (by omega : 0 < q ^ (d - r) - 1) (ih (r + 1) (by omega))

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
  have he : x = v := hx
  exact he.symm ▸ hv

private theorem grow_dim [FiniteDimensional F V] {U : Submodule F V} {v : V}
    (hv : v ∉ U) : Module.finrank F (grow U v) = Module.finrank F U + 1 := by
  classical
  let L : Submodule F V := Submodule.span F {v}
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact hv U.zero_mem
  have hL : Module.finrank F L = 1 := by
    change Module.finrank F ↥(Submodule.span F ({v} : Set V)) = 1
    first | exact finrank_span_singleton F hv0 | exact finrank_span_singleton hv0 | exact?
  have hI : (U ⊓ L : Submodule F V) = ⊥ := by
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
  change Module.finrank F ↥(U ⊔ L : Submodule F V) = Module.finrank F U + 1
  simpa only [finrank_bot, Nat.add_zero] using hd

private def Tuples (V : Type u) : ℕ → Type u
  | 0 => PUnit
  | k + 1 => V × Tuples V k

private instance tuplesFinite [Finite V] (k : ℕ) : Finite (Tuples V k) := by
  induction k with
  | zero => change Finite PUnit; infer_instance
  | succ k ih =>
    change Finite (V × Tuples V k)
    letI : Finite (Tuples V k) := ih
    infer_instance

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

private theorem subspaces_below_count (H : Submodule F V) (k : ℕ) :
    Nat.card (SubspacesBelow H k) = gauss (Fintype.card F) (Module.finrank F H) k := by
  let q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  have hc : Nat.card (SubspacesBelow H k) * draws q k k 0 =
      draws q (Module.finrank F H) k 0 := calc
    _ = Nat.card (Σ S : SubspacesBelow H k, Words k ⊥ S.val) :=
      (uniform_card _ _ (fun S : SubspacesBelow H k => by
        simpa [q, S.2.2] using word_card k (⊥ : Submodule F V) S.val bot_le)).symm
    _ = Nat.card (Words k ⊥ H) := Nat.card_congr (wordPartition k H)
    _ = _ := by simpa [q] using word_card k (⊥ : Submodule F V) H bot_le
  rw [draws_factor hq k k 0, draws_factor hq (Module.finrank F H) k 0] at hc
  have hs : scale q k 0 * (Nat.card (SubspacesBelow H k) * factors q k k 0) =
      scale q k 0 * factors q (Module.finrank F H) k 0 := by
    simpa only [Nat.mul_left_comm] using hc
  have hp := scale_pos (by omega : 0 < q) k 0
  have he := Nat.eq_of_mul_eq_mul_left hp hs
  change Nat.card (SubspacesBelow H k) = factors q (Module.finrank F H) k 0 / factors q k k 0
  rw [← he, Nat.mul_div_cancel _ (factors_pos hq k k 0 (by omega))]

end Subspaces

abbrev Box (F V T : Type*) [Field F] [AddCommGroup V] [Module F V] :=
  Submodule F V × Set T

def wt (F : Type*) {V T : Type*} [Field F] [AddCommGroup V] [Module F V]
    (x : Box F V T) := Module.finrank F x.1 + auxSize x.2

abbrev Cell (F V T : Type*) [Field F] [AddCommGroup V] [Module F V] (i j : ℕ) :=
  {x : Box F V T // Module.finrank F x.1 = i ∧ auxSize x.2 = j}

abbrev Below {F V T : Type*} [Field F] [AddCommGroup V] [Module F V]
    (z : Box F V T) (i j : ℕ) := {x : Cell F V T i j // x.val ≤ z}

private theorem below_count {F V T : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype F] [Fintype V] [FiniteDimensional F V] [Fintype T]
    (z : Box F V T) (i j : ℕ) :
    Nat.card (Below z i j) =
      gauss (Fintype.card F) (Module.finrank F z.1) i * (auxSize z.2).choose j := by
  let e : Below z i j ≃ SubspacesBelow z.1 i × {A : Set T // A ⊆ z.2 ∧ auxSize A = j} :=
    { toFun := fun x => (⟨x.val.val.1, x.2.1, x.val.2.1⟩, ⟨x.val.val.2, x.2.2, x.val.2.2⟩)
      invFun := fun ⟨U,A⟩ => ⟨⟨(U.val,A.val), U.2.2, A.2.2⟩, U.2.1, A.2.1⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [Nat.card_congr e, Nat.card_prod, subspaces_below_count, subsets_below_count]

section Closure

variable {L : Type*} [CompleteLattice L]

def hull (G : L → Prop) (x : L) := sInf {z | G z ∧ x ≤ z}

private theorem le_hull (G : L → Prop) (x : L) : x ≤ hull G x :=
  le_sInf fun _ hz => hz.2

private theorem hull_mono (G : L → Prop) {x y : L} (h : x ≤ y) :
    hull G x ≤ hull G y := by
  apply le_sInf
  intro z hz
  exact sInf_le (show z ∈ {w | G w ∧ x ≤ w} from ⟨hz.1, h.trans hz.2⟩)

private theorem hull_gen (G : L → Prop) {x : L} (h : G x) : hull G x = x :=
  le_antisymm (sInf_le (show x ∈ {z | G z ∧ x ≤ z} from ⟨h, le_rfl⟩)) (le_hull G x)

abbrev Closed (G : L → Prop) := {x : L // hull G x = x}

private def closedInf (G : L → Prop) (S : Set (Closed G)) : Closed G := by
  let T := (fun z : Closed G => z.val) '' S
  refine ⟨sInf T, le_antisymm ?_ (le_hull G _)⟩
  apply le_sInf
  rintro _ ⟨z, hz, rfl⟩
  exact (hull_mono G (sInf_le (show z.val ∈ T from ⟨z, hz, rfl⟩))).trans_eq z.2

private theorem closedInf_glb (G : L → Prop) (S : Set (Closed G)) :
    IsGLB S (closedInf G S) := by
  constructor
  · intro z hz
    change sInf ((fun w : Closed G => w.val) '' S) ≤ z.val
    exact sInf_le ⟨z, hz, rfl⟩
  · intro z hz
    change z.val ≤ sInf ((fun w : Closed G => w.val) '' S)
    apply le_sInf
    rintro _ ⟨w, hw, rfl⟩
    exact hz hw

end Closure

abbrev Params (K : Type*) := K × K × K × K

def value {K : Type*} [Field K] (q : ℕ) (c : Params K) (t : K) :=
  c.2.1 * t + c.2.2.1 * t ^ q + c.2.2.2 * t ^ (q ^ 2) + c.1 * t ^ (q ^ 3)

section Geometry

variable (F K : Type*) [Field F] [Fintype F] [Field K] [Algebra F K]

abbrev Ambient := Box F (K × K) K

def block (c : Params K) : Ambient F K :=
  (Submodule.span F (Set.range fun t : K => (t, value (Fintype.card F) c t)), {c.1})

def generator (x : Ambient F K) : Prop :=
  wt F x < 4 ∨ (wt F x = 4 ∧ ¬ ∃ c, x ≤ block F K c) ∨ ∃ c, x = block F K c

/-- The stage-3 intersection lattice, ordered by inclusion in both factors. -/
abbrev Flat := Closed (generator F K)

def roof : Flat F K := ⟨⊤, top_unique (le_hull _ _)⟩

def flatRank (x : Flat F K) : ℕ := by
  classical
  exact if x.val = ⊤ then 5 else min 4 (wt F x.val)

private def lowFlat (x : Ambient F K) (h : wt F x < 4) : Flat F K :=
  ⟨x, hull_gen _ (Or.inl h : generator F K x)⟩

def blockFlat (c : Params K) : Flat F K :=
  ⟨block F K c, hull_gen (generator F K) (Or.inr (Or.inr ⟨c, rfl⟩))⟩

end Geometry

section Agreement

variable {K : Type*} [Field K]

private def poly2 (q : ℕ) (u v w : K) : Polynomial K :=
  Polynomial.monomial 1 u + Polynomial.monomial q v + Polynomial.monomial (q ^ 2) w

private def poly3 (q : ℕ) (a u v w : K) : Polynomial K :=
  poly2 q u v w + Polynomial.monomial (q ^ 3) a

private theorem degSum {f g : Polynomial K} {d : ℕ}
    (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d) : (f + g).natDegree ≤ d :=
  (Polynomial.natDegree_add_le _ _).trans (max_le hf hg)

private theorem rootBound {f : Polynomial K} (hf : f ≠ 0) {S : Finset K}
    (hs : ∀ t ∈ S, f.eval t = 0) : S.card ≤ f.natDegree := by
  classical
  have hsub : S ⊆ f.roots.toFinset := fun t ht =>
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf).mpr (hs t ht))
  exact (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' f))

private theorem agreement_bound [Fintype K] (q : ℕ) (hq : 1 < q) (c d : Params K) (hne : c ≠ d) :
    auxSize {t : K | value q c t = value q d t} ≤ q ^ 3 ∧
      (c.1 = d.1 → auxSize {t : K | value q c t = value q d t} ≤ q ^ 2) := by
  classical
  rcases c with ⟨a, u, v, w⟩
  rcases d with ⟨a', u', v', w'⟩
  have h2 : q < q ^ 2 := by
    simpa only [pow_one] using (pow_right_strictMono₀ hq (by decide : 1 < 2))
  have h3 : q ^ 2 < q ^ 3 := pow_right_strictMono₀ hq (by decide)
  have h12 := hq.trans h2
  have h13 := h12.trans h3
  have h23 := h2.trans h3
  let f := poly3 q (a - a') (u - u') (v - v') (w - w')
  have hf : f ≠ 0 := by
    intro he
    have hc (i : ℕ) : f.coeff i = 0 := by simp [he]
    have ha := hc (q ^ 3)
    have hu := hc 1
    have hv := hc q
    have hw := hc (q ^ 2)
    simp only [f, poly3, poly2, Polynomial.coeff_add, Polynomial.coeff_monomial,
      if_neg hq.ne, if_neg hq.ne', if_neg h2.ne, if_neg h2.ne',
      if_neg h3.ne, if_neg h3.ne', if_neg h12.ne, if_neg h12.ne',
      if_neg h13.ne, if_neg h13.ne', if_neg h23.ne, if_neg h23.ne',
      add_zero, zero_add] at ha hu hv hw
    simp at ha hu hv hw
    exact hne (by rw [sub_eq_zero.mp ha, sub_eq_zero.mp hu, sub_eq_zero.mp hv, sub_eq_zero.mp hw])
  have hroot : auxSize {t : K | value q (a,u,v,w) t = value q (a',u',v',w') t} ≤
      f.natDegree := by
    rw [← members_card]
    apply rootBound hf
    intro t ht
    have he := mem_members.mp ht
    change u * t + v * t ^ q + w * t ^ (q ^ 2) + a * t ^ (q ^ 3) =
      u' * t + v' * t ^ q + w' * t ^ (q ^ 2) + a' * t ^ (q ^ 3) at he
    simp only [f, poly3, poly2, Polynomial.eval_add, Polynomial.eval_monomial, pow_one]
    linear_combination he
  have termBound (i : ℕ) (b : K) : (Polynomial.monomial i b).natDegree ≤ i :=
    Polynomial.natDegree_monomial_le b
  have hd : (poly2 q (u - u') (v - v') (w - w')).natDegree ≤ q ^ 2 :=
    degSum (degSum ((termBound 1 _).trans h12.le) ((termBound q _).trans h2.le))
      (termBound _ _)
  constructor
  · exact hroot.trans (degSum (hd.trans h3.le) (termBound _ _))
  · intro he
    change a = a' at he
    apply hroot.trans
    simpa only [f, poly3, he, sub_self, map_zero, add_zero] using hd

end Agreement

section Quartic

variable (F K : Type*) [Field F] [Fintype F] [Field K] [Fintype K]
  [Algebra F K] [FiniteDimensional F K] (hd : Module.finrank F K = 4)
include hd

private theorem quartic_card : Fintype.card K = Fintype.card F ^ 4 := by
  simpa only [hd] using (Module.card_eq_pow_finrank :
    Fintype.card K = Fintype.card F ^ Module.finrank F K)

private theorem quartic_large : 4 < Fintype.card K := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  rw [quartic_card F K hd]
  calc
    4 < 2 ^ 4 := by decide
    _ ≤ Fintype.card F ^ 4 := by gcongr <;> omega

private theorem params_card : Nat.card (Params K) = Fintype.card F ^ 16 := by
  simp only [Params, Nat.card_eq_fintype_card, Fintype.card_prod, quartic_card F K hd]
  ring

private theorem top_dim : Module.finrank F (⊤ : Ambient F K).1 = 8 := by
  change Module.finrank F (⊤ : Submodule F (K × K)) = 8
  simp [Module.finrank_prod, hd]

end Quartic

section Graph

private theorem powCharAdd (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (e : ℕ) (x y : K) : (x + y) ^ (p ^ e) = x ^ (p ^ e) + y ^ (p ^ e) := by
  induction e with
  | zero => simp
  | succ e ih =>
    simp only [pow_succ p e, pow_mul, ih]
    exact (frobenius K p).map_add _ _

variable (F K : Type*) [Field F] [Fintype F] [Field K] [Algebra F K]

private theorem scalar_fixed (e : ℕ) (c : F) :
    (algebraMap F K c) ^ (Fintype.card F ^ e) = algebraMap F K c := by
  have hc : (algebraMap F K c) ^ Fintype.card F = algebraMap F K c := by
    rw [← map_pow]
    exact congrArg (algebraMap F K) (FiniteField.pow_card c)
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ (Fintype.card F) e, pow_mul, ih, hc]

variable (p n : ℕ) [Fact p.Prime] [CharP K p] (hq : Fintype.card F = p ^ n)
include hq

private def linearPower (i : ℕ) : K →ₗ[F] K where
  toFun t := t ^ (Fintype.card F ^ i)
  map_add' x y := by
    rw [hq, ← pow_mul]
    exact powCharAdd K p (n * i) x y
  map_smul' c x := by
    simp only [RingHom.id_apply, Algebra.smul_def, mul_pow, scalar_fixed F K]

private def graphLinear (c : Params K) : K →ₗ[F] K × K :=
  (LinearMap.id : K →ₗ[F] K).prod
    (c.2.1 • (LinearMap.id : K →ₗ[F] K) + c.2.2.1 • linearPower F K p n hq 1 +
      c.2.2.2 • linearPower F K p n hq 2 + c.1 • linearPower F K p n hq 3)

private theorem graphLinear_apply (c : Params K) (t : K) :
    graphLinear F K p n hq c t = (t, value (Fintype.card F) c t) := by
  change (t, c.2.1 * t + c.2.2.1 * t ^ (Fintype.card F ^ 1) +
    c.2.2.2 * t ^ (Fintype.card F ^ 2) + c.1 * t ^ (Fintype.card F ^ 3)) = _
  rw [pow_one]
  rfl

private theorem block_range (c : Params K) :
    (block F K c).1 = (graphLinear F K p n hq c).range := by
  let f := graphLinear F K p n hq c
  have he : (Set.range fun t : K => (t, value (Fintype.card F) c t)) =
      (f.range : Set (K × K)) := by
    change _ = Set.range (fun t : K => graphLinear F K p n hq c t)
    simp only [graphLinear_apply]
  change Submodule.span F _ = f.range
  rw [he]
  exact Submodule.span_eq f.range

private theorem block_mem (c : Params K) (x y : K) :
    (x, y) ∈ (block F K c).1 ↔ y = value (Fintype.card F) c x := by
  rw [block_range F K p n hq]
  constructor
  · rintro ⟨t, ht⟩
    rw [graphLinear_apply] at ht
    have htx : t = x := congrArg Prod.fst ht
    subst x
    exact (congrArg Prod.snd ht).symm
  · intro h
    exact ⟨x, by rw [graphLinear_apply, h]⟩

private theorem block_dimension (c : Params K) :
    Module.finrank F (block F K c).1 = Module.finrank F K := by
  rw [block_range F K p n hq]
  have hi : Function.Injective (graphLinear F K p n hq c) :=
    fun _ _ h => congrArg Prod.fst h
  exact (LinearEquiv.ofInjective _ hi).finrank_eq.symm

variable [Fintype K] [FiniteDimensional F K]

private theorem block_weight (hd : Module.finrank F K = 4) (c : Params K) :
    wt F (block F K c) = 5 := by
  change Module.finrank F (block F K c).1 + auxSize ({c.1} : Set K) = 5
  rw [block_dimension F K p n hq, hd, size_one]

private theorem block_rank (hd : Module.finrank F K = 4) (c : Params K) :
    flatRank F K (blockFlat F K c) = 4 := by
  classical
  have hne : (blockFlat F K c).val ≠ ⊤ := by
    intro he
    have hh := congrArg Prod.snd he
    change ({c.1} : Set K) = Set.univ at hh
    have hx : c.1 + 1 ∈ ({c.1} : Set K) := by
      simpa only [hh] using (Set.mem_univ (c.1 + 1))
    simpa using hx
  rw [flatRank, if_neg hne]
  change min 4 (wt F (block F K c)) = 4
  rw [block_weight F K p n hq hd]
  decide

private theorem common_block_weight {c d : Params K} (hne : c ≠ d) {x : Ambient F K}
    (hc : x ≤ block F K c) (hd : x ≤ block F K d) : wt F x ≤ 3 := by
  classical
  let q := Fintype.card F
  have hq' : 1 < q := Fintype.one_lt_card
  let B := {t : K | value q c t = value q d t}
  have yc (z : x.1) : z.val.2 = value q c z.val.1 :=
    (block_mem F K p n hq c _ _).mp (hc.1 z.2)
  have yd (z : x.1) : z.val.2 = value q d z.val.1 :=
    (block_mem F K p n hq d _ _).mp (hd.1 z.2)
  let f : x.1 → B := fun z => ⟨z.val.1, (yc z).symm.trans (yd z)⟩
  have hf : Function.Injective f := by
    intro z w he
    have h1 : z.val.1 = w.val.1 := congrArg Subtype.val he
    exact Subtype.ext (Prod.ext h1 (by rw [yc z, yc w, h1]))
  have hcard : q ^ Module.finrank F x.1 ≤ auxSize B := by
    have hv : Fintype.card x.1 = Fintype.card F ^ Module.finrank F x.1 :=
      Module.card_eq_pow_finrank
    change Fintype.card F ^ Module.finrank F x.1 ≤ Nat.card B
    rw [← hv, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective f hf
  have dim_le (k : ℕ) (h : auxSize B ≤ q ^ k) : Module.finrank F x.1 ≤ k := by
    by_contra! hn
    exact (not_lt_of_ge (hcard.trans h)) ((pow_right_strictMono₀ hq') hn)
  have hb := agreement_bound q hq' c d hne
  change Module.finrank F x.1 + auxSize x.2 ≤ 3
  by_cases ha : c.1 = d.1
  · have h2 := dim_le 2 (hb.2 ha)
    have h1 : auxSize x.2 ≤ 1 := (aux_mono hc.2).trans_eq (size_one c.1)
    omega
  · have h3 := dim_le 3 hb.1
    have he : x.2 = ∅ := by
      ext t
      constructor
      · intro ht
        have h1 : t = c.1 := hc.2 ht
        have h2 : t = d.1 := hd.2 ht
        exact (ha (h1.symm.trans h2)).elim
      · intro ht
        exact False.elim ht
    rw [he]
    simpa [auxSize] using h3

private theorem block_injective (hd : Module.finrank F K = 4) :
    Function.Injective (blockFlat F K) := by
  intro c d h
  have he : block F K c = block F K d := congrArg Subtype.val h
  by_contra hn
  have hh := common_block_weight F K p n hq hn (le_refl (block F K c)) he.le
  rw [block_weight F K p n hq hd] at hh
  omega

end Graph

section Classification

variable (F K : Type*) [Field F] [Fintype F] [Field K] [Algebra F K]
  [Fintype K] [FiniteDimensional F K]

private theorem top_large (hm : 4 < Fintype.card K) : 4 < wt F (⊤ : Ambient F K) := by
  change 4 < Module.finrank F (⊤ : Submodule F (K × K)) + auxSize (Set.univ : Set K)
  rw [size_univ]
  omega

private theorem low_rank_iff (hm : 4 < Fintype.card K) {s : ℕ} (hs : s < 4) (x : Flat F K) :
    flatRank F K x = s ↔ wt F x.val = s := by
  classical
  have ht := top_large F K hm
  by_cases hx : x.val = ⊤
  · rw [flatRank, if_pos hx, hx]
    omega
  · rw [flatRank, if_neg hx]
    omega

private theorem weight_mono {x y : Ambient F K} (h : x ≤ y) : wt F x ≤ wt F y :=
  Nat.add_le_add (Submodule.finrank_mono h.1) (aux_mono h.2)

private theorem eq_of_weight {x y : Ambient F K} (h : x ≤ y) (hw : wt F y ≤ wt F x) :
    x = y := by
  have hd := Submodule.finrank_mono h.1
  have hs := aux_mono h.2
  change Module.finrank F y.1 + auxSize y.2 ≤ Module.finrank F x.1 + auxSize x.2 at hw
  apply Prod.ext (Submodule.eq_of_le_of_finrank_le h.1 (by omega))
  have he : members x.2 = members y.2 :=
    Finset.eq_of_subset_of_card_le (members_mono h.2) (by rw [members_card, members_card]; omega)
  simpa only [coe_members] using congrArg (fun b : Finset K => (b : Set K)) he

variable (p n : ℕ) [Fact p.Prime] [CharP K p] (hq : Fintype.card F = p ^ n)
include hq

private theorem flat_cases (x : Flat F K) : x.val = ⊤ ∨ generator F K x.val := by
  classical
  by_cases hg : generator F K x.val
  · exact Or.inr hg
  have hl : ¬ wt F x.val < 4 := fun h => hg (Or.inl h)
  have above (z : Ambient F K) (hz : generator F K z) (hle : x.val ≤ z) :
      ∃ c, z = block F K c := by
    rcases hz with h | h | h
    · have hm := weight_mono F K hle
      omega
    · have hz4 := h.1
      have he := eq_of_weight F K hle (by omega)
      exact (hg (he.symm ▸ (show generator F K z from Or.inr (Or.inl h)))).elim
    · exact h
  by_cases hex : ∃ c, x.val ≤ block F K c
  · obtain ⟨c, hc⟩ := hex
    have he : x.val = block F K c := by
      apply le_antisymm hc
      calc
        block F K c ≤ hull (generator F K) x.val := by
          apply le_sInf
          intro z hz
          obtain ⟨d, rfl⟩ := above z hz.1 hz.2
          have hcd : c = d := by
            by_contra hn
            have hh := common_block_weight F K p n hq hn hc hz.2
            omega
          rw [hcd]
        _ = x.val := x.2
    exact Or.inr (Or.inr (Or.inr ⟨c, he⟩))
  · left
    apply top_unique
    calc
      ⊤ ≤ hull (generator F K) x.val := by
        apply le_sInf
        intro z hz
        obtain ⟨c, rfl⟩ := above z hz.1 hz.2
        exact (hex ⟨c, hz.2⟩).elim
      _ = x.val := x.2

private theorem rank_four_iff (hd : Module.finrank F K = 4) (x : Flat F K) :
    flatRank F K x = 4 ↔
      (wt F x.val = 4 ∧ ¬ ∃ c, x.val ≤ block F K c) ∨ ∃ c, x.val = block F K c := by
  classical
  constructor
  · intro hx
    rcases flat_cases F K p n hq x with he | hl | ho | hb
    · simp [flatRank, he] at hx
    · have hh := (low_rank_iff F K (quartic_large F K hd) hl x).mpr rfl
      omega
    · exact Or.inl ho
    · exact Or.inr hb
  · rintro (⟨hw, _⟩ | ⟨c, hc⟩)
    · have ht := top_large F K (quartic_large F K hd)
      have hn : x.val ≠ ⊤ := fun he => by rw [he] at hw; omega
      simp [flatRank, hn, hw]
    · have he : x = blockFlat F K c := Subtype.ext hc
      rw [he]
      exact block_rank F K p n hq hd c

private theorem rank_strict (hd : Module.finrank F K = 4) : StrictMono (flatRank F K) := by
  classical
  intro x y h
  have hxy : x.val < y.val := h
  have hx : x.val ≠ ⊤ := fun e => hxy.not_ge (by simp [e])
  by_cases hy : y.val = ⊤
  · rw [flatRank, if_neg hx, flatRank, if_pos hy]
    omega
  have hw : wt F x.val < wt F y.val :=
    lt_of_not_ge fun hh => hxy.ne (eq_of_weight F K hxy.le hh)
  have hlo : wt F x.val < 4 := by
    by_contra! hn
    rcases flat_cases F K p n hq y with e | hl | ⟨ho, _⟩ | ⟨d, ed⟩
    · exact hy e
    · omega
    · omega
    · have hxb : x.val ≤ block F K d := hxy.le.trans_eq ed
      rcases flat_cases F K p n hq x with e | hl | ⟨_, no⟩ | ⟨c, ec⟩
      · exact hx e
      · omega
      · exact no ⟨d, hxb⟩
      · rw [ec, ed, block_weight F K p n hq hd, block_weight F K p n hq hd] at hw
        exact (Nat.lt_irrefl 5) hw
  simp only [flatRank, if_neg hx, if_neg hy]
  omega

end Classification

abbrev Layer {P : Type*} [Preorder P] (ρ : P → ℕ) (z : P) (s : ℕ) :=
  {x : P // x ≤ z ∧ ρ x = s}

/-- On decreasing interior ranks these are strict flags, with neither endpoint recorded. -/
def Flags {P : Type u} [Preorder P] (ρ : P → ℕ) : List ℕ → P → Type u
  | [], _ => PUnit
  | s :: rs, z => Σ x : Layer ρ z s, Flags ρ rs x.val

private instance finiteFlags {P : Type*} [Preorder P] [Finite P] (ρ : P → ℕ)
    (rs : List ℕ) (z : P) : Finite (Flags ρ rs z) := by
  induction rs generalizing z with
  | nil => change Finite PUnit; infer_instance
  | cons s rs ih =>
    change Finite (Σ x : Layer ρ z s, Flags ρ rs x.val)
    letI (x : Layer ρ z s) : Finite (Flags ρ rs x.val) := ih x.val
    infer_instance

private def binom (n k : ℕ) := n.descFactorial k / k.factorial

private theorem binom_eq (n k : ℕ) : binom n k = n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial n k).symm

def alpha (q : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 1
  | s :: rs, d, t =>
    ∑ i : Fin (s + 1), gauss q d i * binom t (s - i.val) * alpha q rs i (s - i.val)

private theorem stepCount {P I : Type*} [Preorder P] [Finite P] [Fintype I]
    {ρ : P → ℕ} {z : P} {s : ℕ} {rs : List ℕ} {D : I → Type*} [∀ i, Finite (D i)]
    (e : (Σ i, D i) ≃ Layer ρ z s) (a : I → ℕ)
    (ha : ∀ i (b : D i), Nat.card (Flags ρ rs (e ⟨i,b⟩).val) = a i) :
    Nat.card (Flags ρ (s :: rs) z) = ∑ i, Nat.card (D i) * a i := by
  classical
  letI (i : I) : Fintype (D i) := Fintype.ofFinite _
  letI : Fintype (Layer ρ z s) := Fintype.ofFinite _
  change Nat.card (Σ l : Layer ρ z s, Flags ρ rs l.val) = _
  rw [sigma_card]
  calc
    _ = ∑ x : Σ i, D i, Nat.card (Flags ρ rs (e x).val) :=
      (e.sum_comp (fun l : Layer ρ z s => Nat.card (Flags ρ rs l.val))).symm
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro i _
      calc
        _ = ∑ _b : D i, a i := Finset.sum_congr rfl fun b _ => ha i b
        _ = _ := by simp [Nat.card_eq_fintype_card]

section LowFlags

variable (F K : Type*) [Field F] [Fintype F] [Field K] [Algebra F K]
  [Fintype K] [FiniteDimensional F K]

private def lowLayer (hm : 4 < Fintype.card K) {s : ℕ} (hs : s < 4) (z : Flat F K) :
    (Σ i : Fin (s + 1), Below z.val i (s - i.val)) ≃ Layer (flatRank F K) z s where
  toFun b :=
    let x := b.2.val.val
    have hw : wt F x = s := by
      change Module.finrank F b.2.val.val.1 + auxSize b.2.val.val.2 = s
      rw [b.2.val.2.1, b.2.val.2.2]
      have := b.1.isLt
      omega
    let y := lowFlat F K x (hw.trans_lt hs)
    ⟨y, b.2.2, (low_rank_iff F K hm hs y).mpr hw⟩
  invFun l := by
    let x := l.val.val
    have hw : Module.finrank F x.1 + auxSize x.2 = s :=
      (low_rank_iff F K hm hs l.val).mp l.2.2
    exact ⟨⟨Module.finrank F x.1, by omega⟩, ⟨x, rfl, by dsimp only; omega⟩, l.2.1⟩
  left_inv := by
    rintro ⟨⟨i, hi⟩, ⟨x, hU, hA⟩, hle⟩
    change Module.finrank F x.1 = i at hU
    subst i
    rfl
  right_inv _ := rfl

private theorem prefix_count (hm : 4 < Fintype.card K) (rs : List ℕ) :
    (∀ s ∈ rs, s < 4) → ∀ z : Flat F K,
      Nat.card (Flags (flatRank F K) rs z) =
        alpha (Fintype.card F) rs (Module.finrank F z.val.1) (auxSize z.val.2) := by
  induction rs with
  | nil => intro _ z; simp [Flags, alpha]
  | cons s rs ih =>
    intro hr z
    have hs : s < 4 := hr s (by simp)
    have ht : ∀ t ∈ rs, t < 4 := fun t h => hr t (List.mem_cons_of_mem _ h)
    let e := lowLayer F K hm hs z
    calc
      _ = ∑ i : Fin (s+1), Nat.card (Below z.val i (s-i.val)) *
          alpha (Fintype.card F) rs i (s-i.val) := by
        apply stepCount e
        intro i b
        have hU : Module.finrank F (e ⟨i,b⟩).val.val.1 = i.val := b.val.2.1
        have hA : auxSize (e ⟨i,b⟩).val.val.2 = s-i.val := b.val.2.2
        exact (ih ht _).trans (congrArg₂ (alpha (Fintype.card F) rs) hU hA)
      _ = _ := by simp only [alpha, below_count, binom_eq]

theorem low_flag_count (hd : Module.finrank F K = 4) (rs : List ℕ) (hr : ∀ s ∈ rs, s < 4) :
    Nat.card (Flags (flatRank F K) rs (roof F K)) =
      alpha (Fintype.card F) rs 8 (Fintype.card F ^ 4) := by
  have h := prefix_count F K (quartic_large F K hd) rs hr (roof F K)
  change Nat.card _ = alpha _ rs (Module.finrank F (⊤ : Ambient F K).1)
    (auxSize (Set.univ : Set K)) at h
  simpa only [top_dim F K hd, size_univ, quartic_card F K hd] using h

end LowFlags

private def disjointUnionEquiv {X C : Type*} (P : X → C → Prop)
    (hu : ∀ x c d, P x c → P x d → c = d) :
    (Σ c, {x : X // P x c}) ≃ {x : X // ∃ c, P x c} := by
  let f : (Σ c, {x : X // P x c}) → {x : X // ∃ c, P x c} :=
    fun s => ⟨s.2.val, s.1, s.2.2⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨c, x, hx⟩ ⟨d, y, hy⟩ he
    have ex : x = y := congrArg Subtype.val he
    subst y
    have ec := hu x c d hx hy
    subst d
    rfl
  · rintro ⟨x, c, hc⟩
    exact ⟨⟨c, x, hc⟩, rfl⟩

section Hyperplanes

variable (F K : Type*) [Field F] [Fintype F] [Field K] [Algebra F K]
  [Fintype K] [FiniteDimensional F K]
  (p n : ℕ) [Fact p.Prime] [CharP K p] (hq : Fintype.card F = p ^ n)
include hq

private theorem captured_count (hd : Module.finrank F K = 4) (i j : ℕ) (hij : i + j = 4) :
    Nat.card {x : Cell F (K × K) K i j // ∃ c, x.val ≤ block F K c} =
      Fintype.card F ^ 16 * (gauss (Fintype.card F) 4 i * Nat.choose 1 j) := by
  let e := disjointUnionEquiv
    (fun (x : Cell F (K × K) K i j) (c : Params K) => x.val ≤ block F K c) (by
      intro x c d hc hd'
      by_contra hn
      have hh := common_block_weight F K p n hq hn hc hd'
      rw [wt, x.2.1, x.2.2, hij] at hh
      omega)
  rw [← Nat.card_congr e]
  have h := uniform_card (fun c : Params K => Below (block F K c) i j)
    (gauss (Fintype.card F) 4 i * Nat.choose 1 j) (by
      intro c
      rw [below_count, block_dimension F K p n hq c, hd]
      change _ * (auxSize ({c.1} : Set K)).choose j = _
      rw [size_one])
  simpa only [params_card F K hd] using h

private abbrev Old (i j : ℕ) := {x : Cell F (K × K) K i j // ¬ ∃ c, x.val ≤ block F K c}

private theorem old_count (hd : Module.finrank F K = 4) (i j : ℕ) (hij : i + j = 4) :
    Nat.card (Old F K i j) =
      gauss (Fintype.card F) 8 i * (Fintype.card F ^ 4).choose j -
        Fintype.card F ^ 16 * (gauss (Fintype.card F) 4 i * Nat.choose 1 j) := by
  let e : Cell F (K × K) K i j ≃ Below (⊤ : Ambient F K) i j :=
    { toFun := fun x => ⟨x, le_top⟩
      invFun := Subtype.val
      left_inv _ := rfl
      right_inv _ := rfl }
  have h := (Nat.card_congr e).trans (below_count (⊤ : Ambient F K) i j)
  change Nat.card _ = gauss _ (Module.finrank F (⊤ : Ambient F K).1) i *
    (auxSize (Set.univ : Set K)).choose j at h
  rw [top_dim F K hd, size_univ, quartic_card F K hd] at h
  exact (complement_count (fun x : Cell F (K × K) K i j => ∃ c, x.val ≤ block F K c)).trans
    (by rw [h, captured_count F K p n hq hd i j hij])

/-- `none` is a new block; `some i` is an unabsorbed old hyperplane
of geometric dimension `i`. -/
private abbrev Row : Option (Fin 5) → Type _
  | none => Params K
  | some i => Old F K i (4-i.val)

private def headMap (hd : Module.finrank F K = 4) :
    (Σ k, Row F K k) → Layer (flatRank F K) (roof F K) 4
  | ⟨none, c⟩ => ⟨blockFlat F K c, show block F K c ≤ ⊤ from le_top,
      block_rank F K p n hq hd c⟩
  | ⟨some i, x⟩ => by
    have hw : wt F x.val.val = 4 := by
      rw [wt, x.val.2.1, x.val.2.2]
      have := i.isLt
      omega
    let y : Flat F K := ⟨x.val.val,
      hull_gen (generator F K) (Or.inr (Or.inl ⟨hw, x.2⟩))⟩
    exact ⟨y, show y.val ≤ ⊤ from le_top, (rank_four_iff F K p n hq hd y).mpr
      (Or.inl ⟨hw, x.2⟩)⟩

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
        have hb : blockFlat F K x = blockFlat F K y := Subtype.ext hv
        exact congrArg (fun c : Params K => Sigma.mk (β := Row F K) none c)
          (block_injective F K p n hq hd hb)
      | some j =>
        change block F K x = y.val.val at hv
        exact (y.2 ⟨x, hv.symm.le⟩).elim
    | some i =>
      cases l with
      | none =>
        change x.val.val = block F K y at hv
        exact (x.2 ⟨y, hv.le⟩).elim
      | some j =>
        change x.val.val = y.val.val at hv
        have hij : i = j := Fin.ext <| x.val.2.1.symm.trans
          ((congrArg (fun z : Ambient F K => Module.finrank F z.1) hv).trans y.val.2.1)
        subst j
        exact congrArg (fun b : Old F K i (4-i.val) => Sigma.mk (β := Row F K) (some i) b)
          (Subtype.ext (Subtype.ext hv))
  · rintro ⟨x, _, hr⟩
    rcases (rank_four_iff F K p n hq hd x).mp hr with ⟨hw, hn⟩ | ⟨c, hc⟩
    · change Module.finrank F x.val.1 + auxSize x.val.2 = 4 at hw
      let i : Fin 5 := ⟨Module.finrank F x.val.1, by omega⟩
      let b : Old F K i (4-i.val) := ⟨⟨x.val, rfl, by dsimp [i]; omega⟩, hn⟩
      exact ⟨⟨some i, b⟩, Subtype.ext (Subtype.ext rfl)⟩
    · exact ⟨⟨none, c⟩, Subtype.ext (Subtype.ext hc.symm)⟩

end Hyperplanes

private def high (q : ℕ) (rs : List ℕ) : ℕ :=
  q ^ 16 * alpha q rs 4 1 +
    ∑ i : Fin 5, (gauss q 8 i * binom (q ^ 4) (4-i.val) -
      q ^ 16 * (gauss q 4 i * binom 1 (4-i.val))) * alpha q rs i (4-i.val)

theorem hyperplane_flag_count (F K : Type*) [Field F] [Fintype F] [Field K] [Algebra F K]
    [Fintype K] [FiniteDimensional F K]
    (p n : ℕ) [Fact p.Prime] [CharP K p] (hq : Fintype.card F = p ^ n)
    (hd : Module.finrank F K = 4) (rs : List ℕ) (hr : ∀ s ∈ rs, s < 4) :
    Nat.card (Flags (flatRank F K) (4 :: rs) (roof F K)) = high (Fintype.card F) rs := by
  classical
  let q := Fintype.card F
  letI (k : Option (Fin 5)) : Finite (Row F K k) := by
    cases k <;> dsimp only [Row] <;> infer_instance
  let e := headEquiv F K p n hq hd
  let a : Option (Fin 5) → ℕ := fun
    | none => alpha q rs 4 1
    | some i => alpha q rs i (4-i.val)
  have h := stepCount (rs := rs) e a (by
    intro k b
    have H := prefix_count F K (quartic_large F K hd) rs hr (e ⟨k,b⟩).val
    cases k with
    | none =>
      change Params K at b
      have hU : Module.finrank F (e ⟨none,b⟩).val.val.1 = 4 :=
        (block_dimension F K p n hq b).trans hd
      have hA : auxSize (e ⟨none,b⟩).val.val.2 = 1 := size_one b.1
      exact H.trans (congrArg₂ (alpha q rs) hU hA)
    | some i =>
      have hU : Module.finrank F (e ⟨some i,b⟩).val.val.1 = i.val := b.val.2.1
      have hA : auxSize (e ⟨some i,b⟩).val.val.2 = 4-i.val := b.val.2.2
      exact H.trans (congrArg₂ (alpha q rs) hU hA))
  have hn : Nat.card (Row F K none) = q ^ 16 := params_card F K hd
  have hs (i : Fin 5) : Nat.card (Row F K (some i)) =
      gauss q 8 i * (q ^ 4).choose (4-i.val) -
        q ^ 16 * (gauss q 4 i * Nat.choose 1 (4-i.val)) :=
    old_count F K p n hq hd i.val (4-i.val) (by have := i.isLt; omega)
  change Nat.card _ = high q rs
  simpa only [high, binom_eq, Fintype.sum_option, hn, hs, a, Nat.add_comm] using h

instance closedCompleteLattice {L : Type*} [CompleteLattice L] (G : L → Prop) :
    CompleteLattice (Closed G) := by
  letI : InfSet (Closed G) := ⟨closedInf G⟩
  exact completeLatticeOfInf (Closed G) fun S => closedInf_glb G S

private theorem roof_eq_top (F K : Type*) [Field F] [Fintype F] [Field K] [Algebra F K] :
    roof F K = ⊤ :=
  top_unique (show (⊤ : Flat F K).val ≤ (⊤ : Ambient F K) from le_top)

private theorem rank_roof (F K : Type*) [Field F] [Fintype F] [Field K] [Algebra F K] :
    flatRank F K (roof F K) = 5 := by
  unfold flatRank
  exact if_pos (show (roof F K).val = ⊤ from rfl)

private theorem rank_bot (F K : Type*) [Field F] [Fintype F] [Field K] [Algebra F K]
    [Fintype K] [FiniteDimensional F K] (hd : Module.finrank F K = 4) :
    flatRank F K ⊥ = 0 := by
  have hw : wt F (⊥ : Ambient F K) = 0 := by
    change Module.finrank F (⊥ : Submodule F (K × K)) + auxSize (∅ : Set K) = 0
    simp [auxSize]
  let b := lowFlat F K (⊥ : Ambient F K) (by omega)
  have he : (⊥ : Flat F K) = b :=
    le_antisymm bot_le (show (⊥ : Ambient F K) ≤ _ from bot_le)
  rw [he]
  exact (low_rank_iff F K (quartic_large F K hd) (by decide : 0 < 4) b).2 hw

namespace Chow

/- Stage 2's incidence definition: right convolution by the signed reverse
characteristic kernel first undoes the (-X)-weighted zeta, then applies
the (-1)-weighted zeta. The solver does not take flag counts as input. -/
section Inverse

variable {A : Type*} [CommRing A]

def prefixPart (L : ℕ → A →+ A) (a : A) (f : ℕ → A) : ℕ → A
  | 0 => 0
  | i + 1 => a * (prefixPart L a f i + L i (f i))

def zeta (L : ℕ → A →+ A) (a : A) (f : ℕ → A) (i : ℕ) : A :=
  f i + prefixPart L a f i

private def advance (a : A) (l : A →+ A) (s : A × A) (b : A) : A × A :=
  let u := s.1 + l (b - s.1)
  (a * u, u - s.2)

private def scan (L : ℕ → A →+ A) (a : A) (h : ℕ → A) : ℕ → A × A
  | 0 => (0, 0)
  | i + 1 => advance a (L i) (scan L a h i) (h i)

def unZeta (L : ℕ → A →+ A) (a : A) (h : ℕ → A) (i : ℕ) : A :=
  h i - (scan L a h i).1

private theorem prefix_unZeta (L : ℕ → A →+ A) (a : A) (h : ℕ → A) (n : ℕ) :
    prefixPart L a (unZeta L a h) n = (scan L a h n).1 := by
  induction n with
  | zero => rfl
  | succ i ih =>
    change a * (prefixPart L a (unZeta L a h) i + L i (unZeta L a h i)) =
      a * ((scan L a h i).1 + L i (h i - (scan L a h i).1))
    rw [ih] <;> rfl

theorem zeta_inverse (L : ℕ → A →+ A) (a : A) (h : ℕ → A) :
    zeta L a (unZeta L a h) = h ∧ unZeta L a (zeta L a h) = h := by
  constructor
  · funext i
    change h i - (scan L a h i).1 + prefixPart L a (unZeta L a h) i = h i
    simp [prefix_unZeta]
  · have hs (i : ℕ) : (scan L a (zeta L a h) i).1 = prefixPart L a h i := by
      induction i with
      | zero => rfl
      | succ j ih =>
        change a * ((scan L a (zeta L a h) j).1 +
            L j ((h j + prefixPart L a h j) - (scan L a (zeta L a h) j).1)) =
          a * (prefixPart L a h j + L j (h j))
        simp [ih]
    funext i
    change (h i + prefixPart L a h i) - (scan L a (zeta L a h) i).1 = h i
    simp [hs]

def signedReverse (L : ℕ → A →+ A) (x : A) (h : ℕ → A) : ℕ → A :=
  zeta L (-1) (unZeta L (-x) h)

private theorem scan_second (L : ℕ → A →+ A) (x : A) (h : ℕ → A) (n : ℕ) :
    prefixPart L (-1) (unZeta L (-x) h) n =
      (scan L (-x) h n).1 + (x - 1) * (scan L (-x) h n).2 := by
  induction n with
  | zero => simp [prefixPart, scan]
  | succ i ih =>
    let z := scan L (-x) h i
    let y := L i (h i - z.1)
    change (-1 : A) * (prefixPart L (-1) (unZeta L (-x) h) i + y) =
      -x * (z.1 + y) + (x - 1) * ((z.1 + y) - z.2)
    rw [ih]
    change (-1 : A) * ((z.1 + (x - 1) * z.2) + y) = _
    ring

def reduced (L : ℕ → A →+ A) (x : A) (h : ℕ → A) (i : ℕ) : A :=
  (scan L (-x) h i).2 - h i

theorem reduced_spec (L : ℕ → A →+ A) (x : A) (h : ℕ → A) (i : ℕ) :
    (x - 1) * reduced L x h i = signedReverse L x h i - x * h i := by
  change (x - 1) * ((scan L (-x) h i).2 - h i) =
    (h i - (scan L (-x) h i).1 + prefixPart L (-1) (unZeta L (-x) h) i) -
      x * h i
  rw [scan_second]
  ring

private def feedback (L : ℕ → A →+ A) (x : A) (b : ℕ → A) : ℕ → A × A
  | 0 => (0, 0)
  | i + 1 =>
    let s := feedback L x b i
    advance (-x) (L i) s (b i + s.2)

def solve (L : ℕ → A →+ A) (x : A) (b : ℕ → A) (i : ℕ) := b i + (feedback L x b i).2

theorem solve_inverse (L : ℕ → A →+ A) (x : A) (b : ℕ → A) (i : ℕ) :
    reduced L x (solve L x b) i = -b i := by
  have hs (j : ℕ) : scan L (-x) (solve L x b) j = feedback L x b j := by
    induction j with
    | zero => rfl
    | succ k ih =>
      change advance (-x) (L k) (scan L (-x) (solve L x b) k) (solve L x b k) = _
      rw [ih] <;> rfl
  change (scan L (-x) (solve L x b) i).2 - (b i + (feedback L x b i).2) = -b i
  rw [hs]
  abel

private theorem advance_pair (l : A →+ A) (x p q : A) :
    advance (-x) l (-x * (p + q), p) p =
      let v := (1+x)*p + x*q
      let t := l v - v
      (-x*(t+p), t) := by
  have he : p - (-x * (p+q)) = (1+x)*p + x*q := by ring
  simp only [advance, he]
  apply Prod.ext <;> dsimp only <;> ring

private def seed (A : Type*) [One A] [Zero A] : ℕ → A
  | 0 => 1
  | _ + 1 => 0

end Inverse

abbrev Pol := Polynomial ℤ
abbrev X : Pol := Polynomial.X

def ie {A : Type*} [Sub A] : (List ℕ → A) → List ℕ → A
  | f, [] => f []
  | f, i :: s => ie (fun t => f (i :: t)) s - ie f s

private theorem ie_map {A D : Type*} [AddCommGroup A] [AddCommGroup D]
    (g : A →+ D) (f : List ℕ → A) (s : List ℕ) :
    g (ie f s) = ie (fun t => g (f t)) s := by
  induction s generalizing f with
  | nil => rfl
  | cons i s ih => simp only [ie, map_sub, ih]

structure Gamma where
  g0 : ℤ
  g1 : ℤ
  g2 : ℤ

def Gamma.polynomial (g : Gamma) : Pol :=
  Polynomial.C g.g0 * (1+X)^4 + Polynomial.C g.g1 * X * (1+X)^2 +
    Polynomial.C g.g2 * X^2

def Gamma.discriminant (g : Gamma) := g.g1 ^ 2 - 4 * g.g0 * g.g2

variable {P : Type*} [PartialOrder P] [Finite P]

def flagCount (r : P → ℕ) (t : P) (s : List ℕ) : ℤ := Nat.card (Flags r s t)

def flagH (r : P → ℕ) (t : P) := ie (flagCount r t)

def flagGamma (r : P → ℕ) (t : P) : Gamma :=
  let b := flagH r t
  ⟨b [4,3,2,1], b [4,3,2] + b [4,3,1] + b [4,2,1], b [4,2]⟩

local instance layerFT (r : P → ℕ) (z : P) (i : ℕ) : Fintype (Layer r z i) :=
  Fintype.ofFinite _

private def pick (r : P → ℕ) (i : ℕ) : (P → Pol) →ₗ[Pol] (P → Pol) where
  toFun f t := ∑ p : Layer r t i, f p.val
  map_add' := by intro f g; funext t; exact Finset.sum_add_distrib
  map_smul' := by
    intro c f
    funext t
    change (∑ p : Layer r t i, c * f p.val) = c * ∑ p : Layer r t i, f p.val
    rw [Finset.mul_sum]

private def layers (r : P → ℕ) (i : ℕ) := (pick r i).toAddMonoidHom
private def xRow (P : Type*) : P → Pol := fun _ => X

def dualChow [OrderTop P] (r : P → ℕ) : Pol :=
  solve (layers r) (xRow P) (seed (P → Pol)) (r ⊤) ⊤

private def mark (r : P → ℕ) (i : ℕ) : (P → Pol) →ₗ[Pol] (P → Pol) :=
  pick r i - LinearMap.id

private def entry (r : P → ℕ) (s : List ℕ) (t : P) : Pol :=
  Polynomial.C (flagCount r t s)

private def B (r : P → ℕ) := ie (entry r)

private theorem pick_entry (r : P → ℕ) (i : ℕ) (s : List ℕ) :
    pick r i (entry r s) = entry r (i :: s) := by
  funext t
  change (∑ p : Layer r t i, Polynomial.C (Nat.card (Flags r s p.val) : ℤ)) =
    Polynomial.C (Nat.card (Σ p : Layer r t i, Flags r s p.val) : ℤ)
  rw [sigma_card]
  simp only [Nat.cast_sum, map_sum]

private theorem mark_B (r : P → ℕ) (i : ℕ) (s : List ℕ) :
    mark r i (B r s) = B r (i :: s) := by
  have e : pick r i (B r s) = ie (fun t => pick r i (entry r t)) s :=
    ie_map (pick r i).toAddMonoidHom (entry r) s
  change pick r i (B r s) - B r s = ie (fun t => entry r (i :: t)) s - B r s
  rw [e]
  simp only [pick_entry]

private theorem B_nil (r : P → ℕ) : B r [] = 1 := by
  funext t
  simp [B, ie, entry, flagCount, Flags]

private theorem B_at (r : P → ℕ) (s : List ℕ) (t : P) :
    B r s t = Polynomial.C (flagH r t s) := by
  let ev : (P → Pol) →+ Pol :=
    { toFun := fun f => f t
      map_zero' := rfl
      map_add' _ _ := rfl }
  exact (ie_map ev (entry r) s).trans
    (ie_map (Polynomial.C : ℤ →+* Pol).toAddMonoidHom (flagCount r t) s).symm

private def pair (r : P → ℕ) : ℕ → (P → Pol) × (P → Pol)
  | 0 => (B r [], 0)
  | n+1 =>
    let s := pair r n
    (mark r (n+1) ((1+X) • s.1 + X • s.2), s.1)

private theorem state_flags (r : P → ℕ) (h0 : layers r 0 1 = 1) (n : ℕ) :
    feedback (layers r) (xRow P) (seed (P → Pol)) (n+1) =
      (-xRow P * ((pair r n).1 + (pair r n).2), (pair r n).1) := by
  induction n with
  | zero => simp [feedback, advance, seed, pair, B_nil, h0]
  | succ n ih =>
    rw [feedback, ih]
    simp only [seed, zero_add]
    exact advance_pair (layers r (n+1)) (xRow P) (pair r n).1 (pair r n).2

private theorem layer_zero [OrderBot P] (r : P → ℕ) (hb : r ⊥ = 0) (hm : StrictMono r) :
    layers r 0 1 = 1 := by
  classical
  funext t
  let e : Layer r t 0 ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨⊥, bot_le, hb⟩
      left_inv := by
        intro a
        apply Subtype.ext
        change ⊥ = a.val
        by_contra hn
        have hl := hm (lt_of_le_of_ne bot_le hn)
        rw [hb, a.2.2] at hl
        exact (Nat.lt_irrefl 0) hl
      right_inv _ := rfl }
  have hc : Fintype.card (Layer r t 0) = 1 := by simpa using Fintype.card_congr e
  change (∑ _a : Layer r t 0, (1 : Pol)) = 1
  simp [hc]

theorem dualChow_rank_five [BoundedOrder P] (r : P → ℕ) (hb : r ⊥ = 0)
    (hm : StrictMono r) (ht : r ⊤ = 5) :
    dualChow r = (flagGamma r ⊤).polynomial := by
  unfold dualChow
  rw [ht]
  change ((0 : P → Pol) + (feedback (layers r) (xRow P) (seed (P → Pol)) (4+1)).2) ⊤ = _
  rw [state_flags r (layer_zero r hb hm) 4, zero_add]
  simp only [pair, map_add, map_smul, smul_add, smul_zero, add_zero, mark_B,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, B_at, Gamma.polynomial, flagGamma]
  ring

end Chow

local instance prime17 : Fact (Nat.Prime 17) := ⟨by decide⟩

abbrev Base := ZMod 17
abbrev Ext := GaloisField 17 4

private theorem degree17 : Module.finrank Base Ext = 4 := by
  apply GaloisField.finrank <;> decide

private theorem base_card : Fintype.card Base = 17 := ZMod.card 17

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem family_discriminant :
    (Chow.flagGamma (flatRank Base Ext) (roof Base Ext)).discriminant =
      -11062769241414341239970603495681493737981374532130995 := by
  classical
  letI : Fintype Ext := Fintype.ofFinite _
  have low (s : List ℕ) (hs : ∀ i ∈ s, i < 4) :
      Nat.card (Flags (flatRank Base Ext) s (roof Base Ext)) = alpha 17 s 8 (17^4) := by
    simpa only [base_card] using low_flag_count Base Ext degree17 s hs
  have upper (s : List ℕ) (hs : ∀ i ∈ s, i < 4) :
      Nat.card (Flags (flatRank Base Ext) (4 :: s) (roof Base Ext)) = high 17 s := by
    simpa only [base_card] using
      hyperplane_flag_count Base Ext 17 1 (by rw [base_card, pow_one]) degree17 s hs
  simp (disch := (simp <;> omega)) only [Chow.Gamma.discriminant, Chow.flagGamma,
    Chow.flagH, Chow.ie, Chow.flagCount, upper, low]
  decide +kernel

theorem family_polynomial :
    Chow.dualChow (flatRank Base Ext) =
      (Chow.flagGamma (flatRank Base Ext) (roof Base Ext)).polynomial := by
  letI : Fintype Ext := Fintype.ofFinite _
  have ht : flatRank Base Ext (⊤ : Flat Base Ext) = 5 :=
    (congrArg (flatRank Base Ext) (roof_eq_top Base Ext).symm).trans (rank_roof Base Ext)
  rw [roof_eq_top Base Ext]
  exact Chow.dualChow_rank_five (flatRank Base Ext) (rank_bot Base Ext degree17)
    (rank_strict Base Ext 17 1 (by rw [base_card, pow_one]) degree17) ht

theorem _root_.dualChow_counterexample_q17 :
    let r := flatRank Base Ext
    let g := Chow.flagGamma r (roof Base Ext)
    Chow.dualChow r = g.polynomial ∧ g.discriminant < 0 :=
  ⟨family_polynomial, family_discriminant.trans_lt (by decide)⟩

end Q17

end

#print axioms Q17.low_flag_count
#print axioms Q17.hyperplane_flag_count
#print axioms Q17.Chow.zeta_inverse
#print axioms Q17.Chow.reduced_spec
#print axioms Q17.Chow.solve_inverse
#print axioms Q17.Chow.dualChow_rank_five
#print axioms Q17.family_polynomial
#print axioms Q17.family_discriminant
#print axioms dualChow_counterexample_q17
```

For the stage-3 flat lattice over `ZMod 17` and `GaloisField 17 4`, the actual flag counts give the gamma coefficients of the incidence-defined dual Chow polynomial, with discriminant `-11062769241414341239970603495681493737981374532130995 < 0`.

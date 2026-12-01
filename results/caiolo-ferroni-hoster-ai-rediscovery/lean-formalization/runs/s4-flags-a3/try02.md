```lean
import Mathlib

noncomputable section

open scoped BigOperators Classical
open Module

namespace FamilyFlags

universe u

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

/- The arithmetic side uses the stage-1 Gaussian recurrence, not a
cardinality definition of the Gaussian coefficient. -/

def gaussian (q : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | d + 1, i + 1 => gaussian q d i + q ^ (i + 1) * gaussian q d (i + 1)

def binom (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

private theorem binom_eq (n k : ℕ) : binom n k = n.choose k := by
  unfold binom
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  first
  | exact Nat.mul_div_cancel _ (Nat.factorial_pos k)
  | rw [Nat.mul_comm, Nat.mul_div_cancel _ (Nat.factorial_pos k)]
  | simp [Nat.factorial_pos]

def productFlags (q : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 1
  | s :: rs, d, t =>
    ∑ i : Fin (s + 1),
      gaussian q d i * binom t (s - i.val) * productFlags q rs i (s - i.val)

def fourRows (q : ℕ) (rs : List ℕ) : ℤ :=
  let m := q ^ 4
  let b := (q : ℤ) ^ 16
  let N (i : ℕ) : ℤ := gaussian q 8 i
  let A (d t : ℕ) : ℤ := productFlags q rs d t
  (N 4 - b) * A 4 0 + b * A 4 1 +
    ((m : ℤ) * N 3 - b * (gaussian q 4 3 : ℤ)) * A 3 1 +
    N 2 * (binom m 2 : ℤ) * A 2 2 +
    N 1 * (binom m 3 : ℤ) * A 1 3 +
    (binom m 4 : ℤ) * A 0 4

def flagCount (q : ℕ) : List ℕ → ℤ
  | [] => 1
  | s :: rs =>
    if s = 4 then fourRows q rs else (productFlags q (s :: rs) 8 (q ^ 4) : ℤ)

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

private theorem partition_card {X : Type*} [Finite X] (P : X → Prop) :
    Nat.card {x // P x} + Nat.card {x // ¬ P x} = Nat.card X := by
  classical
  let e : ({x // P x} ⊕ {x // ¬ P x}) ≃ X :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun x => if h : P x then Sum.inl ⟨x, h⟩ else Sum.inr ⟨x, h⟩
      left_inv := by rintro (⟨x, h⟩ | ⟨x, h⟩) <;> simp [h]
      right_inv := by intro x; by_cases h : P x <;> simp [h] }
  simpa only [Nat.card_sum] using Nat.card_congr e

private theorem complement_count {X : Type*} [Finite X] (P : X → Prop) :
    Nat.card {x // ¬ P x} = Nat.card X - Nat.card {x // P x} := by
  have := partition_card P
  omega

/- Ordered independent vectors give a double count. The signed version
of the product makes the Pascal identity valid even outside the triangle. -/

private def draws (q d : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, r => (q ^ d - q ^ r) * draws q d k (r + 1)

private def D (q d : ℕ) : ℕ → ℕ → ℤ
  | 0, _ => 1
  | k + 1, r => ((q : ℤ) ^ d - (q : ℤ) ^ r) * D q d k (r + 1)

private theorem draws_pos {q : ℕ} (hq : 1 < q) (d k r : ℕ) (h : r + k ≤ d) :
    0 < draws q d k r := by
  induction k generalizing r with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    exact Nat.mul_pos
      (Nat.sub_pos_of_lt ((pow_right_strictMono₀ hq) (by omega : r < d)))
      (ih (r + 1) (by omega))

private theorem draws_cast (q d k r : ℕ) (hq : 1 < q) (h : r ≤ d) :
    (draws q d k r : ℤ) = D q d k r := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    rcases h.lt_or_eq with hr | rfl
    · have hp : q ^ r ≤ q ^ d := (pow_right_strictMono₀ hq).monotone hr.le
      simp only [draws, D, Nat.cast_mul, Nat.cast_sub hp, Nat.cast_pow,
        ih (r + 1) (by omega)]
    · simp [draws, D]

private theorem D_last (q d k r : ℕ) :
    D q d (k + 1) r = D q d k r * ((q : ℤ) ^ d - (q : ℤ) ^ (r + k)) := by
  induction k generalizing r with
  | zero => simp [D]
  | succ k ih =>
    change ((q : ℤ)^d - (q : ℤ)^r) * D q d (k + 1) (r + 1) = _
    rw [ih (r + 1)]
    simp only [D, show r + 1 + k = r + (k + 1) by omega, mul_assoc]

private theorem D_shift (q d k r : ℕ) :
    D q (d + 1) k (r + 1) = (q : ℤ)^k * D q d k r := by
  induction k generalizing r with
  | zero => simp [D]
  | succ k ih =>
    simp only [D, ih (r + 1), pow_succ] <;> ring

private theorem D_both (q d k : ℕ) :
    D q (d + 1) (k + 1) 0 =
      ((q : ℤ)^(d + 1) - 1) * ((q : ℤ)^k * D q d k 0) := by
  change ((q : ℤ)^(d + 1) - (q : ℤ)^0) * D q (d + 1) k (0 + 1) = _
  rw [pow_zero, D_shift]

private theorem gaussian_draw (q d : ℕ) :
    ∀ k, (gaussian q d k : ℤ) * D q k k 0 = D q d k 0 := by
  induction d with
  | zero =>
    intro k
    cases k <;> simp [gaussian, D]
  | succ d ih =>
    intro k
    cases k with
    | zero => simp [gaussian, D]
    | succ k =>
      calc
        _ = (gaussian q d k : ℤ) * D q (k+1) (k+1) 0 +
            (q : ℤ)^(k+1) * ((gaussian q d (k+1) : ℤ) * D q (k+1) (k+1) 0) := by
              simp only [gaussian, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
              ring
        _ = _ := by
          rw [ih (k+1), D_both q k k, D_both q d k, D_last q d k 0, Nat.zero_add,
            ← ih k]
          simp only [pow_succ] <;> ring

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
    have he : a • v = x := ha
    by_cases h : a = 0
    · have hx0 : x = 0 := by simpa only [h, zero_smul] using he.symm
      exact hx0.symm ▸ (⊥ : Submodule F V).zero_mem
    · rw [← he] at hu
      have hh := U.smul_mem a⁻¹ hu
      exact (hv (by simpa [smul_smul, h] using hh)).elim
  have hd : Module.finrank F ↥(U ⊔ L : Submodule F V) +
        Module.finrank F ↥(U ⊓ L : Submodule F V) =
      Module.finrank F U + Module.finrank F L :=
    Submodule.finrank_sup_add_finrank_inf_eq U L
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

theorem subspaces_below_count (H : Submodule F V) (k : ℕ) :
    Nat.card (SubspacesBelow H k) = gaussian (Fintype.card F) (Module.finrank F H) k := by
  let q := Fintype.card F
  let d := Module.finrank F H
  have hq : 1 < q := Fintype.one_lt_card
  have hc : Nat.card (SubspacesBelow H k) * draws q k k 0 = draws q d k 0 := calc
    _ = Nat.card (Σ S : SubspacesBelow H k, Words k ⊥ S.val) :=
      (uniform_card _ _ (fun S : SubspacesBelow H k => by
        simpa [q, S.2.2] using word_card k (⊥ : Submodule F V) S.val bot_le)).symm
    _ = Nat.card (Words k ⊥ H) := Nat.card_congr (wordPartition k H)
    _ = _ := by simpa [q, d] using word_card k (⊥ : Submodule F V) H bot_le
  have castD (j : ℕ) : (draws q j k 0 : ℤ) = D q j k 0 :=
    draws_cast q j k 0 hq (Nat.zero_le _)
  have hg := gaussian_draw q d k
  rw [← castD k, ← castD d] at hg
  have hg' : gaussian q d k * draws q k k 0 = draws q d k 0 := by exact_mod_cast hg
  exact mul_right_cancel₀ (draws_pos hq k k 0 (by omega)).ne' (hc.trans hg'.symm)

end Subspaces

def hull {L : Type*} [CompleteLattice L] (G : L → Prop) (x : L) : L :=
  sInf {z | G z ∧ x ≤ z}

private theorem le_hull {L : Type*} [CompleteLattice L] (G : L → Prop) (x : L) :
    x ≤ hull G x := le_sInf fun _ hz => hz.2

private theorem hull_of_generator {L : Type*} [CompleteLattice L]
    (G : L → Prop) {x : L} (h : G x) : hull G x = x :=
  le_antisymm (sInf_le (show x ∈ {z | G z ∧ x ≤ z} from ⟨h, le_rfl⟩)) (le_hull G x)

abbrev Box (F V T : Type*) [Field F] [AddCommGroup V] [Module F V] :=
  Submodule F V × Set T

def wt (F : Type*) {V T : Type*} [Field F] [AddCommGroup V] [Module F V]
    (x : Box F V T) : ℕ := Module.finrank F x.1 + x.2.ncard

abbrev Cell (F V T : Type*) [Field F] [AddCommGroup V] [Module F V] (i j : ℕ) :=
  {x : Box F V T // Module.finrank F x.1 = i ∧ x.2.ncard = j}

abbrev Below {F V T : Type*} [Field F] [AddCommGroup V] [Module F V]
    (z : Box F V T) (i j : ℕ) := {x : Cell F V T i j // x.val ≤ z}

private theorem subsets_below_count {T : Type*} [Fintype T] (A : Set T) (j : ℕ) :
    Nat.card {B : Set T // B ⊆ A ∧ B.ncard = j} = A.ncard.choose j := by
  classical
  let s := A.toFinset.powersetCard j
  have size (B : Set T) : B.toFinset.card = B.ncard := by
    simpa only [Set.coe_toFinset] using (Set.ncard_coe_finset B.toFinset).symm
  let e : {B : Set T // B ⊆ A ∧ B.ncard = j} ≃ ↥s :=
    { toFun := fun B => ⟨B.val.toFinset, Finset.mem_powersetCard.mpr
        ⟨fun x hx => by simpa using B.2.1 (show x ∈ B.val by simpa using hx),
         (size _).trans B.2.2⟩⟩
      invFun := fun b => by
        have hb := Finset.mem_powersetCard.mp (show b.val ∈ A.toFinset.powersetCard j from b.2)
        exact ⟨(b.val : Set T), fun x hx => by simpa using hb.1 hx,
          (Set.ncard_coe_finset _).trans hb.2⟩
      left_inv := fun B => Subtype.ext (by simp)
      right_inv := fun b => Subtype.ext (by simp) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  exact (Finset.card_powersetCard _ _).trans (congrArg (fun n : ℕ => n.choose j) (size A))

theorem below_count {F V T : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype F] [Fintype V] [FiniteDimensional F V] [Fintype T]
    (z : Box F V T) (i j : ℕ) :
    Nat.card (Below z i j) =
      gaussian (Fintype.card F) (Module.finrank F z.1) i * z.2.ncard.choose j := by
  let e : Below z i j ≃ SubspacesBelow z.1 i × {A : Set T // A ⊆ z.2 ∧ A.ncard = j} :=
    { toFun := fun x => (⟨x.val.val.1, x.2.1, x.val.2.1⟩, ⟨x.val.val.2, x.2.2, x.val.2.2⟩)
      invFun := fun ⟨U,A⟩ => ⟨⟨(U.val,A.val), U.2.2, A.2.2⟩, U.2.1, A.2.1⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [Nat.card_congr e, Nat.card_prod, subspaces_below_count, subsets_below_count]

abbrev Params (K : Type*) := K × K × K × K

def value {K : Type*} [Field K] (q : ℕ) (c : Params K) (t : K) : K :=
  c.2.1 * t + c.2.2.1 * t ^ q + c.2.2.2 * t ^ (q ^ 2) + c.1 * t ^ (q ^ 3)

section Geometry

variable (F K : Type*) [Field F] [Fintype F] [Field K] [Algebra F K]

abbrev Ambient := Box F (K × K) K

def block (c : Params K) : Ambient F K :=
  (Submodule.span F (Set.range fun t : K => (t, value (Fintype.card F) c t)), {c.1})

def generator (x : Ambient F K) : Prop :=
  wt F x < 4 ∨ (wt F x = 4 ∧ ¬ ∃ c, x ≤ block F K c) ∨ ∃ c, x = block F K c

abbrev Flat := {x : Ambient F K // hull (generator F K) x = x}

def roof : Flat F K := ⟨⊤, top_unique (le_hull _ _)⟩

def flatRank (x : Flat F K) : ℕ := if x.val = ⊤ then 5 else min 4 (wt F x.val)

private def lowFlat (x : Ambient F K) (h : wt F x < 4) : Flat F K :=
  ⟨x, hull_of_generator _ (Or.inl h : generator F K x)⟩

private def blockFlat (c : Params K) : Flat F K :=
  ⟨block F K c, hull_of_generator (generator F K) (Or.inr (Or.inr ⟨c, rfl⟩))⟩

end Geometry

section Separation

variable {K : Type*} [Field K]

private def poly2 (q : ℕ) (u v w : K) : Polynomial K :=
  Polynomial.monomial 1 u + Polynomial.monomial q v + Polynomial.monomial (q ^ 2) w

private def poly3 (q : ℕ) (a u v w : K) : Polynomial K :=
  poly2 q u v w + Polynomial.monomial (q ^ 3) a

private theorem degSum {f g : Polynomial K} {d : ℕ}
    (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d) : (f + g).natDegree ≤ d :=
  (Polynomial.natDegree_add_le _ _).trans (max_le hf hg)

private theorem agreement [Fintype K] (q : ℕ) (hq : 1 < q) (c d : Params K) (hne : c ≠ d) :
    Nat.card {t : K // value q c t = value q d t} ≤ q ^ 3 ∧
      (c.1 = d.1 → Nat.card {t : K // value q c t = value q d t} ≤ q ^ 2) := by
  classical
  rcases c with ⟨a, u, v, w⟩
  rcases d with ⟨a', u', v', w'⟩
  have h2 : q < q ^ 2 := by
    simpa only [pow_one] using (pow_right_strictMono₀ hq) (by decide : 1 < 2)
  have h3 : q ^ 2 < q ^ 3 := (pow_right_strictMono₀ hq) (by decide)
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
  let B := {t : K // value q (a,u,v,w) t = value q (a',u',v',w') t}
  let emb : B ↪ K := ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : Finset.univ.map emb ⊆ f.roots.toFinset := by
    intro t ht
    obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp ht
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hf).mpr
    have he := z.2
    change u * z.val + v * z.val ^ q + w * z.val ^ (q ^ 2) + a * z.val ^ (q ^ 3) =
      u' * z.val + v' * z.val ^ q + w' * z.val ^ (q ^ 2) + a' * z.val ^ (q ^ 3) at he
    change f.eval z.val = 0
    simp only [f, poly3, poly2, Polynomial.eval_add, Polynomial.eval_monomial, pow_one]
    linear_combination he
  have hroot : Nat.card B ≤ f.natDegree := calc
    _ = (Finset.univ.map emb).card := by simp [Nat.card_eq_fintype_card]
    _ ≤ f.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ f.roots.card := Multiset.toFinset_card_le _
    _ ≤ _ := Polynomial.card_roots' f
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

end Separation

section Dimensions

variable (F K : Type*) [Field F] [Fintype F] [Field K] [Fintype K]
  [Algebra F K] [FiniteDimensional F K] (hd : Module.finrank F K = 4)
include hd

private theorem quartic_card : Fintype.card K = Fintype.card F ^ 4 := by
  simpa only [hd] using (Module.card_eq_pow_finrank :
    Fintype.card K = Fintype.card F ^ Module.finrank F K)

private theorem params_card : Nat.card (Params K) = Fintype.card F ^ 16 := by
  simp only [Params, Nat.card_eq_fintype_card, Fintype.card_prod, quartic_card F K hd]
  ring

private theorem top_dim : Module.finrank F (⊤ : Ambient F K).1 = 8 := by
  change Module.finrank F (⊤ : Submodule F (K × K)) = 8
  simp [Module.finrank_prod, hd]

private theorem top_size : (Set.univ : Set K).ncard = Fintype.card F ^ 4 := by
  rw [Set.ncard_univ]
  exact (show Nat.card K = Fintype.card K from Nat.card_eq_fintype_card).trans
    (quartic_card F K hd)

private theorem top_large : 4 < wt F (⊤ : Ambient F K) := by
  rw [wt, top_dim F K hd]
  omega

end Dimensions

section Graphs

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
  change Module.finrank F (block F K c).1 + ({c.1} : Set K).ncard = 5
  rw [block_dimension F K p n hq, hd, Set.ncard_singleton]

private theorem block_rank (hd : Module.finrank F K = 4) (c : Params K) :
    flatRank F K (blockFlat F K c) = 4 := by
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

theorem common_block_weight {c d : Params K} (hne : c ≠ d) {x : Ambient F K}
    (hc : x ≤ block F K c) (hd : x ≤ block F K d) : wt F x ≤ 3 := by
  classical
  let q := Fintype.card F
  have hq' : 1 < q := Fintype.one_lt_card
  let B := {t : K // value q c t = value q d t}
  have yc (z : x.1) : z.val.2 = value q c z.val.1 :=
    (block_mem F K p n hq c _ _).mp (hc.1 z.2)
  have yd (z : x.1) : z.val.2 = value q d z.val.1 :=
    (block_mem F K p n hq d _ _).mp (hd.1 z.2)
  let f : x.1 → B := fun z => ⟨z.val.1, (yc z).symm.trans (yd z)⟩
  have hf : Function.Injective f := by
    intro z w he
    have h1 : z.val.1 = w.val.1 := congrArg Subtype.val he
    exact Subtype.ext (Prod.ext h1 (by rw [yc z, yc w, h1]))
  have hcard : q ^ Module.finrank F x.1 ≤ Nat.card B := by
    have hv : Fintype.card x.1 = Fintype.card F ^ Module.finrank F x.1 :=
      Module.card_eq_pow_finrank
    change Fintype.card F ^ Module.finrank F x.1 ≤ Nat.card B
    rw [← hv, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective f hf
  have dim_le (k : ℕ) (h : Nat.card B ≤ q ^ k) : Module.finrank F x.1 ≤ k := by
    by_contra! hn
    exact (not_lt_of_ge (hcard.trans h)) ((pow_right_strictMono₀ hq') hn)
  have hb := agreement q hq' c d hne
  change Module.finrank F x.1 + x.2.ncard ≤ 3
  by_cases ha : c.1 = d.1
  · have h2 := dim_le 2 (hb.2 ha)
    have h1 : x.2.ncard ≤ 1 :=
      (Set.ncard_le_ncard (show x.2 ⊆ {c.1} from hc.2)).trans_eq (Set.ncard_singleton _)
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
    simpa only [he, Set.ncard_empty, Nat.add_zero] using h3

private theorem block_injective (hd : Module.finrank F K = 4) :
    Function.Injective (blockFlat F K) := by
  intro c d h
  have he : block F K c = block F K d := congrArg Subtype.val h
  by_contra hn
  have hh := common_block_weight F K p n hq hn (le_refl (block F K c)) he.le
  rw [block_weight F K p n hq hd] at hh
  omega

end Graphs

section Classification

variable (F K : Type*) [Field F] [Fintype F] [Field K] [Algebra F K]
  [Fintype K] [FiniteDimensional F K]

private theorem low_rank_iff (hd : Module.finrank F K = 4) {s : ℕ} (hs : s < 4)
    (x : Flat F K) : flatRank F K x = s ↔ wt F x.val = s := by
  have ht := top_large F K hd
  by_cases hx : x.val = ⊤
  · rw [flatRank, if_pos hx, hx]
    omega
  · rw [flatRank, if_neg hx]
    omega

private theorem weight_strict : StrictMono (wt F : Ambient F K → ℕ) := by
  intro x y h
  have hu : x.1 ≤ y.1 := h.le.1
  have hs : x.2 ≤ y.2 := h.le.2
  have hd := Submodule.finrank_mono hu
  have hc : x.2.ncard ≤ y.2.ncard := Set.ncard_le_ncard hs
  by_cases he : x.1 = y.1
  · have hn : x.2 ≠ y.2 := fun e => h.ne (Prod.ext he e)
    have hlt := Set.ncard_lt_ncard (lt_of_le_of_ne hs hn) (Set.toFinite _)
    unfold wt
    omega
  · have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hu he)
    unfold wt
    omega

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
    · have hm := (weight_strict F K).monotone hle
      omega
    · have hz4 := h.1
      have he : x.val = z := by
        by_contra hn
        have := weight_strict F K (lt_of_le_of_ne hle hn)
        omega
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

theorem rank_four_iff (hd : Module.finrank F K = 4) (x : Flat F K) :
    flatRank F K x = 4 ↔
      (wt F x.val = 4 ∧ ¬ ∃ c, x.val ≤ block F K c) ∨ ∃ c, x.val = block F K c := by
  constructor
  · intro hx
    rcases flat_cases F K p n hq x with he | hl | ho | hb
    · simp [flatRank, he] at hx
    · have hh := (low_rank_iff F K hd hl x).mpr rfl
      omega
    · exact Or.inl ho
    · exact Or.inr hb
  · rintro (⟨hw, _⟩ | ⟨c, hc⟩)
    · have ht := top_large F K hd
      have hn : x.val ≠ ⊤ := fun he => by rw [he] at hw; omega
      simp [flatRank, hn, hw]
    · have he : x = blockFlat F K c := Subtype.ext hc
      rw [he]
      exact block_rank F K p n hq hd c

end Classification

abbrev Layer {P : Type*} [Preorder P] (ρ : P → ℕ) (z : P) (s : ℕ) :=
  {x : P // x ≤ z ∧ ρ x = s}

/-- A flag chooses actual nested flats. Distinct successive ranks make
the inclusions strict, without any multiplicity from inclusion witnesses. -/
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

private theorem stepCount {P I : Type*} [Preorder P] [Finite P] [Fintype I]
    {ρ : P → ℕ} {z : P} {s : ℕ} {rs : List ℕ} {T : I → Type*} [∀ i, Finite (T i)]
    (e : (Σ i, T i) ≃ Layer ρ z s) (a : I → ℕ)
    (ha : ∀ i (b : T i), Nat.card (Flags ρ rs (e ⟨i,b⟩).val) = a i) :
    Nat.card (Flags ρ (s :: rs) z) = ∑ i, Nat.card (T i) * a i := by
  classical
  letI (i : I) : Fintype (T i) := Fintype.ofFinite _
  letI : Fintype (Layer ρ z s) := Fintype.ofFinite _
  change Nat.card (Σ l : Layer ρ z s, Flags ρ rs l.val) = _
  rw [sigma_card]
  calc
    _ = ∑ x : Σ i, T i, Nat.card (Flags ρ rs (e x).val) :=
      (e.sum_comp (fun l : Layer ρ z s => Nat.card (Flags ρ rs l.val))).symm
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro i _
      calc
        _ = ∑ _b : T i, a i := Finset.sum_congr rfl fun b _ => ha i b
        _ = _ := by simp [Nat.card_eq_fintype_card]

section LowFlags

variable (F K : Type*) [Field F] [Fintype F] [Field K] [Algebra F K]
  [Fintype K] [FiniteDimensional F K]

private def lowLayer (hd : Module.finrank F K = 4) {s : ℕ} (hs : s < 4) (z : Flat F K) :
    (Σ i : Fin (s + 1), Below z.val i (s - i.val)) ≃ Layer (flatRank F K) z s where
  toFun b :=
    let x := b.2.val.val
    have hw : wt F x = s := by
      change Module.finrank F b.2.val.val.1 + b.2.val.val.2.ncard = s
      rw [b.2.val.2.1, b.2.val.2.2]
      have := b.1.isLt
      omega
    let y := lowFlat F K x (hw.trans_lt hs)
    ⟨y, b.2.2, (low_rank_iff F K hd hs y).mpr hw⟩
  invFun l := by
    let x := l.val.val
    have hw : Module.finrank F x.1 + x.2.ncard = s :=
      (low_rank_iff F K hd hs l.val).mp l.2.2
    exact ⟨⟨Module.finrank F x.1, by omega⟩, ⟨x, rfl, by dsimp only; omega⟩, l.2.1⟩
  left_inv := by
    rintro ⟨⟨i, hi⟩, ⟨x, hU, hA⟩, hle⟩
    change Module.finrank F x.1 = i at hU
    subst i
    rfl
  right_inv _ := rfl

theorem prefix_count (hd : Module.finrank F K = 4) (rs : List ℕ) :
    (∀ s ∈ rs, s < 4) → ∀ z : Flat F K,
      Nat.card (Flags (flatRank F K) rs z) =
        productFlags (Fintype.card F) rs (Module.finrank F z.val.1) z.val.2.ncard := by
  induction rs with
  | nil => intro _ z; simp [Flags, productFlags]
  | cons s rs ih =>
    intro hr z
    have hs : s < 4 := hr s (by simp)
    have ht : ∀ t ∈ rs, t < 4 := fun t h => hr t (List.mem_cons_of_mem _ h)
    let e := lowLayer F K hd hs z
    calc
      _ = ∑ i : Fin (s+1), Nat.card (Below z.val i (s-i.val)) *
          productFlags (Fintype.card F) rs i (s-i.val) := by
        apply stepCount e
        intro i b
        have hU : Module.finrank F (e ⟨i,b⟩).val.val.1 = i.val := b.val.2.1
        have hA : (e ⟨i,b⟩).val.val.2.ncard = s-i.val := b.val.2.2
        exact (ih ht _).trans (congrArg₂ (productFlags (Fintype.card F) rs) hU hA)
      _ = _ := by simp only [productFlags, below_count, binom_eq]

theorem low_flag_count (hd : Module.finrank F K = 4) (rs : List ℕ) (hr : ∀ s ∈ rs, s < 4) :
    Nat.card (Flags (flatRank F K) rs (roof F K)) =
      productFlags (Fintype.card F) rs 8 (Fintype.card F ^ 4) := by
  have h := prefix_count F K hd rs hr (roof F K)
  change Nat.card _ = productFlags _ rs (Module.finrank F (⊤ : Ambient F K).1)
    (Set.univ : Set K).ncard at h
  simpa only [top_dim F K hd, top_size F K hd] using h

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

/-- Expand only the five *indices*. No subspace types, Gaussian
recursions or tail flag recursions need to be normalized in this step. -/
private theorem expand_rows (m : ℕ) (b : ℤ) (N L : ℕ → ℤ) (A : ℕ → ℕ → ℤ)
    (hN : N 0 = 1) (hL : L 4 = 1) :
    b * A 4 1 + (∑ i : Fin 5,
      (N i * (m.choose (4-i.val) : ℤ) -
        b * (L i * (Nat.choose 1 (4-i.val) : ℤ))) * A i (4-i.val)) =
    (N 4 - b) * A 4 0 + b * A 4 1 + ((m : ℤ) * N 3 - b * L 3) * A 3 1 +
      N 2 * (m.choose 2 : ℤ) * A 2 2 + N 1 * (m.choose 3 : ℤ) * A 1 3 +
      (m.choose 4 : ℤ) * A 0 4 := by
  norm_num [Fin.sum_univ_succ, Fin.val_succ, hN, hL, Nat.choose_one_right] <;> ring

section Hyperplanes

variable (F K : Type*) [Field F] [Fintype F] [Field K] [Algebra F K]
  [Fintype K] [FiniteDimensional F K]
  (p n : ℕ) [Fact p.Prime] [CharP K p] (hq : Fintype.card F = p ^ n)
include hq

private theorem captured_count (hd : Module.finrank F K = 4) (i j : ℕ) (hij : i + j = 4) :
    Nat.card {x : Cell F (K × K) K i j // ∃ c, x.val ≤ block F K c} =
      Fintype.card F ^ 16 * (gaussian (Fintype.card F) 4 i * Nat.choose 1 j) := by
  let e := disjointUnionEquiv
    (fun (x : Cell F (K × K) K i j) (c : Params K) => x.val ≤ block F K c) (by
      intro x c d hc hd'
      by_contra hn
      have hh := common_block_weight F K p n hq hn hc hd'
      rw [wt, x.2.1, x.2.2, hij] at hh
      omega)
  rw [← Nat.card_congr e]
  have h := uniform_card (fun c : Params K => Below (block F K c) i j)
    (gaussian (Fintype.card F) 4 i * Nat.choose 1 j) (by
      intro c
      rw [below_count, block_dimension F K p n hq c, hd]
      change _ * ({c.1} : Set K).ncard.choose j = _
      rw [Set.ncard_singleton])
  simpa only [params_card F K hd] using h

abbrev Old (i j : ℕ) := {x : Cell F (K × K) K i j // ¬ ∃ c, x.val ≤ block F K c}

private theorem old_count (hd : Module.finrank F K = 4) (i j : ℕ) (hij : i + j = 4) :
    let q := Fintype.card F
    (Nat.card (Old F K i j) : ℤ) =
      (gaussian q 8 i : ℤ) * ((q ^ 4).choose j : ℤ) -
        (q : ℤ)^16 * ((gaussian q 4 i : ℤ) * (Nat.choose 1 j : ℤ)) := by
  dsimp only
  let e : Cell F (K × K) K i j ≃ Below (⊤ : Ambient F K) i j :=
    { toFun := fun x => ⟨x, le_top⟩
      invFun := Subtype.val
      left_inv _ := rfl
      right_inv _ := rfl }
  have h := (Nat.card_congr e).trans (below_count (⊤ : Ambient F K) i j)
  change Nat.card _ = gaussian _ (Module.finrank F (⊤ : Ambient F K).1) i *
    (Set.univ : Set K).ncard.choose j at h
  rw [top_dim F K hd, top_size F K hd] at h
  have part := partition_card (fun x : Cell F (K × K) K i j => ∃ c, x.val ≤ block F K c)
  rw [captured_count F K p n hq hd i j hij, h] at part
  have addCounts : Nat.card (Old F K i j) +
      Fintype.card F ^ 16 * (gaussian (Fintype.card F) 4 i * Nat.choose 1 j) =
      gaussian (Fintype.card F) 8 i * (Fintype.card F ^ 4).choose j :=
    (Nat.add_comm ..).trans part
  apply eq_sub_of_add_eq
  exact_mod_cast addCounts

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
      hull_of_generator (generator F K) (Or.inr (Or.inl ⟨hw, x.2⟩))⟩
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
    · change Module.finrank F x.val.1 + x.val.2.ncard = 4 at hw
      let i : Fin 5 := ⟨Module.finrank F x.val.1, by omega⟩
      let b : Old F K i (4-i.val) := ⟨⟨x.val, rfl, by dsimp [i]; omega⟩, hn⟩
      exact ⟨⟨some i, b⟩, Subtype.ext (Subtype.ext rfl)⟩
    · exact ⟨⟨none, c⟩, Subtype.ext (Subtype.ext hc.symm)⟩

theorem hyperplane_flag_count (hd : Module.finrank F K = 4) (rs : List ℕ)
    (hr : ∀ s ∈ rs, s < 4) :
    (Nat.card (Flags (flatRank F K) (4 :: rs) (roof F K)) : ℤ) =
      fourRows (Fintype.card F) rs := by
  classical
  let q := Fintype.card F
  letI (k : Option (Fin 5)) : Finite (Row F K k) := by
    cases k <;> dsimp only [Row] <;> infer_instance
  let e := headEquiv F K p n hq hd
  let a : Option (Fin 5) → ℕ := fun
    | none => productFlags q rs 4 1
    | some i => productFlags q rs i (4-i.val)
  have h := stepCount (rs := rs) e a (by
    intro k b
    have H := prefix_count F K hd rs hr (e ⟨k,b⟩).val
    cases k with
    | none =>
      change Params K at b
      have hU : Module.finrank F (e ⟨none,b⟩).val.val.1 = 4 :=
        (block_dimension F K p n hq b).trans hd
      have hA : (e ⟨none,b⟩).val.val.2.ncard = 1 := Set.ncard_singleton b.1
      exact H.trans (congrArg₂ (productFlags q rs) hU hA)
    | some i =>
      have hU : Module.finrank F (e ⟨some i,b⟩).val.val.1 = i.val := b.val.2.1
      have hA : (e ⟨some i,b⟩).val.val.2.ncard = 4-i.val := b.val.2.2
      exact H.trans (congrArg₂ (productFlags q rs) hU hA))
  have hZ : (Nat.card (Flags (flatRank F K) (4 :: rs) (roof F K)) : ℤ) =
      ∑ k : Option (Fin 5), (Nat.card (Row F K k) : ℤ) * (a k : ℤ) := by
    simpa only [Nat.cast_sum, Nat.cast_mul] using congrArg (fun z : ℕ => (z : ℤ)) h
  have hn : (Nat.card (Row F K none) : ℤ) = (q : ℤ)^16 := by
    exact_mod_cast params_card F K hd
  have hs (i : Fin 5) : (Nat.card (Row F K (some i)) : ℤ) =
      (gaussian q 8 i : ℤ) * ((q ^ 4).choose (4-i.val) : ℤ) -
        (q : ℤ)^16 * ((gaussian q 4 i : ℤ) * (Nat.choose 1 (4-i.val) : ℤ)) :=
    old_count F K p n hq hd i.val (4-i.val) (by have := i.isLt; omega)
  have E := expand_rows (q^4) ((q : ℤ)^16)
    (fun i => (gaussian q 8 i : ℤ)) (fun i => (gaussian q 4 i : ℤ))
    (fun d t => (productFlags q rs d t : ℤ))
    (by simp [gaussian]) (by simp [gaussian])
  rw [hZ]
  simp only [Fintype.sum_option, hn, hs, a, fourRows, binom_eq]
  first | exact E | exact (add_comm _ _).trans E

end Hyperplanes

def Proper : ℕ → List ℕ → Prop
  | _, [] => True
  | n, i :: s => 0 < i ∧ i < n ∧ Proper i s

private theorem proper_bound {s : List ℕ} {n : ℕ} (h : Proper n s) :
    ∀ i ∈ s, i < n := by
  induction s generalizing n with
  | nil => simp
  | cons j s ih =>
    obtain ⟨_, hj, hs⟩ := h
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact hj
    · exact (ih hs i hi).trans hj

theorem counts_in_quartic (F K : Type*) [Field F] [Fintype F] [Field K] [Algebra F K]
    [Fintype K] [FiniteDimensional F K] (p n : ℕ) [Fact p.Prime] [CharP K p]
    (hq : Fintype.card F = p^n) (hd : Module.finrank F K = 4)
    (rs : List ℕ) (hr : Proper 5 rs) :
    (Nat.card (Flags (flatRank F K) rs (roof F K)) : ℤ) = flagCount (Fintype.card F) rs := by
  cases rs with
  | nil => simp [Flags, flagCount]
  | cons s rs =>
    obtain ⟨_, hs, ht⟩ := hr
    by_cases h4 : s = 4
    · subst s
      exact hyperplane_flag_count F K p n hq hd rs (proper_bound ht)
    · have hb : ∀ i ∈ s :: rs, i < 4 := by
        intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · omega
        · have := proper_bound ht i hi
          omega
      rw [flagCount, if_neg h4]
      exact_mod_cast low_flag_count F K hd (s :: rs) hb

/- Realize F_{p^n} and F_{p^{4n}} in one algebraic closure, so the
prime-power theorem has no field-existence or extension hypotheses. -/

abbrev Omega (p : ℕ) [Fact p.Prime] := AlgebraicClosure (ZMod p)

private def iterateF (p : ℕ) [Fact p.Prime] : ℕ → Omega p →+* Omega p
  | 0 => RingHom.id _
  | e+1 => (frobenius (Omega p) p).comp (iterateF p e)

private theorem iterateF_apply (p : ℕ) [Fact p.Prime] (e : ℕ) (x : Omega p) :
    iterateF p e x = x^(p^e) := by
  induction e with
  | zero => simp [iterateF]
  | succ e ih =>
    change (iterateF p e x)^p = _
    rw [ih, pow_succ p e, pow_mul]

private def fixedSubfield {C : Type*} [Field C] (f : C →+* C) : Subfield C where
  carrier := {x | f x = x}
  zero_mem' := f.map_zero
  one_mem' := f.map_one
  add_mem' := by
    intro x y hx hy
    exact (f.map_add x y).trans (congrArg₂ (· + ·) hx hy)
  mul_mem' := by
    intro x y hx hy
    exact (f.map_mul x y).trans (congrArg₂ (· * ·) hx hy)
  neg_mem' := by
    intro x hx
    exact (map_neg f x).trans (congrArg (fun y : C => -y) hx)
  inv_mem' := by
    intro x hx
    exact (map_inv₀ f x).trans (congrArg (fun y : C => y⁻¹) hx)

def fieldAt (p e : ℕ) [Fact p.Prime] : Subfield (Omega p) :=
  fixedSubfield (iterateF p e)

private theorem mem_fieldAt {p e : ℕ} [Fact p.Prime] {x : Omega p} :
    x ∈ fieldAt p e ↔ x^(p^e) = x := by
  change iterateF p e x = x ↔ _
  rw [iterateF_apply]

private def rootPoly (p e : ℕ) [Fact p.Prime] : Polynomial (Omega p) :=
  Polynomial.X^(p^e) - Polynomial.X

private theorem rootDegree (p e : ℕ) [Fact p.Prime] [NeZero e] :
    (rootPoly p e).natDegree = p^e := by
  let Q : Polynomial (Omega p) := Polynomial.X^(p^e)
  have h : 1 < p^e := by
    simpa only [pow_zero] using (pow_right_strictMono₀ (Fact.out : Nat.Prime p).one_lt)
      (Nat.pos_of_ne_zero (NeZero.ne e))
  have hlt : (Polynomial.X : Polynomial (Omega p)).natDegree < Q.natDegree := by
    simpa [Q] using h
  calc
    _ = Q.natDegree := by
      change (Q - Polynomial.X).natDegree = Q.natDegree
      exact Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt
    _ = _ := by simp [Q]

private def fixedRoots (p e : ℕ) [Fact p.Prime] [NeZero e] :
    ↥(fieldAt p e) ≃ ↥(rootPoly p e).roots.toFinset := by
  classical
  have hf : rootPoly p e ≠ 0 := by
    intro he
    have hd := rootDegree p e
    rw [he, Polynomial.natDegree_zero] at hd
    exact (pow_ne_zero e (Fact.out : Nat.Prime p).ne_zero) hd.symm
  have hm (x : Omega p) : x ∈ (rootPoly p e).roots.toFinset ↔ x ∈ fieldAt p e := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf, mem_fieldAt]
    change (rootPoly p e).eval x = 0 ↔ _
    simp [rootPoly, sub_eq_zero]
  exact
    { toFun := fun z => ⟨z.val, (hm _).mpr z.2⟩
      invFun := fun z => ⟨z.val, (hm _).mp z.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }

instance fieldFintype (p e : ℕ) [Fact p.Prime] [NeZero e] : Fintype (fieldAt p e) :=
  Fintype.ofEquiv _ (fixedRoots p e).symm

theorem fieldAt_card (p e : ℕ) [Fact p.Prime] [NeZero e] :
    Fintype.card (fieldAt p e) = p^e := by
  classical
  let f := rootPoly p e
  have hp0 : (p : Omega p) = 0 := CharP.cast_eq_zero _ p
  have hn : ((p^e : ℕ) : Omega p) = 0 := by simp [hp0, NeZero.ne e]
  have deriv : f.derivative = -1 := by
    simp [f, rootPoly, Polynomial.derivative_X_pow, hn]
  have sep : f.Separable := by
    change IsCoprime f f.derivative
    rw [deriv]
    exact ⟨0, -1, by ring⟩
  have nd : f.roots.Nodup := Polynomial.nodup_roots sep
  have hc : f.roots.card = f.natDegree :=
    (IsAlgClosed.splits f).natDegree_eq_card_roots.symm
  calc
    _ = Fintype.card ↥f.roots.toFinset := Fintype.card_congr (fixedRoots p e)
    _ = f.roots.toFinset.card := Fintype.card_coe _
    _ = f.roots.card := Multiset.toFinset_card_of_nodup nd
    _ = _ := hc.trans (rootDegree p e)

private def baseEmbedding (p n : ℕ) [Fact p.Prime] :
    fieldAt p n →+* fieldAt p (n*4) where
  toFun z := ⟨z.val, mem_fieldAt.mpr (by
    have hz := mem_fieldAt.mp z.2
    have H (k : ℕ) : z.val ^ ((p^n)^k) = z.val := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ (p^n) k, pow_mul, ih, hz]
    rw [pow_mul p n 4]
    exact H 4)⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

instance quarticAlgebra (p n : ℕ) [Fact p.Prime] :
    Algebra (fieldAt p n) (fieldAt p (n*4)) := (baseEmbedding p n).toAlgebra

end FamilyFlags

open FamilyFlags

/-- The input lists ranks in increasing order. `Proper 5 ascending.reverse`
allows exactly the subsequences of `[1,2,3,4]`, including `[]`. -/
theorem family_flag_counts (p n : ℕ) [Fact p.Prime] [NeZero n]
    (ascending : List ℕ) (hr : Proper 5 ascending.reverse) :
    (Nat.card (Flags (flatRank (fieldAt p n) (fieldAt p (n*4)))
      ascending.reverse (roof (fieldAt p n) (fieldAt p (n*4)))) : ℤ) =
        flagCount (p^n) ascending.reverse := by
  let F := ↥(fieldAt p n)
  let K := ↥(fieldAt p (n*4))
  letI : FiniteDimensional F K := by infer_instance
  have hF : Fintype.card F = p^n := fieldAt_card p n
  have hK : Fintype.card K = (p^n)^4 := (fieldAt_card p (n*4)).trans (pow_mul p n 4)
  have hd : Module.finrank F K = 4 := by
    apply (pow_right_strictMono₀ (Fintype.one_lt_card : 1 < Fintype.card F)).injective
    calc
      _ = Fintype.card K := (Module.card_eq_pow_finrank :
        Fintype.card K = Fintype.card F ^ Module.finrank F K).symm
      _ = _ := by rw [hF, hK]
  simpa only [hF] using counts_in_quartic F K p n hF hd ascending.reverse hr

#print axioms FamilyFlags.subspaces_below_count
#print axioms FamilyFlags.below_count
#print axioms FamilyFlags.common_block_weight
#print axioms FamilyFlags.rank_four_iff
#print axioms FamilyFlags.prefix_count
#print axioms FamilyFlags.low_flag_count
#print axioms FamilyFlags.hyperplane_flag_count
#print axioms FamilyFlags.counts_in_quartic
#print axioms FamilyFlags.fieldAt_card
#print axioms family_flag_counts
```

`family_flag_counts` identifies all 16 proper-rank flag counts of the stage-3 family with the stage-1 formulas for every prime power \(q=p^n\), including the six hyperplane contributions when rank four is selected.

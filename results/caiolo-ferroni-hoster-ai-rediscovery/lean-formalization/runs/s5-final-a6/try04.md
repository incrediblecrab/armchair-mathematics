```lean
import Mathlib

noncomputable section

open scoped BigOperators
open Module

namespace Chow17

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

abbrev Layer {P : Type*} [Preorder P] (r : P → ℕ) (z : P) (i : ℕ) :=
  {x : P // x ≤ z ∧ r x = i}

private noncomputable instance layerFintype {P : Type*} [Preorder P] [Finite P]
    (r : P → ℕ) (z : P) (i : ℕ) : Fintype (Layer r z i) :=
  Fintype.ofFinite _

def pick {P A : Type*} [Preorder P] [Finite P] [AddCommMonoid A]
    (r : P → ℕ) (i : ℕ) (f : P → A) (z : P) : A :=
  ∑ x : Layer r z i, f x.val

def flags {P : Type*} [Preorder P] [Finite P] (r : P → ℕ) :
    List ℕ → P → ℕ
  | [] => 1
  | i :: s => pick r i (flags r s)

def ie {A : Type*} [Sub A] : List ℕ → (List ℕ → A) → A
  | [], f => f []
  | i :: s, f => ie s (fun t => f (i :: t)) - ie s f

structure Gamma where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq

def gamma (f : List ℕ → ℤ) : Gamma :=
  ⟨ie [4,3,2,1] f, ie [4,3,2] f + ie [4,3,1] f + ie [4,2,1] f,
    ie [4,2] f⟩

def Gamma.disc (g : Gamma) : ℤ := g.b ^ 2 - 4 * g.a * g.c

abbrev Pol := Polynomial ℤ
local notation "X₀" => (Polynomial.X : Pol)

def Gamma.expand (g : Gamma) : Pol :=
  Polynomial.C g.a * (1 + X₀)^4 +
  Polynomial.C g.b * X₀ * (1 + X₀)^2 + Polynomial.C g.c * X₀^2

/- The two registers implement the stage-2 incidence inverse.
The definition of `dualChow` does not use the flag expansion. -/
section Polynomial

variable {P : Type*} [PartialOrder P] [Finite P] [BoundedOrder P]

abbrev Vals (P : Type*) := P → Pol

private def L (r : P → ℕ) (i : ℕ) : Vals P →ₗ[Pol] Vals P where
  toFun := pick r i
  map_add' f g := by funext z; simp [pick, Finset.sum_add_distrib]
  map_smul' c f := by
    funext z
    change (∑ x : Layer r z i, c * f x.val) = c * ∑ x : Layer r z i, f x.val
    rw [Finset.mul_sum]

private def seed (z : P) : Pol := by classical exact if z = ⊥ then 1 else 0

private def input : ℕ → Vals P
  | 0 => seed
  | _ + 1 => 0

private def advance (r : P → ℕ) (i : ℕ) (s : Vals P × Vals P) (y : Vals P) :
    Vals P × Vals P :=
  let v := s.1 + L r i (y - s.1)
  ((-X₀) • v, v - s.2)

private def write (r : P → ℕ) (b : ℕ → Vals P) : ℕ → Vals P × Vals P
  | 0 => (0,0)
  | i + 1 =>
    let s := write r b i
    advance r i s (b i + s.2)

def dualChow (r : P → ℕ) : Pol :=
  input (P := P) (r ⊤) ⊤ + (write r (input (P := P)) (r ⊤)).2 ⊤

private theorem ie_map {A B : Type*} [Sub A] [Sub B] (g : A → B)
    (hg : ∀ a b, g (a - b) = g a - g b) (s : List ℕ) (f : List ℕ → A) :
    g (ie s f) = ie s (fun t => g (f t)) := by
  induction s generalizing f with
  | nil => rfl
  | cons i s ih => simp only [ie, hg, ih]

private def word (r : P → ℕ) (s : List ℕ) (z : P) : Pol :=
  Polynomial.C (flags r s z : ℤ)

private theorem word_cons (r : P → ℕ) (i : ℕ) (s : List ℕ) :
    word r (i :: s) = L r i (word r s) := by
  funext z
  change Polynomial.C ((∑ x : Layer r z i, flags r s x.val : ℕ) : ℤ) =
    ∑ x : Layer r z i, Polynomial.C (flags r s x.val : ℤ)
  rw [Nat.cast_sum, map_sum]

private def B (r : P → ℕ) (s : List ℕ) : Vals P := ie s (word r)

private def mark (r : P → ℕ) (i : ℕ) : Vals P →ₗ[Pol] Vals P :=
  L r i - LinearMap.id

private theorem mark_B (r : P → ℕ) (i : ℕ) (s : List ℕ) :
    mark r i (B r s) = B r (i :: s) := by
  change L r i (ie s (word r)) - ie s (word r) =
    ie s (fun t => word r (i :: t)) - ie s (word r)
  rw [ie_map (L r i) (fun a b => map_sub _ a b)]
  simp only [word_cons]

private theorem B_at (r : P → ℕ) (s : List ℕ) (z : P) :
    B r s z = Polynomial.C (ie s (fun t => (flags r t z : ℤ))) := by
  have e := ie_map (fun f : Vals P => f z) (fun _ _ => rfl) s (word r)
  have c := ie_map (fun a : ℤ => (Polynomial.C a : Pol))
    (fun a b => map_sub _ a b) s (fun t => (flags r t z : ℤ))
  exact e.trans c.symm

private theorem initial_layer (r : P → ℕ) (h : r ⊥ = 0) :
    L r 0 seed = B r [] := by
  classical
  funext z
  let b : Layer r z 0 := ⟨⊥, bot_le, h⟩
  change (∑ x : Layer r z 0, seed x.val) = Polynomial.C (1 : ℤ)
  rw [Finset.sum_eq_single b]
  · simp [seed, b]
  · intro x _ hx
    have hn : x.val ≠ ⊥ := fun he => hx (Subtype.ext he)
    simp [seed, hn]
  · simp

private def pair (r : P → ℕ) : ℕ → Vals P × Vals P
  | 0 => (B r [], 0)
  | n + 1 =>
    let s := pair r n
    (mark r (n+1) ((1 + X₀) • s.1 + X₀ • s.2), s.1)

private theorem registers (r : P → ℕ) (h : r ⊥ = 0) (n : ℕ) :
    write r input (n+1) =
      ((-X₀) • ((pair r n).1 + (pair r n).2), (pair r n).1) := by
  induction n with
  | zero => simp [write, input, advance, pair, initial_layer r h]
  | succ n ih =>
    let p := (pair r n).1
    let q := (pair r n).2
    let v := (1 + X₀) • p + X₀ • q
    have hv : p - (-X₀) • (p + q) = v := by
      funext t
      change p t - (-X₀) * (p t + q t) = (1 + X₀) * p t + X₀ * q t
      ring
    rw [write, ih]
    change advance r (n+1) ((-X₀) • (p+q), p) (0+p) =
      ((-X₀) • (mark r (n+1) v + p), mark r (n+1) v)
    simp only [advance, zero_add, hv]
    change ((-X₀) • ((-X₀) • (p+q) + L r (n+1) v),
        (-X₀) • (p+q) + L r (n+1) v - p) =
      ((-X₀) • ((L r (n+1) v - v) + p), L r (n+1) v - v)
    rw [← hv]
    apply Prod.ext
    · apply congrArg (fun u : Vals P => (-X₀) • u)
      abel
    · abel

theorem rankFive (r : P → ℕ) (hb : r ⊥ = 0) (ht : r ⊤ = 5) :
    dualChow r = (gamma (fun s => (flags r s ⊤ : ℤ))).expand := by
  unfold dualChow
  rw [ht, registers r hb 4]
  simp only [input, Pi.zero_apply, zero_add, pair, smul_zero, add_zero,
    map_add, map_smul, mark_B, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    B_at, Gamma.expand, gamma] <;> ring

end Polynomial

private instance finiteSubs {F W : Type*} [Field F] [AddCommGroup W]
    [Module F W] [Finite W] : Finite (Submodule F W) :=
  Finite.of_injective (fun U : Submodule F W => (U : Set W)) SetLike.coe_injective

private theorem uniform_card {I : Type*} [Finite I] (D : I → Type*)
    [∀ i, Finite (D i)] (a : ℕ) (h : ∀ i, Nat.card (D i) = a) :
    Nat.card (Σ i, D i) = Nat.card I * a := by
  classical
  letI : Fintype I := Fintype.ofFinite _
  letI (i : I) : Fintype (D i) := Fintype.ofFinite _
  simp only [Nat.card_eq_fintype_card] at h ⊢
  simp [Fintype.card_sigma, h]

private theorem complement_count {I : Type*} [Finite I] (p : I → Prop) :
    Nat.card {i // ¬ p i} = Nat.card I - Nat.card {i // p i} := by
  classical
  let e : ({i // p i} ⊕ {i // ¬ p i}) ≃ I :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun i => if h : p i then .inl ⟨i,h⟩ else .inr ⟨i,h⟩
      left_inv := by rintro (⟨i,h⟩ | ⟨i,h⟩) <;> simp [h]
      right_inv := by intro i; by_cases h : p i <;> simp [h] }
  have he := Nat.card_congr e
  rw [Nat.card_sum] at he
  omega

def draws (q d : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, r => (q^d - q^r) * draws q d k (r+1)

def gauss (q d k : ℕ) := draws q d k 0 / draws q k k 0

private theorem draws_pos {q : ℕ} (hq : 1 < q) (d k r : ℕ) (h : r+k ≤ d) :
    0 < draws q d k r := by
  induction k generalizing r with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    exact Nat.mul_pos
      (Nat.sub_pos_of_lt ((pow_right_strictMono₀ hq) (show r < d by omega)))
      (ih (r+1) (by omega))

section Subspaces

universe u

variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W]

abbrev SubBelow (H : Submodule F W) (k : ℕ) :=
  {U : Submodule F W // U ≤ H ∧ Module.finrank F U = k}

private def grow (U : Submodule F W) (v : W) := U ⊔ Submodule.span F {v}

private theorem grow_le {U H : Submodule F W} (h : U ≤ H) {v : W} (hv : v ∈ H) :
    grow U v ≤ H := by
  refine sup_le h (Submodule.span_le.mpr ?_)
  intro x hx
  exact (show x = v from hx).symm ▸ hv

private theorem grow_dim [FiniteDimensional F W] {U : Submodule F W} {v : W}
    (hv : v ∉ U) : Module.finrank F (grow U v) = Module.finrank F U + 1 := by
  classical
  let T : Submodule F W := Submodule.span F {v}
  have hv0 : v ≠ 0 := fun h => hv (h ▸ U.zero_mem)
  have hT : Module.finrank F T = 1 := by
    change Module.finrank F ↥(Submodule.span F ({v} : Set W)) = 1
    exact finrank_span_singleton hv0
  have hI : U ⊓ T = ⊥ := by
    refine le_antisymm ?_ bot_le
    intro x hx
    have hu : x ∈ U := hx.1
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
      (show x ∈ Submodule.span F ({v} : Set W) from hx.2)
    have he : a • v = x := ha
    by_cases h : a = 0
    · have hx0 : x = 0 := by simpa only [h, zero_smul] using he.symm
      exact hx0.symm ▸ (⊥ : Submodule F W).zero_mem
    · rw [← he] at hu
      exact (hv (by simpa [smul_smul, h] using U.smul_mem a⁻¹ hu)).elim
  have hd := Submodule.finrank_sup_add_finrank_inf_eq U T
  rw [hI, hT] at hd
  change Module.finrank F ↥(U ⊔ T : Submodule F W) = Module.finrank F U + 1
  simpa only [finrank_bot, Nat.add_zero] using hd

private def Tuples (W : Type u) : ℕ → Type u
  | 0 => PUnit
  | k+1 => W × Tuples W k

private instance [Finite W] (k : ℕ) : Finite (Tuples W k) := by
  induction k with
  | zero => change Finite PUnit; infer_instance
  | succ k ih =>
    letI : Finite (Tuples W k) := ih
    change Finite (W × Tuples W k)
    infer_instance

private def finish : (k : ℕ) → Submodule F W → Tuples W k → Submodule F W
  | 0, U, _ => U
  | k+1, U, l => finish k (grow U l.1) l.2

private def good : (k : ℕ) → Submodule F W → Tuples W k → Prop
  | 0, _, _ => True
  | k+1, U, l => l.1 ∉ U ∧ good k (grow U l.1) l.2

private theorem le_finish : ∀ (k : ℕ) (U : Submodule F W) (l : Tuples W k),
    U ≤ finish k U l
  | 0, _, _ => le_rfl
  | k+1, U, l =>
    (show U ≤ grow U l.1 from le_sup_left).trans (le_finish k _ l.2)

private theorem finish_dim [FiniteDimensional F W] :
    ∀ (k : ℕ) (U : Submodule F W) (l : Tuples W k), good k U l →
      Module.finrank F (finish k U l) = Module.finrank F U + k
  | 0, U, _, _ => (Nat.add_zero _).symm
  | k+1, U, l, h => by
    change Module.finrank F (finish k (grow U l.1) l.2) = _
    rw [finish_dim k _ _ h.2, grow_dim h.1]
    omega

private abbrev Words (k : ℕ) (U H : Submodule F W) :=
  {l : Tuples W k // good k U l ∧ finish k U l ≤ H}

private def wordCons (k : ℕ) (U H : Submodule F W) :
    (Σ v : {v : W // v ∈ H ∧ v ∉ U}, Words k (grow U v.val) H) ≃ Words (k+1) U H where
  toFun w := ⟨(w.1.val,w.2.val), ⟨w.1.2.2,w.2.2.1⟩, w.2.2.2⟩
  invFun w := by
    have hv : w.val.1 ∈ grow U w.val.1 :=
      (show Submodule.span F {w.val.1} ≤ grow U w.val.1 from le_sup_right)
        (Submodule.subset_span (by simp))
    have hle : grow U w.val.1 ≤ H := (le_finish k _ w.val.2).trans w.2.2
    exact ⟨⟨w.val.1, hle hv, w.2.1.1⟩, w.val.2, w.2.1.2, w.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype F] [Fintype W] [FiniteDimensional F W]

private theorem vector_choices {U H : Submodule F W} (h : U ≤ H) :
    Nat.card {v : W // v ∈ H ∧ v ∉ U} =
      Fintype.card F ^ Module.finrank F H - Fintype.card F ^ Module.finrank F U := by
  classical
  let p : H → Prop := fun v => v.val ∈ U
  let e : {v : W // v ∈ H ∧ v ∉ U} ≃ {v : H // ¬ p v} :=
    { toFun := fun v => ⟨⟨v.val,v.2.1⟩,v.2.2⟩
      invFun := fun v => ⟨v.val.val,v.val.2,v.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  let eU : {v : H // p v} ≃ U :=
    { toFun := fun v => ⟨v.val.val,v.2⟩
      invFun := fun v => ⟨⟨v.val,h v.2⟩,v.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  have hc (Z : Submodule F W) : Nat.card Z = Fintype.card F ^ Module.finrank F Z := by
    rw [Nat.card_eq_fintype_card]
    exact Module.card_eq_pow_finrank
  rw [Nat.card_congr e, complement_count p, Nat.card_congr eU, hc H, hc U]

private theorem word_card (k : ℕ) (U H : Submodule F W) (h : U ≤ H) :
    Nat.card (Words k U H) =
      draws (Fintype.card F) (Module.finrank F H) k (Module.finrank F U) := by
  induction k generalizing U with
  | zero =>
    let e : Words 0 U H ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨PUnit.unit, trivial, h⟩
        left_inv := by rintro ⟨⟨⟩,_⟩; rfl
        right_inv _ := rfl }
    simpa [draws] using Nat.card_congr e
  | succ k ih =>
    let a := draws (Fintype.card F) (Module.finrank F H) k (Module.finrank F U + 1)
    calc
      _ = Nat.card (Σ v : {v : W // v ∈ H ∧ v ∉ U}, Words k (grow U v.val) H) :=
        (Nat.card_congr (wordCons k U H)).symm
      _ = Nat.card {v : W // v ∈ H ∧ v ∉ U} * a := uniform_card _ _ (by
        intro v
        have hh := ih (grow U v.val) (grow_le h v.2.1)
        rw [grow_dim v.2.2] at hh
        exact hh)
      _ = _ := by simp only [vector_choices h, draws, a]

private def wordPartition (k : ℕ) (H : Submodule F W) :
    (Σ S : SubBelow H k, Words k ⊥ S.val) ≃ Words k ⊥ H where
  toFun w := ⟨w.2.val, w.2.2.1, w.2.2.2.trans w.1.2.1⟩
  invFun w :=
    ⟨⟨finish k (⊥ : Submodule F W) w.val, w.2.2, by
        simpa using finish_dim k (⊥ : Submodule F W) w.val w.2.1⟩,
      ⟨w.val, w.2.1, le_rfl⟩⟩
  left_inv := by
    rintro ⟨⟨S,hSH,hS⟩, ⟨l,hl,he⟩⟩
    have hd : Module.finrank F (finish k (⊥ : Submodule F W) l) = k := by
      simpa using finish_dim k (⊥ : Submodule F W) l hl
    have eqS : finish k (⊥ : Submodule F W) l = S :=
      Submodule.eq_of_le_of_finrank_le he (by omega)
    subst S
    rfl
  right_inv _ := rfl

private theorem subspace_count (H : Submodule F W) (k : ℕ) :
    Nat.card (SubBelow H k) = gauss (Fintype.card F) (Module.finrank F H) k := by
  let q := Fintype.card F
  have hc : Nat.card (SubBelow H k) * draws q k k 0 =
      draws q (Module.finrank F H) k 0 := calc
    _ = Nat.card (Σ S : SubBelow H k, Words k ⊥ S.val) :=
      (uniform_card _ _ (fun S : SubBelow H k => by
        simpa [q, S.2.2] using word_card k (⊥ : Submodule F W) S.val bot_le)).symm
    _ = Nat.card (Words k ⊥ H) := Nat.card_congr (wordPartition k H)
    _ = _ := by simpa [q] using word_card k (⊥ : Submodule F W) H bot_le
  change Nat.card (SubBelow H k) = draws q (Module.finrank F H) k 0 / draws q k k 0
  rw [← hc, Nat.mul_div_cancel _ (draws_pos Fintype.one_lt_card k k 0 (by omega))]

end Subspaces

private def binom (n k : ℕ) := n.descFactorial k / k.factorial

private theorem choose_fast (n k : ℕ) : n.choose k = binom n k :=
  Nat.choose_eq_descFactorial_div_factorial ..

private def members {T : Type*} [Fintype T] (A : Set T) : Finset T := by
  classical exact A.toFinset

@[simp] private theorem mem_members {T : Type*} [Fintype T] {A : Set T} {x : T} :
    x ∈ members A ↔ x ∈ A := by classical simp [members]

@[simp] private theorem coe_members {T : Type*} [Fintype T] (A : Set T) :
    (members A : Set T) = A := Set.ext fun _ => mem_members

private theorem members_card {T : Type*} [Fintype T] (A : Set T) :
    (members A).card = A.ncard := by
  calc
    _ = (↑(members A) : Set T).ncard := (Set.ncard_coe_finset _).symm
    _ = _ := congrArg Set.ncard (coe_members A)

private theorem subset_count {T : Type*} [Fintype T] (A : Set T) (j : ℕ) :
    Nat.card {B : Set T // B ⊆ A ∧ B.ncard = j} = binom A.ncard j := by
  classical
  let S := (members A).powersetCard j
  let e : {B : Set T // B ⊆ A ∧ B.ncard = j} ≃ ↥S :=
    { toFun := fun B => ⟨members B.val, Finset.mem_powersetCard.mpr
        ⟨fun _ h => mem_members.mpr (B.2.1 (mem_members.mp h)),
         (members_card _).trans B.2.2⟩⟩
      invFun := fun b => by
        have hb := Finset.mem_powersetCard.mp (show b.val ∈ (members A).powersetCard j from b.2)
        exact ⟨(b.val : Set T), fun _ h => mem_members.mp (hb.1 h),
          (Set.ncard_coe_finset _).trans hb.2⟩
      left_inv := fun B => Subtype.ext (coe_members B.val)
      right_inv := fun b => Subtype.ext (Finset.ext fun _ => mem_members) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    show S = (members A).powersetCard j from rfl, Finset.card_powersetCard,
    members_card, choose_fast]

private instance prime17 : Fact (Nat.Prime 17) := ⟨by decide⟩

abbrev F := ZMod 17
abbrev K := GaloisField 17 4
abbrev V := K × K
abbrev Box := Submodule F V × Set K
abbrev Params := K × K × K × K

private instance : Fintype K := Fintype.ofFinite _

private theorem cardF : Fintype.card F = 17 := ZMod.card _
private theorem dimK : Module.finrank F K = 4 := by
  apply GaloisField.finrank <;> decide

private theorem cardK : Fintype.card K = 17 ^ 4 := by
  simpa only [cardF, dimK] using (Module.card_eq_pow_finrank :
    Fintype.card K = Fintype.card F ^ Module.finrank F K)

private theorem params_card : Nat.card Params = 17 ^ 16 := by
  simp only [Params, Nat.card_eq_fintype_card, Fintype.card_prod, cardK]
  decide

def wt (x : Box) := Module.finrank F x.1 + x.2.ncard

private theorem wt_strict : StrictMono wt := by
  intro x y h
  have hu : x.1 ≤ y.1 := h.le.1
  have hs : x.2 ≤ y.2 := h.le.2
  have hd := Submodule.finrank_mono hu
  have hc := Set.ncard_le_ncard hs
  by_cases he : x.1 = y.1
  · have hn : x.2 ≠ y.2 := fun e => h.ne (Prod.ext he e)
    have hlt := Set.ncard_lt_ncard (lt_of_le_of_ne hs hn) (Set.toFinite _)
    unfold wt
    omega
  · have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hu he)
    unfold wt
    omega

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

def block (c : Params) : Box := ((graph c).range, {c.1})

private def poly (c : Params) : Polynomial K :=
  Polynomial.monomial 1 c.2.1 + Polynomial.monomial 17 c.2.2.1 +
    Polynomial.monomial 289 c.2.2.2 + Polynomial.monomial 4913 c.1

private theorem graph_apply (c : Params) (x : K) :
    graph c x = (x, (poly c).eval x) := by
  change (x, c.2.1*x + c.2.2.1*x^(17^1 : ℕ) +
    c.2.2.2*x^(17^2 : ℕ) + c.1*x^(17^3 : ℕ)) = _
  simp [poly, Polynomial.eval_monomial]

private theorem value_of_mem (c : Params) {z : V} (hz : z ∈ (block c).1) :
    z.2 = (poly c).eval z.1 := by
  obtain ⟨x, hx⟩ := hz
  rw [graph_apply] at hx
  rw [← hx]

private theorem block_dim (c : Params) : Module.finrank F (block c).1 = 4 := by
  have hi : Function.Injective (graph c) := fun _ _ he => congrArg Prod.fst he
  exact (LinearEquiv.ofInjective _ hi).finrank_eq.symm.trans dimK

private theorem block_weight (c : Params) : wt (block c) = 5 := by
  change Module.finrank F (block c).1 + ({c.1} : Set K).ncard = 5
  rw [block_dim, Set.ncard_singleton]

private theorem poly_injective : Function.Injective poly := by
  intro c d h
  have get (i : ℕ) := congrArg (fun f : Polynomial K => f.coeff i) h
  have ha := get 4913
  have hu := get 1
  have hv := get 17
  have hw := get 289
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
  let f := poly c - poly d
  have hf : f ≠ 0 := sub_ne_zero.mpr (fun h => hne (poly_injective h))
  let p : x.1 → K := fun z => z.val.1
  have yc (z : x.1) : z.val.2 = (poly c).eval (p z) := value_of_mem c (hc.1 z.2)
  have yd (z : x.1) : z.val.2 = (poly d).eval (p z) := value_of_mem d (hd.1 z.2)
  have hp : Function.Injective p := by
    intro z w he
    exact Subtype.ext (Prod.ext he (by rw [yc z, yc w, he]))
  let S := Finset.univ.image p
  have hS : S.card = 17 ^ Module.finrank F x.1 := by
    change (Finset.univ.image p).card = _
    rw [Finset.card_image_of_injective _ hp, Finset.card_univ]
    simpa only [cardF] using
      (Module.card_eq_pow_finrank : Fintype.card x.1 = Fintype.card F ^ Module.finrank F x.1)
  have hs : S ⊆ f.roots.toFinset := by
    intro t ht
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp ht
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hf).mpr
    exact (Polynomial.eval_sub ..).trans (sub_eq_zero.mpr ((yc z).symm.trans (yd z)))
  have hb := (Finset.card_le_card hs).trans
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' f))
  rw [hS] at hb
  have dim (k : ℕ) (h : f.natDegree ≤ 17^k) : Module.finrank F x.1 ≤ k := by
    by_contra! hh
    exact (not_lt_of_ge (hb.trans h)) (Nat.pow_lt_pow_right (by decide : 1 < 17) hh)
  change Module.finrank F x.1 + x.2.ncard ≤ 3
  by_cases ha : c.1 = d.1
  · have h2 := dim 2 (diff_degree (D := 289) le_rfl (Or.inr ha))
    have h1 := Set.ncard_le_ncard (show x.2 ⊆ {c.1} from hc.2)
    rw [Set.ncard_singleton] at h1
    omega
  · have h3 := dim 3 (diff_degree (D := 4913) (by decide) (Or.inl le_rfl))
    have he : x.2 = ∅ := by
      ext t
      constructor
      · intro ht
        exact (ha ((show t = c.1 from hc.2 ht).symm.trans
          (show t = d.1 from hd.2 ht))).elim
      · exact fun ht => False.elim ht
    simpa [he] using h3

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

private def close (x : Box) : Flat :=
  ⟨hull x, le_antisymm
    (le_sInf fun _ hz => hull_le hz.1 (hull_le hz.1 hz.2)) (le_hull _)⟩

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
  change Module.finrank F (⊥ : Submodule F V) + (∅ : Set K).ncard = 0
  simp

private theorem bot_val : (⊥ : Flat).val = ⊥ := by
  let b := lowFlat (⊥ : Box) (by rw [bot_weight]; decide)
  exact bot_unique (show (⊥ : Flat) ≤ b from bot_le)

private theorem top_dim : Module.finrank F (⊤ : Box).1 = 8 := by
  change Module.finrank F (⊤ : Submodule F (K × K)) = 8
  simp [Module.finrank_prod, dimK]

private theorem top_aux : (⊤ : Box).2.ncard = 17^4 := by
  change (Set.univ : Set K).ncard = _
  simpa [Nat.card_eq_fintype_card] using cardK

private theorem top_large : 5 < wt (⊤ : Box) := by
  rw [wt, top_dim, top_aux]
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

private theorem grouped {P I : Type*} [Preorder P] [Finite P] [Fintype I]
    {r : P → ℕ} {z : P} {s : ℕ} {rs : List ℕ}
    {D : I → Type*} [∀ i, Finite (D i)]
    (e : (Σ i, D i) ≃ Layer r z s) (a : I → ℕ)
    (ha : ∀ i (b : D i), flags r rs (e ⟨i,b⟩).val = a i) :
    flags r (s :: rs) z = ∑ i, Nat.card (D i) * a i := by
  classical
  letI (i : I) : Fintype (D i) := Fintype.ofFinite _
  change (∑ x : Layer r z s, flags r rs x.val) = _
  calc
    _ = ∑ x : Σ i, D i, flags r rs (e x).val :=
      (e.sum_comp (fun l : Layer r z s => flags r rs l.val)).symm
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro i _
      calc
        _ = ∑ _b : D i, a i := Finset.sum_congr rfl fun b _ => ha i b
        _ = _ := by simp [Nat.card_eq_fintype_card]

def ways : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 1
  | s :: rs, d, t =>
    ∑ i : Fin (s+1), gauss 17 d i.val * binom t (s-i.val) * ways rs i.val (s-i.val)

abbrev Cell (i j : ℕ) := {x : Box // Module.finrank F x.1 = i ∧ x.2.ncard = j}
abbrev Below (z : Box) (i j : ℕ) := {x : Cell i j // x.val ≤ z}

private theorem below_count (z : Box) (i j : ℕ) :
    Nat.card (Below z i j) = gauss 17 (Module.finrank F z.1) i * binom z.2.ncard j := by
  let e : Below z i j ≃ SubBelow z.1 i × {A : Set K // A ⊆ z.2 ∧ A.ncard = j} :=
    { toFun := fun x => (⟨x.val.val.1, x.2.1, x.val.2.1⟩, ⟨x.val.val.2, x.2.2, x.val.2.2⟩)
      invFun := fun ⟨U,A⟩ => ⟨⟨(U.val,A.val), U.2.2, A.2.2⟩, U.2.1, A.2.1⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [Nat.card_congr e, Nat.card_prod, subspace_count, subset_count, cardF]

private def lowLayer {s : ℕ} (hs : s < 4) (z : Flat) :
    (Σ i : Fin (s+1), Below z.val i (s-i.val)) ≃ Layer rank z s where
  toFun b :=
    let x := b.2.val.val
    have hw : wt x = s := by
      change Module.finrank F b.2.val.val.1 + b.2.val.val.2.ncard = s
      rw [b.2.val.2.1, b.2.val.2.2]
      have := b.1.isLt
      omega
    let y := lowFlat x (hw.trans_lt hs)
    ⟨y, b.2.2, (rank_low hs y).mpr hw⟩
  invFun l := by
    let x := l.val.val
    have hw : Module.finrank F x.1 + x.2.ncard = s := (rank_low hs l.val).mp l.2.2
    exact ⟨⟨Module.finrank F x.1, by omega⟩, ⟨x,rfl,by dsimp only; omega⟩, l.2.1⟩
  left_inv := by
    rintro ⟨⟨i,hi⟩, ⟨x,hU,hA⟩, hle⟩
    change Module.finrank F x.1 = i at hU
    subst i
    rfl
  right_inv _ := rfl

private theorem prefix_count (rs : List ℕ) (hr : ∀ i ∈ rs, i < 4) (z : Flat) :
    flags rank rs z = ways rs (Module.finrank F z.val.1) z.val.2.ncard := by
  induction rs generalizing z with
  | nil => rfl
  | cons s rs ih =>
    have hs := hr s (by simp)
    have ht : ∀ t ∈ rs, t < 4 := fun t h => hr t (List.mem_cons_of_mem _ h)
    let e := lowLayer hs z
    calc
      _ = ∑ i : Fin (s+1), Nat.card (Below z.val i (s-i.val)) * ways rs i (s-i.val) := by
        apply grouped e
        intro i b
        have hU : Module.finrank F (e ⟨i,b⟩).val.val.1 = i.val := b.val.2.1
        have hA : (e ⟨i,b⟩).val.val.2.ncard = s-i.val := b.val.2.2
        exact (ih ht _).trans (congrArg₂ (ways rs) hU hA)
      _ = _ := by simp only [ways, below_count]

theorem low_flag_count (rs : List ℕ) (hr : ∀ i ∈ rs, i < 4) :
    flags rank rs ⊤ = ways rs 8 (17^4) := by
  rw [prefix_count rs hr, top_val, top_dim, top_aux]

private def capturedEquiv (i j : ℕ) (hij : i+j = 4) :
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

private abbrev Old (i j : ℕ) := {x : Cell i j // ¬ ∃ c, x.val ≤ block c}

private def oldWays (i j : ℕ) :=
  gauss 17 8 i * binom (17^4) j - 17^16 * (gauss 17 4 i * binom 1 j)

private theorem old_count (i j : ℕ) (hij : i+j = 4) :
    Nat.card (Old i j) = oldWays i j := by
  let e : Cell i j ≃ Below (⊤ : Box) i j :=
    { toFun := fun x => ⟨x,le_top⟩
      invFun := Subtype.val
      left_inv _ := rfl
      right_inv _ := rfl }
  have h := (Nat.card_congr e).trans (below_count (⊤ : Box) i j)
  rw [top_dim, top_aux] at h
  have bad : Nat.card {x : Cell i j // ∃ c, x.val ≤ block c} =
      17^16 * (gauss 17 4 i * binom 1 j) := by
    rw [← Nat.card_congr (capturedEquiv i j hij), ← params_card]
    apply uniform_card
    intro c
    rw [below_count, block_dim]
    change _ * binom ({c.1} : Set K).ncard j = _
    rw [Set.ncard_singleton]
  exact (complement_count (fun x : Cell i j => ∃ c, x.val ≤ block c)).trans
    (by rw [h,bad] <;> rfl)

private abbrev Row : Option (Fin 5) → Type
  | none => Params
  | some i => Old i (4-i.val)

private def headMap : (Σ k, Row k) → Layer rank ⊤ 4
  | ⟨none,c⟩ => ⟨blockFlat c, le_top, rank_block c⟩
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
    · change Module.finrank F x.val.1 + x.val.2.ncard = 4 at hw
      let i : Fin 5 := ⟨Module.finrank F x.val.1, by omega⟩
      let b : Old i (4-i.val) := ⟨⟨x.val,rfl,by dsimp [i]; omega⟩,hn⟩
      exact ⟨⟨some i,b⟩,Subtype.ext (Subtype.ext rfl)⟩
    · exact ⟨⟨none,c⟩,Subtype.ext (Subtype.ext hc.symm)⟩

private def highWays (rs : List ℕ) :=
  17^16 * ways rs 4 1 + ∑ i : Fin 5, oldWays i (4-i.val) * ways rs i (4-i.val)

theorem hyperplane_flag_count (rs : List ℕ) (hr : ∀ i ∈ rs, i < 4) :
    flags rank (4 :: rs) ⊤ = highWays rs := by
  classical
  letI (k : Option (Fin 5)) : Finite (Row k) := by
    cases k <;> dsimp only [Row] <;> infer_instance
  let a : Option (Fin 5) → ℕ := fun
    | none => ways rs 4 1
    | some i => ways rs i (4-i.val)
  have h := grouped (rs := rs) headEquiv a (by
    intro k b
    have H := prefix_count rs hr (headEquiv ⟨k,b⟩).val
    cases k with
    | none =>
      change Params at b
      have hU : Module.finrank F (headEquiv ⟨none,b⟩).val.val.1 = 4 := block_dim b
      have hA : (headEquiv ⟨none,b⟩).val.val.2.ncard = 1 := Set.ncard_singleton b.1
      exact H.trans (congrArg₂ (ways rs) hU hA)
    | some i =>
      have hU : Module.finrank F (headEquiv ⟨some i,b⟩).val.val.1 = i.val := b.val.2.1
      have hA : (headEquiv ⟨some i,b⟩).val.val.2.ncard = 4-i.val := b.val.2.2
      exact H.trans (congrArg₂ (ways rs) hU hA))
  have hn : Nat.card (Row none) = 17^16 := params_card
  have hs (i : Fin 5) : Nat.card (Row (some i)) = oldWays i (4-i.val) :=
    old_count i (4-i.val) (by have := i.isLt; omega)
  simpa only [highWays, Fintype.sum_option, hn, hs, a, Nat.add_comm] using h

def actual (s : List ℕ) : ℤ := flags rank s ⊤

theorem coefficients_q17 :
    gamma actual =
      ⟨1367432169863264385040621589, 677031173160167651396287043,
       85823997163784007690567699⟩ := by
  have lo (s : List ℕ) (hs : s.all (fun i => decide (i < 4)) = true) :
      actual s = (ways s 8 (17^4) : ℤ) := by
    exact congrArg Int.ofNat (low_flag_count s (by simpa using hs))
  have hi (s : List ℕ) (hs : s.all (fun i => decide (i < 4)) = true) :
      actual (4 :: s) = (highWays s : ℤ) := by
    exact congrArg Int.ofNat (hyperplane_flag_count s (by simpa using hs))
  simp (disch := decide) only [gamma, ie, hi, lo] <;> decide +kernel

theorem dualChow_counterexample_q17 :
    dualChow rank = (gamma actual).expand ∧ (gamma actual).disc < 0 := by
  refine ⟨rankFive rank rank_bot rank_top, ?_⟩
  rw [coefficients_q17]
  decide +kernel

/- The last nonzero coordinate normalizes a projective point.
The disjoint right summand supplies one auxiliary point per field element. -/
abbrev Chart (k : Type*) := Σ i : Fin 8, Fin i.val → k
abbrev Ground (k l : Type*) := Chart k ⊕ l
abbrev E17 := Ground F K

private def coord (p : Chart F) (j : Fin 8) : F :=
  if h : j.val < p.1.val then p.2 ⟨j.val, h⟩ else if j = p.1 then 1 else 0

private theorem chart_tests_le {U W : Submodule F (Fin 8 → F)}
    (h : ∀ p : Chart F, coord p ∈ U → coord p ∈ W) : U ≤ W := by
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
  have hn : coord p = (x i)⁻¹ • x := by
    funext j
    by_cases hj : j.val < i.val
    · simp [coord, p, hj, Pi.smul_apply, smul_eq_mul]
    · by_cases he : j = i
      · subst j
        simp [coord, p, hi, Pi.smul_apply, smul_eq_mul]
      · have hz : x j = 0 := by
          by_contra hne
          have hm : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
          have hle : j ≤ i := Finset.le_max' s j hm
          exact hj (show j < i from lt_of_le_of_ne hle he)
        simp [coord, p, hj, he, hz, Pi.smul_apply, smul_eq_mul]
  have hp : coord p ∈ U := by rw [hn]; exact U.smul_mem _ hx
  have hw := W.smul_mem (x i) (h p hp)
  simpa only [hn, smul_smul, mul_inv_cancel₀ hi, one_smul] using hw

private def frame : (Fin 8 → F) ≃ₗ[F] V :=
  ((Module.finBasis F V).reindex (finCongr
    (show Module.finrank F V = 8 by simp [V, Module.finrank_prod, dimK]))).equivFun.symm

private def point : E17 → Box
  | .inl p => (Submodule.span F {frame (coord p)}, ∅)
  | .inr a => (⊥, {a})

private def extent (x : Box) : Set E17 := {e | point e ≤ x}

private theorem extent_reflect {x y : Box} (h : extent x ⊆ extent y) : x ≤ y := by
  have test (p : Chart F) (z : Box) :
      Sum.inl p ∈ extent z ↔ frame (coord p) ∈ z.1 := by
    change (Submodule.span F {frame (coord p)} ≤ z.1 ∧ (∅ : Set K) ⊆ z.2) ↔ _
    simp [Submodule.span_le]
  constructor
  · have ht : x.1.comap frame.toLinearMap ≤ y.1.comap frame.toLinearMap :=
      chart_tests_le (fun p hp => (test p y).mp (h ((test p x).mpr hp)))
    intro z hz
    obtain ⟨v,rfl⟩ := frame.surjective z
    exact ht (show v ∈ x.1.comap frame.toLinearMap from hz)
  · intro a ha
    have he : Sum.inr a ∈ extent x :=
      show point (.inr a) ≤ x from ⟨bot_le, Set.singleton_subset_iff.mpr ha⟩
    exact (show point (.inr a) ≤ y from h he).2 (Set.mem_singleton a)

private def raw (S : Set E17) : Box := sSup (point '' S)

private theorem raw_gc : GaloisConnection raw extent := by
  intro S x
  constructor
  · intro h e he
    exact (le_sSup (show point e ∈ point '' S from ⟨e,he,rfl⟩)).trans h
  · intro h
    apply sSup_le
    rintro _ ⟨e,he,rfl⟩
    exact h he

private theorem raw_extent (x : Box) : raw (extent x) = x :=
  le_antisymm ((raw_gc _ _).2 le_rfl) (extent_reflect ((raw_gc _ _).1 le_rfl))

private def generate (S : Set E17) := close (raw S)
private def points (x : Flat) := extent x.val

private theorem point_gc : GaloisConnection generate points := by
  intro S x
  constructor
  · intro h
    exact (raw_gc S x.val).1 ((le_hull _).trans h)
  · intro h
    exact (hull_mono ((raw_gc S x.val).2 h)).trans_eq x.2

private theorem generate_points (x : Flat) : generate (points x) = x := by
  apply Subtype.ext
  change hull (raw (extent x.val)) = x.val
  rw [raw_extent, x.2]

private theorem ncard_insert {A : Type*} [Finite A] {S : Set A} {a : A} (h : a ∉ S) :
    (insert a S).ncard = S.ncard + 1 :=
  Set.ncard_insert_of_notMem h

private theorem wt_join_point (x : Box) (e : E17) : wt (x ⊔ point e) ≤ wt x + 1 := by
  classical
  cases e with
  | inl p =>
    let v := frame (coord p)
    change Module.finrank F (grow x.1 v) + (x.2 ∪ ∅).ncard ≤ wt x + 1
    rw [Set.union_empty, wt]
    by_cases hv : v ∈ x.1
    · have he : grow x.1 v = x.1 :=
        sup_eq_left.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv))
      rw [he]
      omega
    · rw [grow_dim hv]
      omega
  | inr a =>
    change Module.finrank F ↥(x.1 ⊔ ⊥ : Submodule F V) + (x.2 ∪ {a}).ncard ≤ wt x + 1
    rw [sup_bot_eq, Set.union_comm, Set.singleton_union, wt]
    by_cases ha : a ∈ x.2
    · rw [Set.insert_eq_of_mem ha]
      omega
    · rw [ncard_insert ha]
      omega

private theorem rank_close_small (x : Box) (hx : wt x ≤ 4) : rank (close x) ≤ wt x := by
  rcases lt_or_eq_of_le hx with h | h
  · have e : close x = lowFlat x h := Subtype.ext (hull_gen (Or.inl h))
    rw [e]
    exact ((rank_low h _).2 rfl).le
  · rw [h]
    by_cases hc : ∃ c, x ≤ block c
    · obtain ⟨c,hc⟩ := hc
      have hl : close x ≤ blockFlat c := hull_le (Or.inr (Or.inr ⟨c,rfl⟩)) hc
      exact (rank_strict.monotone hl).trans_eq (rank_block c)
    · have he : (close x).val = x := hull_gen (Or.inr (Or.inl ⟨h,hc⟩))
      exact ((four_iff _).2 (Or.inl (by rw [he]; exact ⟨h,hc⟩))).le

private theorem rank_insert (S : Set E17) (e : E17) :
    rank (generate (insert e S)) ≤ rank (generate S) + 1 := by
  let d := generate S
  let y := d.val ⊔ point e
  have he : generate (insert e S) ≤ close y := by
    apply (point_gc _ _).2
    apply Set.insert_subset
    · exact (le_sup_right : point e ≤ y).trans (le_hull _)
    · intro a ha
      have h : point a ≤ d.val := ((point_gc S d).1 le_rfl) ha
      exact (h.trans (le_sup_left : d.val ≤ y)).trans (le_hull _)
  change _ ≤ rank d + 1
  by_cases h : rank d < 4
  · have hd : wt d.val = rank d := (rank_low h d).1 rfl
    have hy : wt y ≤ rank d + 1 := (wt_join_point d.val e).trans_eq (congrArg (· + 1) hd)
    exact (rank_strict.monotone he).trans ((rank_close_small y (by omega)).trans hy)
  · have hl := rank_strict.monotone (le_top : generate (insert e S) ≤ ⊤)
    rw [rank_top] at hl
    omega

private theorem extendMax {A : Type*} [Finite A] (P : Set A → Prop) {I : Set A}
    (hi : P I) : ∃ J, I ⊆ J ∧ Maximal P J := by
  classical
  letI : Fintype (Set A) := Fintype.ofFinite _
  let D := Finset.univ.filter (fun J : Set A => I ⊆ J ∧ P J)
  have hm : I ∈ D := by simp [D,hi]
  obtain ⟨J,hJ,hmax⟩ := Finset.exists_max_image D Set.ncard ⟨I,hm⟩
  obtain ⟨hIJ,hp⟩ := (Finset.mem_filter.mp hJ).2
  have back {T : Set A} (ht : P T) (hjt : J ⊆ T) : T ⊆ J := by
    by_contra hn
    have hd : T ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hIJ.trans hjt,ht⟩
    exact (not_lt_of_ge (hmax T hd))
      (Set.ncard_lt_ncard (lt_of_le_not_ge hjt hn) (Set.toFinite _))
  exact ⟨J,hIJ,hp,by intros; apply back <;> assumption⟩

private def R (S : Set E17) := rank (generate S)
private def Independent (S : Set E17) := R S = S.ncard

private theorem rank_empty : R ∅ = 0 := by
  have h : generate ∅ = ⊥ := bot_unique ((point_gc _ _).2 (Set.empty_subset _))
  exact (congrArg rank h).trans rank_bot

private theorem rank_gap {S T : Set E17} (hst : S ⊆ T) :
    R T + S.ncard ≤ R S + T.ncard := by
  classical
  have aux (s : Finset E17) :
      R ((s : Set E17) ∪ S) + S.ncard ≤ R S + ((s : Set E17) ∪ S).ncard := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s _ ih =>
      rw [Finset.coe_insert, Set.insert_union]
      by_cases h : a ∈ (s : Set E17) ∪ S
      · simpa only [Set.insert_eq_of_mem h] using ih
      · rw [ncard_insert h]
        have e : R (insert a ((s : Set E17) ∪ S)) ≤ R ((s : Set E17) ∪ S) + 1 :=
          rank_insert _ _
        omega
  simpa only [coe_members, Set.union_eq_left.mpr hst] using aux (members T)

private theorem rank_le_card (S : Set E17) : R S ≤ S.ncard := by
  simpa [rank_empty] using rank_gap (Set.empty_subset S)

private theorem indep_down {S T : Set E17} (ht : Independent T) (h : S ⊆ T) :
    Independent S := by
  have e := rank_gap h
  have b := rank_le_card S
  change R T = T.ncard at ht
  change R S = S.ncard
  omega

private theorem indep_add {S : Set E17} (hs : Independent S) {a : E17}
    (ha : a ∉ points (generate S)) : Independent (insert a S) := by
  have h : generate S ≤ generate (insert a S) := point_gc.monotone_l (Set.subset_insert ..)
  have hn : ¬ generate (insert a S) ≤ generate S :=
    fun hl => ha (((point_gc _ _).1 hl) (Set.mem_insert _ _))
  have l : R S < R (insert a S) := rank_strict (lt_of_le_not_ge h hn)
  have u : R (insert a S) ≤ R S + 1 := rank_insert _ _
  have na : a ∉ S := fun hm => ha (((point_gc _ _).1 le_rfl) hm)
  change R (insert a S) = (insert a S).ncard
  rw [ncard_insert na, ← (show R S = S.ncard from hs)]
  omega

private theorem maximal_of_span {I S : Set E17} (hi : Independent I) (his : I ⊆ S)
    (hspan : S ⊆ points (generate I)) :
    Maximal (fun T => Independent T ∧ T ⊆ S) I := by
  have back {J : Set E17} (hj : Independent J ∧ J ⊆ S) (hle : I ⊆ J) : J ⊆ I := by
    have hr : R J ≤ R I := rank_strict.monotone ((point_gc _ _).2 (hj.2.trans hspan))
    have hc : J.ncard ≤ I.ncard := by
      simpa only [show R J = J.ncard from hj.1, show R I = I.ncard from hi] using hr
    by_contra hn
    exact hc.not_gt (Set.ncard_lt_ncard (lt_of_le_not_ge hle hn) (Set.toFinite _))
  exact ⟨⟨hi,his⟩,by intros; apply back <;> assumption⟩

private theorem span_of_maximal {I S : Set E17}
    (h : Maximal (fun T => Independent T ∧ T ⊆ S) I) : S ⊆ points (generate I) := by
  intro a ha
  by_contra hn
  have hle := h.2
    (show Independent (insert a I) ∧ insert a I ⊆ S from
      ⟨indep_add h.1.1 hn, Set.insert_subset ha h.1.2⟩) (Set.subset_insert ..)
  exact hn (((point_gc _ _).1 le_rfl) (hle (Set.mem_insert _ _)))

private theorem aug {I B : Set E17} (hi : Independent I) (hn : ¬ Maximal Independent I)
    (hb : Maximal Independent B) :
    ∃ a ∈ B \ I, Independent (insert a I) := by
  classical
  by_contra no
  have hb' : Maximal (fun T => Independent T ∧ T ⊆ Set.univ) B := by
    simpa using hb
  have hbi : B ⊆ points (generate I) := by
    intro a ha
    by_contra hout
    exact no ⟨a,⟨ha,fun h => hout (((point_gc _ _).1 le_rfl) h)⟩,indep_add hi hout⟩
  have hspan := (span_of_maximal hb').trans (point_gc.monotone_u ((point_gc _ _).2 hbi))
  apply hn
  simpa using maximal_of_span hi (Set.subset_univ _) hspan

private theorem extendIn {I X : Set E17} (hi : Independent I) (his : I ⊆ X) :
    ∃ J, I ⊆ J ∧ Maximal (fun T => Independent T ∧ T ⊆ X) J :=
  extendMax _ ⟨hi,his⟩

/- Prove maximal extension on the restriction to X. This axiom concerns
an arbitrary starting independent subset, not just the empty subset. -/
private theorem finiteMaximalProperty {A : Type*} [Finite A] (P : Set A → Prop)
    (X : Set A) : Matroid.ExistsMaximalSubsetProperty P X := by
  classical
  unfold Matroid.ExistsMaximalSubsetProperty
  intro I
  intros
  have hi : P I := by first | assumption | tauto
  have hix : I ⊆ X := by first | assumption | tauto
  obtain ⟨J,hij,hm⟩ := extendMax (fun T : Set A => P T ∧ T ⊆ X) (I := I) ⟨hi,hix⟩
  have hj : P J := hm.1.1
  have hjx : J ⊆ X := hm.1.2
  have back {T : Set A} (ht : P T) (htx : T ⊆ X) (hjt : J ⊆ T) : T ⊆ J :=
    hm.2 ⟨ht,htx⟩ hjt
  have eqJ {T : Set A} (ht : P T) (htx : T ⊆ X) (hjt : J ⊆ T) : T = J :=
    Set.Subset.antisymm (back ht htx hjt) hjt
  refine ⟨J, ?_⟩
  first
  | exact ⟨hij, hm⟩
  | exact ⟨hm, hij⟩
  | simpa only [and_comm, and_left_comm, and_assoc] using And.intro hij hm
  | simp only [Maximal] at *
    aesop

private def fullGroundSystem {A : Type*} [Finite A] (P : Set A → Prop)
    (empty : P ∅)
    (down : ∀ {I J : Set A}, P J → I ⊆ J → P I)
    (augment : ∀ {I B : Set A}, P I → ¬ Maximal P I → Maximal P B →
      ∃ a ∈ B \ I, P (insert a I)) : IndepMatroid A := by
  apply @IndepMatroid.mk A Set.univ P
  all_goals first
    | exact empty
    | exact @down
    | exact @augment
    | solve | intros; apply down <;> assumption
    | solve | intros; apply augment <;> assumption
    | exact fun X _ => finiteMaximalProperty P X
    | solve | intros; exact Set.subset_univ _
    | solve | intros; trivial

private def independenceSystem : IndepMatroid E17 :=
  fullGroundSystem Independent (by simp [Independent, rank_empty]) (@indep_down) (@aug)

def exampleMatroid : Matroid E17 := independenceSystem.matroid

private theorem ground_eq : exampleMatroid.E = Set.univ := rfl

private theorem indep_iff (I : Set E17) : exampleMatroid.Indep I ↔ Independent I := Iff.rfl

private theorem basis_of_max {I S : Set E17}
    (h : Maximal (fun T => Independent T ∧ T ⊆ S) I) : exampleMatroid.IsBasis I S := by
  have h' : Maximal (fun T => exampleMatroid.Indep T ∧ T ⊆ S) I := by
    simpa only [indep_iff] using h
  have hg : S ⊆ exampleMatroid.E := by rw [ground_eq]; exact Set.subset_univ _
  exact ⟨h',hg⟩

private theorem spanning_basis (S : Set E17) :
    ∃ I, exampleMatroid.IsBasis I S ∧ Independent I ∧ generate I = generate S := by
  have h0 : Independent ∅ := by simp [Independent, rank_empty]
  obtain ⟨I,_,hm⟩ := extendIn h0 (Set.empty_subset S)
  exact ⟨I,basis_of_max hm,hm.1.1,
    le_antisymm (point_gc.monotone_l hm.1.2) ((point_gc _ _).2 (span_of_maximal hm))⟩

theorem matroid_rank (S : Set E17) : exampleMatroid.eRk S = (R S : ℕ∞) := by
  obtain ⟨I,hb,hi,he⟩ := spanning_basis S
  have hc : I.encard = exampleMatroid.eRk S := hb.encard_eq_eRk
  have hcast : (I.ncard : ℕ∞) = I.encard := (Set.toFinite I).cast_ncard_eq
  rw [← hc, ← hcast, ← (show R I = I.ncard from hi)]
  exact congrArg (fun d => (rank d : ℕ∞)) he

private theorem self_sub_cl (S : Set E17) : S ⊆ exampleMatroid.closure S := by
  have hg : S ⊆ exampleMatroid.E := by rw [ground_eq]; exact Set.subset_univ _
  exact exampleMatroid.subset_closure S hg

theorem matroid_closure (S : Set E17) : exampleMatroid.closure S = points (generate S) := by
  have hle := point_gc.monotone_l (self_sub_cl S)
  have hr : exampleMatroid.eRk (exampleMatroid.closure S) = exampleMatroid.eRk S := by simp
  rw [matroid_rank, matroid_rank] at hr
  have hnat : R (exampleMatroid.closure S) = R S := by exact_mod_cast hr
  have he : generate S = generate (exampleMatroid.closure S) := by
    by_contra hn
    exact (rank_strict (lt_of_le_of_ne hle hn)).ne hnat.symm
  refine Set.Subset.antisymm ((point_gc _ _).1 he.ge) ?_
  obtain ⟨I,hb,hi,hg⟩ := spanning_basis S
  let T := points (generate S)
  have hT : T ⊆ points (generate I) := hg.symm ▸ (le_refl T : T ⊆ points (generate S))
  have hIS : I ⊆ S := hb.subset
  have hm := maximal_of_span hi (hIS.trans ((point_gc _ _).1 le_rfl)) hT
  have hbT : exampleMatroid.IsBasis I T := basis_of_max hm
  have e₁ : exampleMatroid.closure I = exampleMatroid.closure T := hbT.closure_eq_closure
  have e₂ : exampleMatroid.closure I = exampleMatroid.closure S := hb.closure_eq_closure
  exact (self_sub_cl T).trans (e₁.symm.trans e₂).le

abbrev FlatSets {A : Type*} (M : Matroid A) := {S : Set A // M.IsFlat S}

private theorem flat_iff_fixed (S : Set E17) :
    exampleMatroid.IsFlat S ↔ exampleMatroid.closure S = S := by
  first | rfl | exact exampleMatroid.isFlat_iff_closure_eq

def flatsIso : Flat ≃o FlatSets exampleMatroid where
  toFun d := ⟨points d, (flat_iff_fixed _).2 (by rw [matroid_closure, generate_points])⟩
  invFun S := generate S.val
  left_inv := generate_points
  right_inv S := Subtype.ext ((matroid_closure S.val).symm.trans ((flat_iff_fixed _).1 S.2))
  map_rel_iff' := by
    intro x y
    change points x ⊆ points y ↔ x ≤ y
    exact ⟨fun h => extent_reflect h, fun h => point_gc.monotone_u h⟩

theorem flatsIso_rank (d : Flat) :
    exampleMatroid.eRk (flatsIso d).val = (rank d : ℕ∞) := by
  rw [matroid_rank]
  exact congrArg (fun x => (rank x : ℕ∞)) (generate_points d)

theorem matroid_rank_five : exampleMatroid.eRk exampleMatroid.E = 5 := by
  have h : generate Set.univ = ⊤ := by
    apply top_unique
    calc
      ⊤ = generate (points ⊤) := (generate_points _).symm
      _ ≤ generate Set.univ := point_gc.monotone_l (Set.subset_univ _)
  rw [ground_eq, matroid_rank]
  simp only [R,h,rank_top] <;> rfl

/-- Evaluate the stage-2 polynomial on an order presentation of the flats,
using the pullback of the matroid's own rank. -/
def flatsDualChow {A P : Type*} [PartialOrder P] [BoundedOrder P] [Finite P]
    (M : Matroid A) (e : P ≃o FlatSets M) : Pol :=
  dualChow (fun d => (M.eRk (e d).val).toNat)

end Chow17

open Chow17

theorem caiolo_ferroni_hoster_conjecture_false :
    ∃ (M : Matroid (Ground (ZMod 17) (GaloisField 17 4))) (e : Flat ≃o FlatSets M),
      M.E = Set.univ ∧ M.eRk M.E = 5 ∧
      (∀ d, M.eRk (e d).val = (rank d : ℕ∞)) ∧
      ∃ g : Gamma, flatsDualChow M e = g.expand ∧ g.disc < 0 := by
  refine ⟨exampleMatroid, flatsIso, ground_eq, matroid_rank_five, flatsIso_rank,
    gamma actual, ?_, dualChow_counterexample_q17.2⟩
  have hr : (fun d : Flat => (exampleMatroid.eRk (flatsIso d).val).toNat) = rank := by
    funext d
    simp [flatsIso_rank]
  unfold flatsDualChow
  rw [hr]
  exact dualChow_counterexample_q17.1

end

#print axioms Chow17.rankFive
#print axioms Chow17.rank_strict
#print axioms Chow17.low_flag_count
#print axioms Chow17.hyperplane_flag_count
#print axioms Chow17.coefficients_q17
#print axioms Chow17.dualChow_counterexample_q17
#print axioms Chow17.matroid_rank
#print axioms Chow17.matroid_closure
#print axioms Chow17.flatsIso
#print axioms Chow17.flatsIso_rank
#print axioms Chow17.matroid_rank_five
#print axioms caiolo_ferroni_hoster_conjecture_false
```

The theorem constructs a rank-five matroid at \(q=17\) and identifies its flats by a rank-preserving order isomorphism, giving its dual Chow polynomial a negative gamma discriminant.

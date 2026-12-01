```lean
import Mathlib

noncomputable section

open scoped BigOperators
open Module

namespace CFH17

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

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

/- Stage 2's incidence-inverse registers, independent of the flag census. -/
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
  have hT : Module.finrank F T = 1 := finrank_span_singleton hv0
  have hI : U ⊓ T = ⊥ := by
    refine le_antisymm ?_ bot_le
    intro x hx
    have hu : x ∈ U := hx.1
    obtain ⟨a, he⟩ := Submodule.mem_span_singleton.mp
      (show x ∈ Submodule.span F ({v} : Set W) from hx.2)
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

private instance prime17 : Fact (Nat.Prime 17) := ⟨by decide⟩

abbrev F := ZMod 17
abbrev K := GaloisField 17 4
abbrev V := K × K
abbrev Box := Submodule F V × Set K
abbrev Params := K × K × K × K

noncomputable instance enumK : Fintype K := Fintype.ofFinite _

private theorem dimK : Module.finrank F K = 4 := by
  apply GaloisField.finrank <;> decide

private theorem cardK : Fintype.card K = 17^4 := by
  simpa only [ZMod.card, dimK] using
    (Module.card_eq_pow_finrank : Fintype.card K = Fintype.card F ^ Module.finrank F K)

private theorem params_card : Nat.card Params = 17^16 := by
  simp only [Params, Nat.card_eq_fintype_card, Fintype.card_prod, cardK]
  decide

private theorem dimV : Module.finrank F V = 8 := by
  simp [V, Module.finrank_prod, dimK]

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
  toFun x := x ^ (17 ^ i)
  map_add' x y := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ 17 i]
      simp only [pow_mul, ih]
      exact (frobenius K 17).map_add _ _
  map_smul' c x := by
    have h (a : F) : a^17 = a := by
      simpa only [ZMod.card] using FiniteField.pow_card a
    have hc : c ^ (17 ^ i) = c := by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ 17 i, pow_mul, ih, h]
    simp only [Algebra.smul_def, RingHom.id_apply, mul_pow, ← map_pow, hc]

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
  change (x, c.2.1*x + c.2.2.1*x^17 + c.2.2.2*x^289 + c.1*x^4913) = _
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

private theorem poly_inj : Function.Injective poly := by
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
  have hf : f ≠ 0 := sub_ne_zero.mpr (fun h => hne (poly_inj h))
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
    simpa only [ZMod.card] using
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
  ⟨hull x, le_antisymm (le_sInf fun _ hz => hull_le hz.1 (hull_le hz.1 hz.2)) (le_hull _)⟩

private theorem close_le {x : Box} {y : Flat} (h : x ≤ y.val) : close x ≤ y :=
  (hull_mono h).trans_eq y.2

private def lowFlat (x : Box) (h : wt x < 4) : Flat := ⟨x, hull_gen (Or.inl h)⟩

private def blockFlat (c : Params) : Flat :=
  ⟨block c, hull_gen (Or.inr (Or.inr ⟨c,rfl⟩))⟩

private theorem bot_weight : wt (⊥ : Box) = 0 := by
  change Module.finrank F (⊥ : Submodule F V) + (∅ : Set K).ncard = 0
  simp

instance : BoundedOrder Flat where
  top := ⟨⊤, top_unique (le_hull _)⟩
  le_top x := (show x.val ≤ (⊤ : Box) from le_top)
  bot := lowFlat ⊥ (by rw [bot_weight]; decide)
  bot_le x := (show (⊥ : Box) ≤ x.val from bot_le)

instance : Lattice Flat where
  __ := (inferInstance : PartialOrder Flat)
  sup x y := close (x.val ⊔ y.val)
  le_sup_left x y := (le_sup_left : x.val ≤ x.val ⊔ y.val).trans (le_hull _)
  le_sup_right x y := (le_sup_right : y.val ≤ x.val ⊔ y.val).trans (le_hull _)
  sup_le x y z hx hy := close_le (sup_le (show x.val ≤ z.val from hx) hy)
  inf x y := ⟨x.val ⊓ y.val, le_antisymm (le_inf
    ((hull_mono inf_le_left).trans_eq x.2) ((hull_mono inf_le_right).trans_eq y.2))
    (le_hull _)⟩
  inf_le_left x y := (inf_le_left : x.val ⊓ y.val ≤ x.val)
  inf_le_right x y := (inf_le_right : x.val ⊓ y.val ≤ y.val)
  le_inf x y z hy hz := (show x.val ≤ y.val ⊓ z.val from le_inf hy hz)

private theorem top_dim : Module.finrank F (⊤ : Box).1 = 8 := by
  change Module.finrank F (⊤ : Submodule F V) = 8
  simpa using dimV

private theorem top_aux : (⊤ : Box).2.ncard = 17^4 := by
  change (Set.univ : Set K).ncard = _
  simpa [Nat.card_eq_fintype_card] using cardK

private theorem top_large : 5 < wt (⊤ : Box) := by
  rw [wt, top_dim, top_aux]
  decide

def rk (x : Flat) : ℕ := by
  classical exact if x.val = ⊤ then 5 else min 4 (wt x.val)

private theorem rk_top : rk ⊤ = 5 := if_pos rfl

private theorem low_rank {s : ℕ} (hs : s < 4) (x : Flat) : rk x = s ↔ wt x.val = s := by
  classical
  have ht := top_large
  by_cases hx : x.val = ⊤
  · rw [rk, if_pos hx, hx]
    omega
  · rw [rk, if_neg hx]
    omega

private theorem rk_bot : rk ⊥ = 0 := (low_rank (by decide) _).mpr bot_weight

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

private theorem block_rank (c : Params) : rk (blockFlat c) = 4 := by
  classical
  have h := block_weight c
  have ht := top_large
  have hn : (blockFlat c).val ≠ ⊤ := by
    change block c ≠ ⊤
    intro he
    rw [he] at h
    omega
  rw [rk, if_neg hn]
  change min 4 (wt (block c)) = 4
  rw [h]
  decide

private theorem rank_four (x : Flat) : rk x = 4 ↔
    (wt x.val = 4 ∧ ¬ ∃ c, x.val ≤ block c) ∨ ∃ c, x.val = block c := by
  classical
  constructor
  · intro hx
    rcases flat_cases x with he | hl | ho | hb
    · simp [rk, he] at hx
    · have hh := (low_rank hl x).mpr rfl
      omega
    · exact Or.inl ho
    · exact Or.inr hb
  · rintro (⟨hw,_⟩ | ⟨c,hc⟩)
    · have ht := top_large
      have hn : x.val ≠ ⊤ := fun he => by rw [he] at hw; omega
      simp [rk, hn, hw]
    · have he : x = blockFlat c := Subtype.ext hc
      rw [he, block_rank]

theorem rk_strict : StrictMono rk := by
  classical
  intro x y h
  have hw := wt_strict (show x.val < y.val from h)
  have nx : x.val ≠ ⊤ := fun he => h.not_ge (show y.val ≤ x.val by rw [he]; exact le_top)
  by_cases hy : y.val = ⊤
  · simp only [rk, if_neg nx, if_pos hy]
    omega
  · simp only [rk, if_neg nx, if_neg hy]
    suffices hh : wt x.val < 4 by omega
    by_contra! hh
    rcases flat_cases y with he | hl | ho | ⟨d,hd⟩
    · exact hy he
    · omega
    · have := ho.1
      omega
    · have hxd : x.val ≤ block d := hd ▸ (show x.val ≤ y.val from h.le)
      rcases flat_cases x with he | hl | ho | ⟨c,hc⟩
      · exact nx he
      · omega
      · exact ho.2 ⟨d,hxd⟩
      · rw [hc, hd, block_weight, block_weight] at hw
        omega

private def chooseFast (n k : ℕ) := n.descFactorial k / k.factorial

private theorem choose_fast (n k : ℕ) : n.choose k = chooseFast n k := by
  unfold chooseFast
  exact Nat.choose_eq_descFactorial_div_factorial ..

private def members (s : Set K) : Finset K := by classical exact s.toFinset

@[simp] private theorem mem_members {s : Set K} {x : K} : x ∈ members s ↔ x ∈ s := by
  classical simp [members]

private theorem coe_members (s : Set K) : (members s : Set K) = s :=
  Set.ext fun _ => mem_members

private theorem members_coe (s : Finset K) : members (s : Set K) = s :=
  Finset.ext fun _ => mem_members

private theorem members_card (s : Set K) : (members s).card = s.ncard :=
  (Set.ncard_coe_finset _).symm.trans (congrArg Set.ncard (coe_members s))

private theorem subset_count (A : Set K) (j : ℕ) :
    Nat.card {B : Set K // B ⊆ A ∧ B.ncard = j} = chooseFast A.ncard j := by
  classical
  let S := (members A).powersetCard j
  let e : {B : Set K // B ⊆ A ∧ B.ncard = j} ≃ ↥S :=
    { toFun := fun B => ⟨members B.val, Finset.mem_powersetCard.mpr
        ⟨fun _ h => mem_members.mpr (B.2.1 (mem_members.mp h)),
         (members_card _).trans B.2.2⟩⟩
      invFun := fun b => by
        have hb := Finset.mem_powersetCard.mp (show b.val ∈ (members A).powersetCard j from b.2)
        exact ⟨(b.val : Set K), fun _ h => mem_members.mp (hb.1 h),
          (Set.ncard_coe_finset _).trans hb.2⟩
      left_inv := fun B => Subtype.ext (coe_members B.val)
      right_inv := fun b => Subtype.ext (members_coe b.val) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    show S = (members A).powersetCard j from rfl, Finset.card_powersetCard,
    members_card, choose_fast]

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
    ∑ i : Fin (s+1), gauss 17 d i.val * chooseFast t (s-i.val) * ways rs i.val (s-i.val)

abbrev Cell (i j : ℕ) := {x : Box // Module.finrank F x.1 = i ∧ x.2.ncard = j}
abbrev Below (z : Box) (i j : ℕ) := {x : Cell i j // x.val ≤ z}

private theorem below_count (z : Box) (i j : ℕ) :
    Nat.card (Below z i j) =
      gauss 17 (Module.finrank F z.1) i * chooseFast z.2.ncard j := by
  let e : Below z i j ≃ SubBelow z.1 i × {A : Set K // A ⊆ z.2 ∧ A.ncard = j} :=
    { toFun := fun x => (⟨x.val.val.1, x.2.1, x.val.2.1⟩, ⟨x.val.val.2, x.2.2, x.val.2.2⟩)
      invFun := fun ⟨U,A⟩ => ⟨⟨(U.val,A.val), U.2.2, A.2.2⟩, U.2.1, A.2.1⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [Nat.card_congr e, Nat.card_prod, subspace_count, subset_count, ZMod.card]

private def lowLayer {s : ℕ} (hs : s < 4) (z : Flat) :
    (Σ i : Fin (s+1), Below z.val i (s-i.val)) ≃ Layer rk z s where
  toFun b :=
    let x := b.2.val.val
    have hw : wt x = s := by
      change Module.finrank F b.2.val.val.1 + b.2.val.val.2.ncard = s
      rw [b.2.val.2.1, b.2.val.2.2]
      have := b.1.isLt
      omega
    let y := lowFlat x (hw.trans_lt hs)
    ⟨y, b.2.2, (low_rank hs y).mpr hw⟩
  invFun l := by
    let x := l.val.val
    have hw : Module.finrank F x.1 + x.2.ncard = s := (low_rank hs l.val).mp l.2.2
    exact ⟨⟨Module.finrank F x.1, by omega⟩, ⟨x,rfl,by dsimp only; omega⟩, l.2.1⟩
  left_inv := by
    rintro ⟨⟨i,hi⟩, ⟨x,hU,hA⟩, hle⟩
    change Module.finrank F x.1 = i at hU
    subst i
    rfl
  right_inv _ := rfl

private theorem prefix_count (rs : List ℕ) (hr : ∀ i ∈ rs, i < 4) (z : Flat) :
    flags rk rs z = ways rs (Module.finrank F z.val.1) z.val.2.ncard := by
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
    flags rk rs ⊤ = ways rs 8 (17^4) :=
  (prefix_count rs hr ⊤).trans (congrArg₂ (ways rs) top_dim top_aux)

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

abbrev Old (i j : ℕ) := {x : Cell i j // ¬ ∃ c, x.val ≤ block c}

private def oldWays (i j : ℕ) : ℕ :=
  gauss 17 8 i * chooseFast (17^4) j - 17^16 * (gauss 17 4 i * chooseFast 1 j)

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
      17^16 * (gauss 17 4 i * chooseFast 1 j) := by
    rw [← Nat.card_congr (capturedEquiv i j hij), ← params_card]
    apply uniform_card
    intro c
    rw [below_count, block_dim]
    change _ * chooseFast ({c.1} : Set K).ncard j = _
    rw [Set.ncard_singleton]
  exact (complement_count (fun x : Cell i j => ∃ c, x.val ≤ block c)).trans
    (by rw [h,bad] <;> rfl)

private abbrev Row : Option (Fin 5) → Type
  | none => Params
  | some i => Old i (4-i.val)

private def headMap : (Σ k, Row k) → Layer rk ⊤ 4
  | ⟨none,c⟩ => ⟨blockFlat c, le_top, block_rank c⟩
  | ⟨some i,x⟩ => by
    have hw : wt x.val.val = 4 := by
      rw [wt, x.val.2.1, x.val.2.2]
      have := i.isLt
      omega
    let y : Flat := ⟨x.val.val, hull_gen (Or.inr (Or.inl ⟨hw,x.2⟩))⟩
    exact ⟨y, le_top, (rank_four y).mpr (Or.inl ⟨hw,x.2⟩)⟩

private def headEquiv : (Σ k, Row k) ≃ Layer rk ⊤ 4 := by
  apply Equiv.ofBijective headMap
  constructor
  · rintro ⟨k,x⟩ ⟨l,y⟩ he
    have hv := congrArg (fun h : Layer rk ⊤ 4 => h.val.val) he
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
    rcases (rank_four x).mp hr with ⟨hw,hn⟩ | ⟨c,hc⟩
    · change Module.finrank F x.val.1 + x.val.2.ncard = 4 at hw
      let i : Fin 5 := ⟨Module.finrank F x.val.1, by omega⟩
      let b : Old i (4-i.val) := ⟨⟨x.val,rfl,by dsimp [i]; omega⟩,hn⟩
      exact ⟨⟨some i,b⟩,Subtype.ext (Subtype.ext rfl)⟩
    · exact ⟨⟨none,c⟩,Subtype.ext (Subtype.ext hc.symm)⟩

private def highWays (rs : List ℕ) : ℕ :=
  17^16 * ways rs 4 1 + ∑ i : Fin 5, oldWays i (4-i.val) * ways rs i (4-i.val)

theorem hyperplane_flag_count (rs : List ℕ) (hr : ∀ i ∈ rs, i < 4) :
    flags rk (4 :: rs) ⊤ = highWays rs := by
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
    old_count i.val (4-i.val) (by have := i.isLt; omega)
  simpa only [Fintype.sum_option, hn, hs, a, highWays, Nat.add_comm] using h

def actual (s : List ℕ) : ℤ := flags rk s ⊤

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

theorem lattice_certificate :
    dualChow rk = (gamma actual).expand ∧ (gamma actual).disc < 0 := by
  refine ⟨rankFive rk rk_bot rk_top, ?_⟩
  rw [coefficients_q17]
  decide +kernel

/- Points are normalized at their last nonzero coordinate. Testing the
   corresponding one-spaces detects inclusion of arbitrary subspaces. -/

abbrev Chart (k : Type*) := Σ i : Fin 8, Fin i.val → k
abbrev Ground (k T : Type*) := Chart k ⊕ T
abbrev E17 := Ground F K

private def coordinates (p : Chart F) (j : Fin 8) : F :=
  if h : j.val < p.1.val then p.2 ⟨j.val,h⟩ else if j = p.1 then 1 else 0

private theorem chart_tests_le {U W : Submodule F (Fin 8 → F)}
    (h : ∀ p : Chart F, coordinates p ∈ U → coordinates p ∈ W) : U ≤ W := by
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
  have hn : coordinates p = (x i)⁻¹ • x := by
    funext j
    by_cases hj : j.val < i.val
    · simp [coordinates, p, hj, Pi.smul_apply, smul_eq_mul]
    · by_cases he : j = i
      · subst j
        simp [coordinates, p, hi, Pi.smul_apply, smul_eq_mul]
      · have hz : x j = 0 := by
          by_contra hne
          have hm : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
          have hle : j ≤ i := Finset.le_max' s j hm
          have hlt : j < i := lt_of_le_of_ne hle he
          exact hj hlt
        simp [coordinates, p, hj, he, hz, Pi.smul_apply, smul_eq_mul]
  have hp : coordinates p ∈ U := by rw [hn]; exact U.smul_mem _ hx
  have hw := W.smul_mem (x i) (h p hp)
  simpa only [hn, smul_smul, mul_inv_cancel₀ hi, one_smul] using hw

private def frame : V ≃ₗ[F] (Fin 8 → F) :=
  ((Module.finBasis F V).reindex (finCongr dimV)).equivFun

private def vec (p : Chart F) : V := frame.symm (coordinates p)

private def pointBox : E17 → Box
  | .inl p => (Submodule.span F {vec p}, ∅)
  | .inr a => (⊥,{a})

private def carrier (x : Box) : Set E17 := {p | pointBox p ≤ x}

private theorem geom_mem (p : Chart F) (x : Box) : Sum.inl p ∈ carrier x ↔ vec p ∈ x.1 := by
  constructor
  · intro h
    exact (show Submodule.span F {vec p} ≤ x.1 from h.1) (Submodule.subset_span (by simp))
  · intro h
    exact ⟨Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h), Set.empty_subset _⟩

private theorem aux_mem (a : K) (x : Box) : Sum.inr a ∈ carrier x ↔ a ∈ x.2 :=
  ⟨fun h => h.2 (Set.mem_singleton a), fun h => ⟨bot_le, Set.singleton_subset_iff.mpr h⟩⟩

private theorem carrier_le_iff {x y : Box} : carrier x ⊆ carrier y ↔ x ≤ y := by
  constructor
  · intro h
    constructor
    · have H : x.1.comap frame.symm.toLinearMap ≤ y.1.comap frame.symm.toLinearMap :=
        chart_tests_le (fun p hp => (geom_mem p y).mp (h ((geom_mem p x).mpr hp)))
      intro v hv
      have hv' : frame v ∈ x.1.comap frame.symm.toLinearMap := by
        change frame.symm (frame v) ∈ x.1
        simpa using hv
      have hy : frame.symm (frame v) ∈ y.1 := H hv'
      simpa using hy
    · intro a ha
      exact (aux_mem a y).mp (h ((aux_mem a x).mpr ha))
  · exact fun h _ hp => (show pointBox _ ≤ x from hp).trans h

private def raw (s : Set E17) : Box := sSup (pointBox '' s)
private def spanFlat (s : Set E17) : Flat := close (raw s)

private theorem raw_le {s : Set E17} {x : Box} : raw s ≤ x ↔ s ⊆ carrier x := by
  constructor
  · intro h e he
    exact (le_sSup (show pointBox e ∈ pointBox '' s from ⟨e,he,rfl⟩)).trans h
  · intro h
    apply sSup_le
    rintro _ ⟨e,he,rfl⟩
    exact h he

private theorem span_le {s : Set E17} {x : Flat} :
    spanFlat s ≤ x ↔ s ⊆ carrier x.val := by
  constructor
  · intro h
    exact raw_le.mp ((le_hull (raw s)).trans (show (spanFlat s).val ≤ x.val from h))
  · exact fun h => close_le (raw_le.mpr h)

private theorem unitSpan (s : Set E17) : s ⊆ carrier (spanFlat s).val := span_le.mp le_rfl

private theorem span_carrier (x : Flat) : spanFlat (carrier x.val) = x :=
  le_antisymm (span_le.mpr Set.Subset.rfl) (carrier_le_iff.mp (unitSpan _))

private theorem span_mono : Monotone spanFlat := fun _ t h =>
  span_le.mpr (h.trans (unitSpan t))

private theorem wt_point (x : Box) (p : E17) : wt (x ⊔ pointBox p) ≤ wt x + 1 := by
  classical
  cases p with
  | inl p =>
    let v := vec p
    have hv : v ≠ 0 := by
      intro he
      have hh : coordinates p = 0 := frame.symm.injective (he.trans frame.symm.map_zero.symm)
      have := congrFun hh p.1
      simpa [coordinates] using this
    have h1 : Module.finrank F (Submodule.span F {v}) = 1 := finrank_span_singleton hv
    have hd := Submodule.finrank_sup_add_finrank_inf_eq x.1 (Submodule.span F {v})
    rw [h1] at hd
    change Module.finrank F ↥(x.1 ⊔ Submodule.span F {v}) + (x.2 ∪ ∅).ncard ≤
      Module.finrank F x.1 + x.2.ncard + 1
    rw [Set.union_empty]
    omega
  | inr a =>
    change Module.finrank F ↥(x.1 ⊔ ⊥) + (x.2 ∪ {a}).ncard ≤
      Module.finrank F x.1 + x.2.ncard + 1
    rw [sup_bot_eq]
    have he : x.2 ∪ {a} = insert a x.2 := by ext t; simp [or_comm]
    rw [he]
    have hc : (insert a x.2).ncard ≤ x.2.ncard + 1 := Set.ncard_insert_le _ _
    omega

private def R (s : Set E17) := rk (spanFlat s)

private theorem R_mono : Monotone R := rk_strict.monotone.comp span_mono

private theorem R_empty : R ∅ = 0 := by
  have he : spanFlat ∅ = ⊥ := bot_unique (span_le.mpr (Set.empty_subset _))
  simp [R, he, rk_bot]

private theorem R_univ : R Set.univ = 5 := by
  have he : carrier (⊤ : Flat).val = Set.univ :=
    Set.eq_univ_of_forall (fun p => (show pointBox p ≤ (⊤ : Box) from le_top))
  change rk (spanFlat Set.univ) = 5
  rw [← he, span_carrier, rk_top]

private theorem R_step (s : Set E17) (p : E17) : R (insert p s) ≤ R s + 1 := by
  classical
  let x := spanFlat s
  change rk (spanFlat (insert p s)) ≤ rk x + 1
  by_cases hl : rk x < 4
  · have wx : wt x.val = rk x := (low_rank hl x).mp rfl
    let z := x.val ⊔ pointBox p
    have wz : wt z ≤ rk x + 1 := (wt_point x.val p).trans_eq (congrArg (· + 1) wx)
    have inc (y : Flat) (hy : z ≤ y.val) : spanFlat (insert p s) ≤ y := by
      apply span_le.mpr
      exact Set.insert_subset
        ((le_sup_right : pointBox p ≤ z).trans hy)
        ((unitSpan s).trans (carrier_le_iff.mpr ((le_sup_left : x.val ≤ z).trans hy)))
    by_cases lo : wt z < 4
    · let y := lowFlat z lo
      have eqr : rk y = wt z := (low_rank lo y).mpr rfl
      exact (rk_strict.monotone (inc y le_rfl)).trans (eqr.le.trans wz)
    · have hz : wt z = 4 := by omega
      have ex : ∃ y : Flat, z ≤ y.val ∧ rk y = 4 := by
        by_cases cap : ∃ c, z ≤ block c
        · obtain ⟨c,hc⟩ := cap
          exact ⟨blockFlat c,hc,block_rank c⟩
        · let y : Flat := ⟨z,hull_gen (Or.inr (Or.inl ⟨hz,cap⟩))⟩
          exact ⟨y,le_rfl,(rank_four y).mpr (Or.inl ⟨hz,cap⟩)⟩
      obtain ⟨y,hy,hr⟩ := ex
      have := rk_strict.monotone (inc y hy)
      omega
  · have hb := rk_strict.monotone (show spanFlat (insert p s) ≤ ⊤ from le_top)
    rw [rk_top] at hb
    omega

private theorem R_insert_eq (s : Set E17) (p : E17) :
    R (insert p s) = R s ↔ p ∈ carrier (spanFlat s).val := by
  have h := span_mono (Set.subset_insert p s)
  constructor
  · intro e
    have he : spanFlat s = spanFlat (insert p s) := by
      by_contra hn
      exact (rk_strict (lt_of_le_of_ne h hn)).ne e.symm
    rw [he]
    exact unitSpan _ (Set.mem_insert _ _)
  · intro hp
    exact congrArg rk (le_antisymm (span_le.mpr (Set.insert_subset hp (unitSpan s))) h)

private theorem R_aug {I J : Set E17} (h : R I < R J) :
    ∃ e ∈ J \ I, R (insert e I) = R I + 1 := by
  classical
  have hn : ¬ J ⊆ carrier (spanFlat I).val := fun hs =>
    h.not_ge (rk_strict.monotone (span_le.mpr hs))
  obtain ⟨e,hJ,he⟩ := Set.not_subset.mp hn
  have ne := mt (R_insert_eq I e).mp he
  have h₁ := R_mono (Set.subset_insert e I)
  have h₂ := R_step I e
  exact ⟨e,⟨hJ,fun hi => he (unitSpan I hi)⟩,by omega⟩

private theorem inc_card {A : Type*} [Finite A] {s : Set A} {e : A} (h : e ∉ s) :
    (insert e s).ncard = s.ncard + 1 :=
  Set.ncard_insert_of_notMem h

private theorem rank_gap {I J : Set E17} (h : I ⊆ J) : R J + I.ncard ≤ R I + J.ncard := by
  classical
  suffices H : ∀ n (s t : Set E17), t.ncard - s.ncard = n → s ⊆ t →
      R t + s.ncard ≤ R s + t.ncard from H _ _ _ rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s t hn hs
    by_cases he : t ⊆ s
    · rw [le_antisymm hs he]
    obtain ⟨p,hp,hps⟩ := Set.not_subset.mp he
    have hsub := Set.insert_subset hp hs
    have hcard := inc_card hps
    have hle := Set.ncard_le_ncard hsub
    have hh := ih (t.ncard - (insert p s).ncard) (by omega) (insert p s) t rfl hsub
    have := R_step s p
    omega

private def Independent (I : Set E17) : Prop := R I = I.ncard

private theorem ind_empty : Independent ∅ := by simp [Independent, R_empty]

private theorem rank_le_card (I : Set E17) : R I ≤ I.ncard := by
  simpa [R_empty] using rank_gap (Set.empty_subset I)

private theorem ind_sub {I J : Set E17} (hj : Independent J) (h : I ⊆ J) : Independent I := by
  have h1 := rank_gap h
  have h2 := rank_le_card I
  change R J = J.ncard at hj
  change R I = I.ncard
  omega

private theorem ind_augment {I J : Set E17} (hi : Independent I) (hj : Independent J)
    (hlt : I.ncard < J.ncard) : ∃ e ∈ J \ I, Independent (insert e I) := by
  change R I = I.ncard at hi
  change R J = J.ncard at hj
  obtain ⟨e,he,hr⟩ := R_aug (I := I) (J := J) (by omega)
  exact ⟨e,he,hr.trans ((congrArg (· + 1) hi).trans (inc_card he.2).symm)⟩

private theorem extend_ind {I X : Set E17} (hi : Independent I) (h : I ⊆ X) :
    ∃ B, I ⊆ B ∧ B ⊆ X ∧ Independent B ∧ R B = R X := by
  classical
  suffices H : ∀ n (s t : Set E17), t.ncard - s.ncard = n → s ⊆ t → Independent s →
      ∃ B, s ⊆ B ∧ B ⊆ t ∧ Independent B ∧ R B = R t from H _ _ _ rfl h hi
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s t hn hs hind
    by_cases he : R s = R t
    · exact ⟨s,Set.Subset.rfl,hs,hind,he⟩
    obtain ⟨e,hm,hr⟩ := R_aug (lt_of_le_of_ne (R_mono hs) he)
    have hsub := Set.insert_subset hm.1 hs
    have hcard := inc_card hm.2
    have hle := Set.ncard_le_ncard hsub
    have hi' : Independent (insert e s) := hr.trans ((congrArg (· + 1) hind).trans hcard.symm)
    obtain ⟨B,hB,hBt,hBi,hBr⟩ :=
      ih (t.ncard - (insert e s).ncard) (by omega) _ _ rfl hsub hi'
    exact ⟨B,(Set.subset_insert e s).trans hB,hBt,hBi,hBr⟩

private def Base (B : Set E17) := Independent B ∧ R B = R Set.univ

private theorem exists_base : ∃ B, Base B := by
  obtain ⟨B,_,_,hi,he⟩ := extend_ind ind_empty (Set.empty_subset (Set.univ : Set E17))
  exact ⟨B,hi,he⟩

private theorem ind_iff_base (I : Set E17) : Independent I ↔ ∃ B, Base B ∧ I ⊆ B := by
  constructor
  · intro hi
    obtain ⟨B,hB,_,hbi,hbr⟩ := extend_ind hi (Set.subset_univ I)
    exact ⟨B,⟨hbi,hbr⟩,hB⟩
  · rintro ⟨B,hb,hs⟩
    exact ind_sub hb.1 hs

private theorem base_exchange {A B : Set E17} (ha : Base A) (hb : Base B)
    {e : E17} (he : e ∈ A \ B) : ∃ f ∈ B \ A, Base (insert f (A \ {e})) := by
  classical
  let s := A \ {e}
  have hs : s ⊆ A := Set.sdiff_subset
  have ne : e ∉ s := fun h => h.2 rfl
  have ins : insert e s = A := by
    ext z
    by_cases hz : z = e <;> simp [s,hz,he.1]
  have nc := inc_card ne
  rw [ins] at nc
  have ca : R A = A.ncard := ha.1
  have cb : R B = B.ncard := hb.1
  have eqr := ha.2.trans hb.2.symm
  obtain ⟨f,hf,hi⟩ := ind_augment (ind_sub ha.1 hs) hb.1 (by omega)
  have hn : f ∉ A := by
    intro h
    exact hf.2 ⟨h,fun hfe => he.2 ((show f = e from hfe) ▸ hf.1)⟩
  refine ⟨f,⟨hf.1,hn⟩,hi,?_⟩
  change R (insert f s) = R Set.univ
  calc
    R (insert f s) = (insert f s).ncard := hi
    _ = s.ncard + 1 := inc_card hf.2
    _ = A.ncard := nc.symm
    _ = R A := ca.symm
    _ = R Set.univ := ha.2

private theorem maxExtension {I X : Set E17} (hi : Independent I) (h : I ⊆ X) :
    ∃ J, I ⊆ J ∧ Maximal (fun J => Independent J ∧ J ⊆ X) J := by
  obtain ⟨J,hIJ,hJX,hJ,hr⟩ := extend_ind hi h
  refine ⟨J,hIJ,⟨hJ,hJX⟩,?_⟩
  intro T hT hJT
  have hc : R J = J.ncard := hJ
  have ht : R T = T.ncard := hT.1
  have hle := R_mono hT.2
  by_contra hn
  have hlt := Set.ncard_lt_ncard (lt_of_le_not_ge hJT hn) (Set.toFinite _)
  omega

private def model : Matroid E17 := by
  classical
  apply @Matroid.mk (E := (Set.univ : Set E17)) (IsBase := Base) (Indep := Independent)
  all_goals
    first
    | exact exists_base
    | exact ind_iff_base
    | solve
      | intros
        solve_by_elim [base_exchange, maxExtension, ind_iff_base, exists_base, Set.subset_univ]

private theorem ground_eq : model.E = Set.univ := rfl

private theorem encard_nat {A : Type*} [Finite A] (s : Set A) :
    s.encard = (s.ncard : ENat) := by
  have hs := Set.toFinite s
  first
  | exact hs.cast_ncard_eq.symm
  | exact (Set.cast_ncard_eq s).symm
  | symm; exact?
  | exact?

private theorem basis_size {A : Type*} {M : Matroid A} {I X : Set A}
    (h : M.IsBasis I X) : I.encard = M.eRk X := by
  first
  | exact h.encard_eq_eRk
  | exact h.eRk_eq_encard.symm
  | exact?
  | symm; exact?

private theorem model_rank (X : Set E17) : model.eRk X = (R X : ENat) := by
  have hX : X ⊆ model.E := Set.subset_univ _
  obtain ⟨I,hI⟩ : ∃ I, model.IsBasis I X := by
    first | exact model.exists_isBasis X hX | exact model.exists_isBasis X | exact?
  have hi : R I = I.ncard := hI.indep
  obtain ⟨J,_,hJX,hJ,hr⟩ := extend_ind ind_empty (Set.empty_subset X)
  have hj : model.Indep J := hJ
  apply le_antisymm
  · rw [← basis_size hI, encard_nat, ← hi]
    exact_mod_cast R_mono hI.subset
  · calc
      (R X : ENat) = (R J : ENat) := congrArg (fun n : ℕ => (n : ENat)) hr.symm
      _ = (J.ncard : ENat) := congrArg (fun n : ℕ => (n : ENat)) (show R J = J.ncard from hJ)
      _ = J.encard := (encard_nat J).symm
      _ = model.eRk J := by
        first
        | exact hj.eRk_eq_encard.symm
        | exact basis_size hj.isBasis_self
        | symm; exact?
      _ ≤ model.eRk X := by first | exact model.eRk_mono hJX | exact?

private theorem modelClosure (X : Set E17) : model.closure X = carrier (spanFlat X).val := by
  classical
  have hX : X ⊆ model.E := Set.subset_univ _
  have hxfin := Set.toFinite X
  have hne : model.eRk X ≠ ⊤ := by simp [model_rank]
  try have hfr : model.IsRkFinite X := by first | exact hxfin.isRkFinite | exact?
  ext e
  have he : e ∈ model.E := Set.mem_univ _
  have hiff : e ∈ model.closure X ↔ model.eRk (insert e X) = model.eRk X := by
    first
    | exact?
    | symm; exact?
    | constructor
      · intro hm
        have hsub : X ⊆ model.closure X := by first | exact model.subset_closure X hX | exact?
        have hle := Set.insert_subset hm hsub
        have hc : model.eRk (model.closure X) = model.eRk X := by
          solve | simp | exact?
        exact le_antisymm ((model.eRk_mono hle).trans_eq hc)
          (model.eRk_mono (Set.subset_insert e X))
      · intro h
        by_contra hn
        have he' : e ∈ model.E \ model.closure X := ⟨he,hn⟩
        have inc : model.eRk (insert e X) = model.eRk X + 1 := by
          first
          | exact model.eRk_insert_eq_add_one he'
          | exact?
          | obtain ⟨I,hI⟩ : ∃ I, model.IsBasis I X := by
              first | exact model.exists_isBasis X hX | exact model.exists_isBasis X | exact?
            have hcl : model.closure I = model.closure X := by
              first | exact hI.closure_eq_closure | exact? | symm; exact?
            have hei : e ∈ model.E \ model.closure I := by rwa [hcl]
            have hei' := hei.2
            have hiE := hI.indep.subset_ground
            have hiCl : I ⊆ model.closure I := by first | exact model.subset_closure I hiE | exact?
            have hnot : e ∉ I := fun hi => hei' (hiCl hi)
            have hb : model.IsBasis (insert e I) (insert e X) := by
              first | exact hI.insert_isBasis_insert he' | exact?
            rw [← basis_size hb, ← basis_size hI, encard_nat (insert e I), inc_card hnot,
              encard_nat I, Nat.cast_add, Nat.cast_one]
        rw [model_rank, model_rank] at h inc
        have h₀ : R (insert e X) = R X := by exact_mod_cast h
        have h₁ : R (insert e X) = R X + 1 := by exact_mod_cast inc
        omega
  rw [hiff, model_rank, model_rank]
  constructor
  · intro h
    apply (R_insert_eq X e).mp
    exact_mod_cast h
  · intro h
    exact congrArg (fun n : ℕ => (n : ENat)) ((R_insert_eq X e).mpr h)

abbrev FlatSets {A : Type*} (M : Matroid A) := {S : Set A // M.IsFlat S}

private theorem flat_iff_cl (X : Set E17) : model.IsFlat X ↔ model.closure X = X :=
  Matroid.isFlat_iff_closure_eq

def flatIso : Flat ≃o FlatSets model where
  toFun x := ⟨carrier x.val, (flat_iff_cl _).mpr (by rw [modelClosure, span_carrier])⟩
  invFun X := spanFlat X.val
  left_inv := span_carrier
  right_inv X := Subtype.ext ((modelClosure X.val).symm.trans ((flat_iff_cl _).mp X.2))
  map_rel_iff' := carrier_le_iff

theorem flatIso_rank (x : Flat) : (model.eRk (flatIso x).val).toNat = rk x := by
  change (model.eRk (carrier x.val)).toNat = rk x
  rw [model_rank, R, span_carrier]
  <;> simp

theorem model_rank_five : model.eRk model.E = 5 := by
  rw [ground_eq, model_rank, R_univ]
  <;> rfl

/-- Compute the stage-2 polynomial on a presentation of the flats, using
    the pullback of Mathlib's matroid rank along the order isomorphism. -/
def flatsDualChow (M : Matroid E17) (e : Flat ≃o FlatSets M) : Pol :=
  dualChow (fun x => (M.eRk (e x).val).toNat)

def flatsGamma (M : Matroid E17) (e : Flat ≃o FlatSets M) : Gamma :=
  gamma (fun s => (flags (fun x => (M.eRk (e x).val).toNat) s ⊤ : ℤ))

end CFH17

open CFH17 in
theorem caiolo_ferroni_hoster_conjecture_false :
    ∃ M : Matroid (Ground (ZMod 17) (GaloisField 17 4)),
      M.E = Set.univ ∧ M.eRk M.E = 5 ∧
      ∃ e : Flat ≃o FlatSets M,
        flatsDualChow M e = (flatsGamma M e).expand ∧
        (flatsGamma M e).disc < 0 := by
  refine ⟨model, ground_eq, model_rank_five, flatIso, ?_⟩
  have hr : (fun x => (model.eRk (flatIso x).val).toNat) = rk := funext flatIso_rank
  unfold flatsDualChow flatsGamma
  rw [hr]
  exact lattice_certificate

end

#print axioms CFH17.rankFive
#print axioms CFH17.rk_strict
#print axioms CFH17.low_flag_count
#print axioms CFH17.hyperplane_flag_count
#print axioms CFH17.coefficients_q17
#print axioms CFH17.lattice_certificate
#print axioms CFH17.flatIso
#print axioms CFH17.flatIso_rank
#print axioms CFH17.model_rank_five
#print axioms caiolo_ferroni_hoster_conjecture_false
```

The theorem exhibits a rank-five matroid at \(q=17\) whose lattice of flats has a dual Chow polynomial with negative gamma discriminant.

```lean
import Mathlib

noncomputable section

open scoped BigOperators
open Module

namespace Chow17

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

def gamma (f : List ℕ → ℤ) : Gamma :=
  ⟨ie [4,3,2,1] f, ie [4,3,2] f + ie [4,3,1] f + ie [4,2,1] f,
    ie [4,2] f⟩

def Gamma.disc (g : Gamma) : ℤ := g.b ^ 2 - 4 * g.a * g.c

abbrev Pol := Polynomial ℤ
local notation "X₀" => (Polynomial.X : Pol)

def Gamma.expand (g : Gamma) : Pol :=
  Polynomial.C g.a * (1 + X₀)^4 +
  Polynomial.C g.b * X₀ * (1 + X₀)^2 + Polynomial.C g.c * X₀^2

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

/-- The stage-2 incidence inverse, independent of the flag census. -/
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
    first | exact finrank_span_singleton F hv0 | exact finrank_span_singleton hv0 | exact?
  have hI : U ⊓ T = ⊥ := by
    refine le_antisymm ?_ bot_le
    intro x hx
    have hu : x ∈ U := hx.1
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
      (show x ∈ Submodule.span F ({v} : Set W) from hx.2)
    have he : a • v = x := by first | exact ha | exact ha.symm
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

private def chooseFast (n k : ℕ) := n.descFactorial k / k.factorial

private theorem choose_fast (n k : ℕ) : n.choose k = chooseFast n k := by
  unfold chooseFast
  exact Nat.choose_eq_descFactorial_div_factorial ..

private def members {T : Type*} [Fintype T] (A : Set T) : Finset T := by
  classical exact A.toFinset

@[simp] private theorem mem_members {T : Type*} [Fintype T] {A : Set T} {x : T} :
    x ∈ members A ↔ x ∈ A := by classical simp [members]

@[simp] private theorem coe_members {T : Type*} [Fintype T] (A : Set T) :
    (members A : Set T) = A := Set.ext fun _ => mem_members

@[simp] private theorem members_coe {T : Type*} [Fintype T] (a : Finset T) :
    members (a : Set T) = a := Finset.ext fun _ => mem_members

private theorem members_card {T : Type*} [Fintype T] (A : Set T) :
    (members A).card = A.ncard := by
  calc
    _ = (↑(members A) : Set T).ncard := (Set.ncard_coe_finset _).symm
    _ = _ := congrArg Set.ncard (coe_members A)

private theorem subset_count {T : Type*} [Fintype T] (A : Set T) (j : ℕ) :
    Nat.card {B : Set T // B ⊆ A ∧ B.ncard = j} = chooseFast A.ncard j := by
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
      right_inv := fun b => Subtype.ext (members_coe b.val) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    show S = (members A).powersetCard j from rfl, Finset.card_powersetCard,
    members_card, choose_fast]

abbrev F := ZMod 17
private instance prime17 : Fact (Nat.Prime 17) := ⟨by decide⟩

section Geometry

variable (K : Type) [Field K] [Algebra F K] [CharP K 17]

abbrev Box := Submodule F (K × K) × Set K
abbrev Params := K × K × K × K

def wt (x : Box K) := Module.finrank F x.1 + x.2.ncard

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

private def graph (c : Params K) : K →ₗ[F] K × K :=
  (LinearMap.id : K →ₗ[F] K).prod
    (c.2.1 • (LinearMap.id : K →ₗ[F] K) + c.2.2.1 • powerMap K 1 +
      c.2.2.2 • powerMap K 2 + c.1 • powerMap K 3)

def block (c : Params K) : Box K := ((graph K c).range, {c.1})

private def poly (c : Params K) : Polynomial K :=
  Polynomial.monomial 1 c.2.1 + Polynomial.monomial 17 c.2.2.1 +
  Polynomial.monomial (17^2) c.2.2.2 + Polynomial.monomial (17^3) c.1

private theorem graph_apply (c : Params K) (x : K) :
    graph K c x = (x, (poly K c).eval x) := by
  change (x, c.2.1*x + c.2.2.1*x^(17^1 : ℕ) +
    c.2.2.2*x^(17^2 : ℕ) + c.1*x^(17^3 : ℕ)) = _
  simp [poly, Polynomial.eval_monomial]

private theorem value_of_mem (c : Params K) {z : K × K} (hz : z ∈ (block K c).1) :
    z.2 = (poly K c).eval z.1 := by
  obtain ⟨x, hx⟩ := hz
  rw [graph_apply] at hx
  rw [← hx]

private theorem block_dim (c : Params K) :
    Module.finrank F (block K c).1 = Module.finrank F K := by
  have hi : Function.Injective (graph K c) := fun _ _ he => congrArg Prod.fst he
  exact (LinearEquiv.ofInjective _ hi).finrank_eq.symm

def generator (x : Box K) : Prop :=
  wt K x < 4 ∨ (wt K x = 4 ∧ ¬ ∃ c, x ≤ block K c) ∨ ∃ c, x = block K c

end Geometry

section Closure

variable {D : Type*} [CompleteLattice D]

def hull (G : D → Prop) (x : D) : D := sInf {z | G z ∧ x ≤ z}

private theorem extensive (G : D → Prop) (x : D) : x ≤ hull G x :=
  le_sInf fun _ hz => hz.2

private theorem hull_le {G : D → Prop} {x z : D} (hz : G z) (h : x ≤ z) :
    hull G x ≤ z :=
  sInf_le (show z ∈ {v | G v ∧ x ≤ v} from ⟨hz,h⟩)

private theorem hull_mono (G : D → Prop) {x y : D} (h : x ≤ y) :
    hull G x ≤ hull G y := le_sInf fun _ hz => hull_le hz.1 (h.trans hz.2)

private theorem hull_idem (G : D → Prop) (x : D) :
    hull G (hull G x) = hull G x :=
  le_antisymm (le_sInf fun _ hz => hull_le hz.1 (hull_le hz.1 hz.2)) (extensive G _)

private theorem closed_gen {G : D → Prop} {x : D} (hx : G x) : hull G x = x :=
  le_antisymm (hull_le hx le_rfl) (extensive G x)

abbrev Closed (G : D → Prop) := {x : D // hull G x = x}

private def closedInf (G : D → Prop) (S : Set (Closed G)) : Closed G := by
  let T := (fun z : Closed G => z.val) '' S
  refine ⟨sInf T, le_antisymm ?_ (extensive G _)⟩
  apply le_sInf
  rintro _ ⟨z,hz,rfl⟩
  exact (hull_mono G (sInf_le (show z.val ∈ T from ⟨z,hz,rfl⟩))).trans_eq z.2

private theorem closedInf_glb (G : D → Prop) (S : Set (Closed G)) :
    IsGLB S (closedInf G S) := by
  constructor
  · intro z hz
    change sInf ((fun w : Closed G => w.val) '' S) ≤ z.val
    exact sInf_le ⟨z,hz,rfl⟩
  · intro z hz
    change z.val ≤ sInf ((fun w : Closed G => w.val) '' S)
    apply le_sInf
    rintro _ ⟨w,hw,rfl⟩
    exact hz hw

instance closedLattice (G : D → Prop) : CompleteLattice (Closed G) := by
  letI : InfSet (Closed G) := ⟨closedInf G⟩
  exact completeLatticeOfInf (Closed G) fun S => closedInf_glb G S

end Closure

section Family

variable (K : Type) [Field K] [Algebra F K] [CharP K 17]

abbrev Flat := Closed (generator K)

def roof : Flat K := ⟨⊤, top_unique (extensive _ _)⟩

private theorem top_eq_roof : (⊤ : Flat K) = roof K :=
  le_antisymm (show (⊤ : Flat K).val ≤ (⊤ : Box K) from le_top) le_top

def rk (x : Flat K) : ℕ := by
  classical exact if x.val = ⊤ then 5 else min 4 (wt K x.val)

private def lowFlat (x : Box K) (h : wt K x < 4) : Flat K :=
  ⟨x, closed_gen (G := generator K) (Or.inl h)⟩

private def blockFlat (c : Params K) : Flat K :=
  ⟨block K c, closed_gen (G := generator K) (Or.inr (Or.inr ⟨c,rfl⟩))⟩

variable [Fintype K] [FiniteDimensional F K]

private theorem wt_strict : StrictMono (wt K) := by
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

private theorem poly_inj : Function.Injective (poly K) := by
  intro c d h
  have get (i : ℕ) := congrArg (fun f : Polynomial K => f.coeff i) h
  have ha := get (17^3)
  have hu := get 1
  have hv := get 17
  have hw := get (17^2)
  norm_num [poly, Polynomial.coeff_monomial] at ha hu hv hw
  exact Prod.ext ha (Prod.ext hu (Prod.ext hv hw))

private theorem common_weight {c d : Params K} (hne : c ≠ d) {x : Box K}
    (hc : x ≤ block K c) (hd : x ≤ block K d) : wt K x ≤ 3 := by
  classical
  let f := poly K c - poly K d
  have hf : f ≠ 0 := sub_ne_zero.mpr (fun h => hne (poly_inj K h))
  let p : x.1 → K := fun z => z.val.1
  have yc (z : x.1) : z.val.2 = (poly K c).eval (p z) := value_of_mem K c (hc.1 z.2)
  have yd (z : x.1) : z.val.2 = (poly K d).eval (p z) := value_of_mem K d (hd.1 z.2)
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
  have deg (k : ℕ) (hk : 17^2 ≤ 17^k) (ha : 17^3 ≤ 17^k ∨ c.1 = d.1) :
      f.natDegree ≤ 17^k := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    have h1 : 1 ≠ n := by omega
    have h2 : 17 ≠ n := by omega
    have h3 : 17^2 ≠ n := by omega
    rcases ha with h | h
    · have h4 : 17^3 ≠ n := by omega
      simp only [f, poly, Polynomial.coeff_sub, Polynomial.coeff_add,
        Polynomial.coeff_monomial, if_neg h1, if_neg h2, if_neg h3, if_neg h4,
        add_zero, sub_self]
    · simp only [f, poly, Polynomial.coeff_sub, Polynomial.coeff_add,
        Polynomial.coeff_monomial, if_neg h1, if_neg h2, if_neg h3, h,
        add_zero, zero_add, sub_self]
  change Module.finrank F x.1 + x.2.ncard ≤ 3
  by_cases ha : c.1 = d.1
  · have h2 := dim 2 (deg 2 le_rfl (Or.inr ha))
    have h1 := Set.ncard_le_ncard (show x.2 ⊆ {c.1} from hc.2)
    rw [Set.ncard_singleton] at h1
    omega
  · have h3 := dim 3 (deg 3 (by decide) (Or.inl le_rfl))
    have he : x.2 = ∅ := by
      ext t
      constructor
      · intro ht
        exact (ha ((show t = c.1 from hc.2 ht).symm.trans
          (show t = d.1 from hd.2 ht))).elim
      · exact fun ht => False.elim ht
    simpa [he] using h3

private theorem flat_cases (x : Flat K) : x.val = ⊤ ∨ generator K x.val := by
  classical
  by_cases hg : generator K x.val
  · exact Or.inr hg
  have hl : ¬ wt K x.val < 4 := fun h => hg (Or.inl h)
  have above (z : Box K) (hz : generator K z) (hle : x.val ≤ z) :
      ∃ c, z = block K c := by
    rcases hz with h | h | h
    · have := (wt_strict K).monotone hle
      omega
    · by_cases he : x.val = z
      · exact (hg (he.symm ▸ (show generator K z from Or.inr (Or.inl h)))).elim
      · have := wt_strict K (lt_of_le_of_ne hle he)
        have := h.1
        omega
    · exact h
  by_cases hex : ∃ c, x.val ≤ block K c
  · obtain ⟨c,hc⟩ := hex
    have he : x.val = block K c := by
      apply le_antisymm hc
      calc
        block K c ≤ hull (generator K) x.val := by
          apply le_sInf
          intro z hz
          obtain ⟨d,rfl⟩ := above z hz.1 hz.2
          have hcd : c = d := by
            by_contra hn
            have := common_weight K hn hc hz.2
            omega
          rw [hcd]
        _ = x.val := x.2
    exact Or.inr (Or.inr (Or.inr ⟨c,he⟩))
  · left
    apply top_unique
    calc
      ⊤ ≤ hull (generator K) x.val := by
        apply le_sInf
        intro z hz
        obtain ⟨c,rfl⟩ := above z hz.1 hz.2
        exact (hex ⟨c,hz.2⟩).elim
      _ = x.val := x.2

variable (hd : Module.finrank F K = 4)
include hd

private theorem cardK : Fintype.card K = 17^4 := by
  simpa only [ZMod.card, hd] using
    (Module.card_eq_pow_finrank : Fintype.card K = Fintype.card F ^ Module.finrank F K)

private theorem params_card : Nat.card (Params K) = 17^16 := by
  simp only [Params, Nat.card_eq_fintype_card, Fintype.card_prod, cardK K hd]
  decide

private theorem top_dim : Module.finrank F (⊤ : Box K).1 = 8 := by
  change Module.finrank F (⊤ : Submodule F (K × K)) = 8
  simp [Module.finrank_prod, hd]

private theorem top_aux : (⊤ : Box K).2.ncard = 17^4 := by
  change (Set.univ : Set K).ncard = _
  simpa [Nat.card_eq_fintype_card] using cardK K hd

private theorem top_large : 5 < wt K (⊤ : Box K) := by
  rw [wt, top_dim K hd, top_aux K hd]
  decide

private theorem block_weight (c : Params K) : wt K (block K c) = 5 := by
  change Module.finrank F (block K c).1 + ({c.1} : Set K).ncard = 5
  rw [block_dim, hd, Set.ncard_singleton]

private theorem low_rank {s : ℕ} (hs : s < 4) (x : Flat K) :
    rk K x = s ↔ wt K x.val = s := by
  classical
  have ht := top_large K hd
  by_cases hx : x.val = ⊤
  · rw [rk, if_pos hx, hx]
    omega
  · rw [rk, if_neg hx]
    omega

private theorem block_rank (c : Params K) : rk K (blockFlat K c) = 4 := by
  classical
  have h := block_weight K hd c
  have ht := top_large K hd
  have hn : (blockFlat K c).val ≠ ⊤ := by
    change block K c ≠ ⊤
    intro he
    rw [he] at h
    omega
  rw [rk, if_neg hn]
  change min 4 (wt K (block K c)) = 4
  rw [h]
  decide

private theorem block_inj : Function.Injective (blockFlat K) := by
  intro c d h
  have he : block K c = block K d := congrArg Subtype.val h
  by_contra hn
  have hh := common_weight K hn (le_refl (block K c)) he.le
  rw [block_weight K hd] at hh
  omega

private theorem rank_four (x : Flat K) :
    rk K x = 4 ↔
      (wt K x.val = 4 ∧ ¬ ∃ c, x.val ≤ block K c) ∨ ∃ c, x.val = block K c := by
  classical
  constructor
  · intro hx
    rcases flat_cases K x with he | hl | ho | hb
    · simp [rk, he] at hx
    · have hh := (low_rank K hd hl x).mpr rfl
      omega
    · exact Or.inl ho
    · exact Or.inr hb
  · rintro (⟨hw,_⟩ | ⟨c,hc⟩)
    · have ht := top_large K hd
      have hn : x.val ≠ ⊤ := fun he => by rw [he] at hw; omega
      simp [rk, hn, hw]
    · have he : x = blockFlat K c := Subtype.ext hc
      rw [he, block_rank K hd]

theorem ranked : rk K ⊥ = 0 ∧ StrictMono (rk K) ∧ rk K ⊤ = 5 := by
  classical
  have hbot : wt K (⊥ : Box K) = 0 := by
    change Module.finrank F (⊥ : Submodule F (K × K)) + (∅ : Set K).ncard = 0
    simp
  let b := lowFlat K (⊥ : Box K) (show wt K ⊥ < 4 by omega)
  have eb : (⊥ : Flat K) = b := le_antisymm bot_le
    (show (⊥ : Box K) ≤ (⊥ : Flat K).val from bot_le)
  refine ⟨(low_rank K hd (by decide) _).mpr (by rw [eb]; exact hbot), ?_, ?_⟩
  · intro x y h
    have hw := wt_strict K (show x.val < y.val from h)
    have nx : x.val ≠ ⊤ := fun he => h.not_ge (show y.val ≤ x.val by rw [he]; exact le_top)
    by_cases hy : y.val = ⊤
    · simp only [rk, if_neg nx, if_pos hy]
      omega
    · simp only [rk, if_neg nx, if_neg hy]
      suffices hh : wt K x.val < 4 by omega
      by_contra! hh
      rcases flat_cases K y with he | hl | ho | ⟨d,hd'⟩
      · exact hy he
      · omega
      · have := ho.1
        omega
      · have hxd : x.val ≤ block K d := hd' ▸ (show x.val ≤ y.val from h.le)
        rcases flat_cases K x with he | hl | ho | ⟨c,hc⟩
        · exact nx he
        · omega
        · exact ho.2 ⟨d,hxd⟩
        · rw [hc, hd', block_weight K hd, block_weight K hd] at hw
          omega
  · have he : (⊤ : Flat K).val = (⊤ : Box K) :=
      congrArg Subtype.val (top_eq_roof K)
    rw [rk, if_pos he]

end Family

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

section Counts

variable (K : Type) [Field K] [Algebra F K] [CharP K 17]
  [Fintype K] [FiniteDimensional F K]

abbrev Cell (i j : ℕ) :=
  {x : Box K // Module.finrank F x.1 = i ∧ x.2.ncard = j}

abbrev Below (z : Box K) (i j : ℕ) := {x : Cell K i j // x.val ≤ z}

private theorem below_count (z : Box K) (i j : ℕ) :
    Nat.card (Below K z i j) =
      gauss 17 (Module.finrank F z.1) i * chooseFast z.2.ncard j := by
  let e : Below K z i j ≃ SubBelow z.1 i × {A : Set K // A ⊆ z.2 ∧ A.ncard = j} :=
    { toFun := fun x => (⟨x.val.val.1, x.2.1, x.val.2.1⟩, ⟨x.val.val.2, x.2.2, x.val.2.2⟩)
      invFun := fun ⟨U,A⟩ => ⟨⟨(U.val,A.val), U.2.2, A.2.2⟩, U.2.1, A.2.1⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [Nat.card_congr e, Nat.card_prod, subspace_count, subset_count, ZMod.card]

variable (hd : Module.finrank F K = 4)
include hd

private def lowLayer {s : ℕ} (hs : s < 4) (z : Flat K) :
    (Σ i : Fin (s+1), Below K z.val i (s-i.val)) ≃ Layer (rk K) z s where
  toFun b :=
    let x := b.2.val.val
    have hw : wt K x = s := by
      change Module.finrank F b.2.val.val.1 + b.2.val.val.2.ncard = s
      rw [b.2.val.2.1, b.2.val.2.2]
      have := b.1.isLt
      omega
    let y := lowFlat K x (hw.trans_lt hs)
    ⟨y, b.2.2, (low_rank K hd hs y).mpr hw⟩
  invFun l := by
    let x := l.val.val
    have hw : Module.finrank F x.1 + x.2.ncard = s := (low_rank K hd hs l.val).mp l.2.2
    exact ⟨⟨Module.finrank F x.1, by omega⟩, ⟨x,rfl,by dsimp only; omega⟩, l.2.1⟩
  left_inv := by
    rintro ⟨⟨i,hi⟩, ⟨x,hU,hA⟩, hle⟩
    change Module.finrank F x.1 = i at hU
    subst i
    rfl
  right_inv _ := rfl

private theorem prefix_count (rs : List ℕ) (hr : ∀ i ∈ rs, i < 4) (z : Flat K) :
    flags (rk K) rs z = ways rs (Module.finrank F z.val.1) z.val.2.ncard := by
  induction rs generalizing z with
  | nil => rfl
  | cons s rs ih =>
    have hs := hr s (by simp)
    have ht : ∀ t ∈ rs, t < 4 := fun t h => hr t (List.mem_cons_of_mem _ h)
    let e := lowLayer K hd hs z
    calc
      _ = ∑ i : Fin (s+1), Nat.card (Below K z.val i (s-i.val)) * ways rs i (s-i.val) := by
        apply grouped e
        intro i b
        have hU : Module.finrank F (e ⟨i,b⟩).val.val.1 = i.val := b.val.2.1
        have hA : (e ⟨i,b⟩).val.val.2.ncard = s-i.val := b.val.2.2
        exact (ih ht _).trans (congrArg₂ (ways rs) hU hA)
      _ = _ := by simp only [ways, below_count]

theorem low_flag_count (rs : List ℕ) (hr : ∀ i ∈ rs, i < 4) :
    flags (rk K) rs ⊤ = ways rs 8 (17^4) := by
  rw [top_eq_roof, prefix_count K hd rs hr]
  exact congrArg₂ (ways rs) (top_dim K hd) (top_aux K hd)

private def capturedEquiv (i j : ℕ) (hij : i+j = 4) :
    (Σ c : Params K, Below K (block K c) i j) ≃
      {x : Cell K i j // ∃ c, x.val ≤ block K c} := by
  let f : (Σ c : Params K, Below K (block K c) i j) →
      {x : Cell K i j // ∃ c, x.val ≤ block K c} :=
    fun s => ⟨s.2.val, s.1, s.2.2⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨c,x,hx⟩ ⟨d,y,hy⟩ he
    have ex : x = y := congrArg Subtype.val he
    subst y
    have ec : c = d := by
      by_contra hn
      have hh := common_weight K hn hx hy
      rw [wt, x.2.1, x.2.2, hij] at hh
      omega
    subst d
    rfl
  · rintro ⟨x,c,hc⟩
    exact ⟨⟨c,x,hc⟩,rfl⟩

abbrev Old (i j : ℕ) := {x : Cell K i j // ¬ ∃ c, x.val ≤ block K c}

private def oldWays (i j : ℕ) : ℕ :=
  gauss 17 8 i * chooseFast (17^4) j - 17^16 * (gauss 17 4 i * chooseFast 1 j)

private theorem old_count (i j : ℕ) (hij : i+j = 4) :
    Nat.card (Old K i j) = oldWays i j := by
  let e : Cell K i j ≃ Below K (⊤ : Box K) i j :=
    { toFun := fun x => ⟨x,le_top⟩
      invFun := Subtype.val
      left_inv _ := rfl
      right_inv _ := rfl }
  have h := (Nat.card_congr e).trans (below_count K (⊤ : Box K) i j)
  rw [top_dim K hd, top_aux K hd] at h
  have bad : Nat.card {x : Cell K i j // ∃ c, x.val ≤ block K c} =
      17^16 * (gauss 17 4 i * chooseFast 1 j) := by
    rw [← Nat.card_congr (capturedEquiv K i j hij), ← params_card K hd]
    apply uniform_card
    intro c
    rw [below_count, block_dim, hd]
    change _ * chooseFast ({c.1} : Set K).ncard j = _
    rw [Set.ncard_singleton]
  exact (complement_count (fun x : Cell K i j => ∃ c, x.val ≤ block K c)).trans
    (by rw [h,bad] <;> rfl)

private abbrev Row : Option (Fin 5) → Type
  | none => Params K
  | some i => Old K i (4-i.val)

private def headMap : (Σ k, Row K k) → Layer (rk K) (roof K) 4
  | ⟨none,c⟩ => ⟨blockFlat K c, show block K c ≤ ⊤ from le_top, block_rank K hd c⟩
  | ⟨some i,x⟩ => by
    have hw : wt K x.val.val = 4 := by
      rw [wt, x.val.2.1, x.val.2.2]
      have := i.isLt
      omega
    let y : Flat K := ⟨x.val.val,
      closed_gen (G := generator K) (Or.inr (Or.inl ⟨hw,x.2⟩))⟩
    exact ⟨y, show y.val ≤ ⊤ from le_top, (rank_four K hd y).mpr (Or.inl ⟨hw,x.2⟩)⟩

private def headEquiv : (Σ k, Row K k) ≃ Layer (rk K) (roof K) 4 := by
  apply Equiv.ofBijective (headMap K hd)
  constructor
  · rintro ⟨k,x⟩ ⟨l,y⟩ he
    have hv := congrArg (fun h : Layer (rk K) (roof K) 4 => h.val.val) he
    cases k with
    | none =>
      cases l with
      | none =>
        have hb : blockFlat K x = blockFlat K y := Subtype.ext hv
        exact congrArg (fun c : Params K => Sigma.mk (β := Row K) none c) (block_inj K hd hb)
      | some j =>
        change block K x = y.val.val at hv
        exact (y.2 ⟨x,hv.symm.le⟩).elim
    | some i =>
      cases l with
      | none =>
        change x.val.val = block K y at hv
        exact (x.2 ⟨y,hv.le⟩).elim
      | some j =>
        change x.val.val = y.val.val at hv
        have hij : i = j := Fin.ext <| x.val.2.1.symm.trans
          ((congrArg (fun z : Box K => Module.finrank F z.1) hv).trans y.val.2.1)
        subst j
        exact congrArg (fun b : Old K i (4-i.val) => Sigma.mk (β := Row K) (some i) b)
          (Subtype.ext (Subtype.ext hv))
  · rintro ⟨x,_,hr⟩
    rcases (rank_four K hd x).mp hr with ⟨hw,hn⟩ | ⟨c,hc⟩
    · change Module.finrank F x.val.1 + x.val.2.ncard = 4 at hw
      let i : Fin 5 := ⟨Module.finrank F x.val.1, by omega⟩
      let b : Old K i (4-i.val) := ⟨⟨x.val,rfl,by dsimp [i]; omega⟩,hn⟩
      exact ⟨⟨some i,b⟩,Subtype.ext (Subtype.ext rfl)⟩
    · exact ⟨⟨none,c⟩,Subtype.ext (Subtype.ext hc.symm)⟩

private def highWays (rs : List ℕ) : ℕ :=
  17^16 * ways rs 4 1 + ∑ i : Fin 5, oldWays i (4-i.val) * ways rs i (4-i.val)

theorem hyperplane_flag_count (rs : List ℕ) (hr : ∀ i ∈ rs, i < 4) :
    flags (rk K) (4 :: rs) ⊤ = highWays rs := by
  classical
  letI (k : Option (Fin 5)) : Finite (Row K k) := by
    cases k <;> dsimp only [Row] <;> infer_instance
  let e := headEquiv K hd
  let a : Option (Fin 5) → ℕ := fun
    | none => ways rs 4 1
    | some i => ways rs i (4-i.val)
  have h := grouped (rs := rs) e a (by
    intro k b
    have H := prefix_count K hd rs hr (e ⟨k,b⟩).val
    cases k with
    | none =>
      change Params K at b
      have hU : Module.finrank F (e ⟨none,b⟩).val.val.1 = 4 := (block_dim K b).trans hd
      have hA : (e ⟨none,b⟩).val.val.2.ncard = 1 := Set.ncard_singleton b.1
      exact H.trans (congrArg₂ (ways rs) hU hA)
    | some i =>
      have hU : Module.finrank F (e ⟨some i,b⟩).val.val.1 = i.val := b.val.2.1
      have hA : (e ⟨some i,b⟩).val.val.2.ncard = 4-i.val := b.val.2.2
      exact H.trans (congrArg₂ (ways rs) hU hA))
  have hn : Nat.card (Row K none) = 17^16 := params_card K hd
  have hs (i : Fin 5) : Nat.card (Row K (some i)) = oldWays i (4-i.val) :=
    old_count K hd i.val (4-i.val) (by have := i.isLt; omega)
  rw [top_eq_roof]
  simpa only [Fintype.sum_option, hn, hs, a, highWays, Nat.add_comm] using h

end Counts

def actual (K : Type) [Field K] [Algebra F K] [CharP K 17] [Fintype K]
    (s : List ℕ) : ℤ := flags (rk K) s ⊤

theorem quartic_certificate (K : Type) [Field K] [Algebra F K] [CharP K 17]
    [Fintype K] [FiniteDimensional F K] (hd : Module.finrank F K = 4) :
    dualChow (rk K) = (gamma (actual K)).expand ∧ (gamma (actual K)).disc < 0 := by
  obtain ⟨hb,_,ht⟩ := ranked K hd
  refine ⟨rankFive (rk K) hb ht, ?_⟩
  have lo (s : List ℕ) (hs : s.all (fun i => decide (i < 4)) = true) :
      actual K s = (ways s 8 (17^4) : ℤ) := by
    exact congrArg Int.ofNat (low_flag_count K hd s (by simpa using hs))
  have hi (s : List ℕ) (hs : s.all (fun i => decide (i < 4)) = true) :
      actual K (4 :: s) = (highWays s : ℤ) := by
    exact congrArg Int.ofNat (hyperplane_flag_count K hd s (by simpa using hs))
  simp (disch := decide) only [Gamma.disc, gamma, ie, hi, lo]
  decide +kernel

abbrev K17 := GaloisField 17 4

noncomputable instance fieldEnumeration : Fintype K17 := Fintype.ofFinite _

private theorem degree17 : Module.finrank F K17 = 4 := by
  apply GaloisField.finrank <;> norm_num

/-- Projective points of the geometric summand, and the disjoint auxiliary labels. -/
abbrev Ground (k T : Type*) [Field k] [Field T] [Algebra k T] :=
  {U : Submodule k (T × T) // Module.finrank k U = 1} ⊕ T

abbrev E17 := Ground F K17

private def atomBox : E17 → Box K17
  | .inl L => (L.val, ∅)
  | .inr a => (⊥, {a})

private def support (b : Box K17) : Set E17 := {p | atomBox p ≤ b}

private def boxSpan (X : Set E17) : Box K17 := sSup (atomBox '' X)

private theorem atom_le_span {X : Set E17} {p : E17} (hp : p ∈ X) :
    atomBox p ≤ boxSpan X :=
  le_sSup (show atomBox p ∈ atomBox '' X from ⟨p,hp,rfl⟩)

private theorem boxGC (X : Set E17) (b : Box K17) :
    boxSpan X ≤ b ↔ X ⊆ support b := by
  constructor
  · intro h p hp
    exact (atom_le_span hp).trans h
  · intro h
    apply sSup_le
    rintro _ ⟨p,hp,rfl⟩
    exact h hp

private theorem boxSpan_support (b : Box K17) : boxSpan (support b) = b := by
  refine le_antisymm ((boxGC _ _).2 le_rfl) ⟨?_, ?_⟩
  · intro v hv
    by_cases hz : v = 0
    · exact hz ▸ (boxSpan (support b)).1.zero_mem
    let U := Submodule.span F ({v} : Set (K17 × K17))
    have hd : Module.finrank F U = 1 := by
      first | exact finrank_span_singleton hz | exact finrank_span_singleton F hz
    let p : E17 := .inl ⟨U,hd⟩
    have hp : p ∈ support b :=
      ⟨Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv), Set.empty_subset _⟩
    have hU : U ≤ (boxSpan (support b)).1 := (atom_le_span hp).1
    exact hU (Submodule.subset_span (Set.mem_singleton v))
  · intro a ha
    have hp : (Sum.inr a : E17) ∈ support b :=
      ⟨bot_le, Set.singleton_subset_iff.mpr ha⟩
    exact (atom_le_span hp).2 (Set.mem_singleton a)

private def spanF (X : Set E17) : Flat K17 :=
  ⟨hull (generator K17) (boxSpan X), hull_idem _ _⟩

private def pts (x : Flat K17) : Set E17 := support x.val

private theorem spanGC (X : Set E17) (y : Flat K17) :
    spanF X ≤ y ↔ X ⊆ pts y := by
  constructor
  · intro h
    exact (boxGC _ _).1 ((extensive _ _).trans (show (spanF X).val ≤ y.val from h))
  · intro h
    exact (hull_mono _ ((boxGC _ _).2 h)).trans_eq y.2

private theorem span_pts (y : Flat K17) : spanF (pts y) = y := by
  apply Subtype.ext
  change hull _ (boxSpan (support y.val)) = y.val
  rw [boxSpan_support, y.2]

private theorem self_pts (X : Set E17) : X ⊆ pts (spanF X) :=
  (spanGC _ _).1 le_rfl

private theorem spanF_mono : Monotone spanF :=
  fun _ Y h => (spanGC _ _).2 (h.trans (self_pts Y))

private theorem span_empty : spanF ∅ = ⊥ :=
  bot_unique ((spanGC _ _).2 (Set.empty_subset _))

private theorem span_univ : spanF Set.univ = ⊤ := by
  apply top_unique
  calc
    ⊤ = spanF (pts ⊤) := (span_pts _).symm
    _ ≤ _ := spanF_mono (Set.subset_univ _)

private def ρ (X : Set E17) : ℕ := rk K17 (spanF X)

private theorem strict17 : StrictMono (rk K17) := (ranked K17 degree17).2.1

private theorem ρ_mono : Monotone ρ := strict17.monotone.comp spanF_mono

private theorem ρ_empty : ρ ∅ = 0 := by
  rw [ρ, span_empty, (ranked K17 degree17).1]

private theorem ρ_univ : ρ Set.univ = 5 := by
  rw [ρ, span_univ, (ranked K17 degree17).2.2]

private theorem small_bound (b : Box K17) (hw : wt K17 b ≤ 4) :
    ∃ y : Flat K17, b ≤ y.val ∧ rk K17 y ≤ wt K17 b := by
  classical
  rcases lt_or_eq_of_le hw with hl | h4
  · let y := lowFlat K17 b hl
    exact ⟨y,le_rfl,((low_rank K17 degree17 hl y).2 rfl).le⟩
  · by_cases hc : ∃ c, b ≤ block K17 c
    · obtain ⟨c,hc⟩ := hc
      exact ⟨blockFlat K17 c,hc,by rw [block_rank K17 degree17, h4]⟩
    · let y : Flat K17 :=
        ⟨b,closed_gen (G := generator K17) (Or.inr (Or.inl ⟨h4,hc⟩))⟩
      have hy : rk K17 y = 4 := (rank_four K17 degree17 y).2 (Or.inl ⟨h4,hc⟩)
      exact ⟨y,le_rfl,hy.le.trans h4.ge⟩

private theorem wt_adjoin (b : Box K17) (p : E17) :
    wt K17 (b ⊔ atomBox p) ≤ wt K17 b + 1 := by
  cases p with
  | inl U =>
    change Module.finrank F ↥(b.1 ⊔ U.val) + (b.2 ∪ ∅).ncard ≤
      Module.finrank F b.1 + b.2.ncard + 1
    rw [Set.union_empty]
    have h := Submodule.finrank_sup_add_finrank_inf_eq b.1 U.val
    rw [U.2] at h
    omega
  | inr a =>
    change Module.finrank F ↥(b.1 ⊔ (⊥ : Submodule F (K17 × K17))) +
      (b.2 ∪ {a}).ncard ≤ Module.finrank F b.1 + b.2.ncard + 1
    rw [sup_bot_eq]
    have h : (b.2 ∪ {a}).ncard ≤ b.2.ncard + ({a} : Set K17).ncard := by
      first | exact Set.ncard_union_le .. | exact?
    rw [Set.ncard_singleton] at h
    omega

/-- A weight-four box absorbed by a block still has rank four, not five. -/
private theorem ρ_insert_le (X : Set E17) (p : E17) :
    ρ (insert p X) ≤ ρ X + 1 := by
  let x := spanF X
  by_cases hl : rk K17 x < 4
  · have hx : wt K17 x.val = rk K17 x := (low_rank K17 degree17 hl x).1 rfl
    let b := x.val ⊔ atomBox p
    have hw : wt K17 b ≤ rk K17 x + 1 := (wt_adjoin x.val p).trans_eq (by rw [hx])
    obtain ⟨y,hby,hy⟩ := small_bound b (by omega)
    have h : insert p X ⊆ pts y := by
      intro a ha
      rcases Set.mem_insert_iff.mp ha with rfl | ha
      · exact (le_sup_right : atomBox p ≤ b).trans hby
      · exact (show atomBox a ≤ x.val from self_pts X ha).trans
          ((le_sup_left : x.val ≤ b).trans hby)
    exact (strict17.monotone ((spanGC _ _).2 h)).trans (hy.trans hw)
  · have h := (ρ_mono (Set.subset_univ (insert p X))).trans_eq ρ_univ
    change ρ (insert p X) ≤ rk K17 x + 1
    omega

private theorem ρ_insert_fresh {I : Set E17} {a : E17} (h : a ∉ pts (spanF I)) :
    ρ (insert a I) = ρ I + 1 := by
  have hlt : spanF I < spanF (insert a I) :=
    lt_of_le_not_ge (spanF_mono (Set.subset_insert _ _))
      (fun he => h ((spanGC _ _).1 he (Set.mem_insert _ _)))
  have hl : ρ I < ρ (insert a I) := strict17 hlt
  have := ρ_insert_le I a
  omega

private def Independent (I : Set E17) : Prop := ρ I = I.ncard

private theorem ins_card {I : Set E17} {a : E17} (ha : a ∉ I) :
    (insert a I).ncard = I.ncard + 1 := by
  first
  | exact Set.ncard_insert_of_notMem ha
  | exact Set.ncard_insert_of_not_mem ha
  | exact?

private theorem budget {I J : Set E17} (h : I ⊆ J) :
    ρ J + I.ncard ≤ ρ I + J.ncard := by
  classical
  have aux (s : Finset E17) :
      ρ (I ∪ ↑s) + I.ncard ≤ ρ I + (I ∪ ↑s).ncard := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s _ ih =>
      have e : I ∪ (↑(insert a s) : Set E17) = insert a (I ∪ ↑s) := by
        ext t
        simp only [Set.mem_union, Finset.mem_coe, Finset.mem_insert, Set.mem_insert_iff]
        tauto
      rw [e]
      by_cases ha : a ∈ I ∪ (s : Set E17)
      · simpa only [Set.insert_eq_of_mem ha] using ih
      · rw [ins_card ha]
        have := ρ_insert_le (I ∪ ↑s) a
        omega
  simpa [Set.union_eq_right.mpr h] using aux J.toFinite.toFinset

private theorem ρ_le_card (I : Set E17) : ρ I ≤ I.ncard := by
  simpa [ρ_empty] using budget (Set.empty_subset I)

private theorem independent_empty : Independent ∅ := by
  simp [Independent, ρ_empty]

private theorem independent_sub {I J : Set E17} (hJ : Independent J) (hs : I ⊆ J) :
    Independent I := by
  have hb := budget hs
  have h := ρ_le_card I
  unfold Independent at hJ ⊢
  omega

private theorem independent_fresh {I : Set E17} {a : E17} (hi : Independent I)
    (ha : a ∉ pts (spanF I)) : Independent (insert a I) := by
  have hn : a ∉ I := fun h => ha (self_pts I h)
  exact (ρ_insert_fresh ha).trans ((congrArg (· + 1) hi).trans (ins_card hn).symm)

private theorem extend_inside (X I : Set E17) (hi : Independent I) (hs : I ⊆ X) :
    ∃ J, I ⊆ J ∧ Independent J ∧ J ⊆ X ∧ spanF J = spanF X := by
  classical
  suffices H : ∀ n : ℕ, ∀ S : Set E17, 5 - ρ S = n → Independent S → S ⊆ X →
      ∃ J, S ⊆ J ∧ Independent J ∧ J ⊆ X ∧ spanF J = spanF X by
    exact H _ I rfl hi hs
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hn hS hSX
    by_cases he : spanF S = spanF X
    · exact ⟨S,le_rfl,hS,hSX,he⟩
    have hns : ¬ X ⊆ pts (spanF S) :=
      fun h => he (le_antisymm (spanF_mono hSX) ((spanGC _ _).2 h))
    obtain ⟨a,ha,hout⟩ := Set.not_subset.mp hns
    have hstep := ρ_insert_fresh hout
    have hbound := (ρ_mono (Set.subset_univ (insert a S))).trans_eq ρ_univ
    have hins : insert a S ⊆ X := Set.insert_subset_iff.mpr ⟨ha,hSX⟩
    obtain ⟨J,hJ,h₁,h₂,h₃⟩ :=
      ih (5 - ρ (insert a S)) (by omega) (insert a S) rfl (independent_fresh hS hout) hins
    exact ⟨J,(Set.subset_insert _ _).trans hJ,h₁,h₂,h₃⟩

private theorem maximal_inside {J X : Set E17} (hJ : Independent J) (hJX : J ⊆ X)
    (he : spanF J = spanF X) : Maximal (fun I => Independent I ∧ I ⊆ X) J := by
  refine ⟨⟨hJ,hJX⟩, ?_⟩
  intro Y hY hle
  have hy : ρ Y ≤ ρ J := (ρ_mono hY.2).trans_eq (congrArg (rk K17) he.symm)
  have hc : Y.ncard ≤ J.ncard := hY.1.ge.trans (hy.trans hJ.le)
  have eqs : J = Y := by first | exact Set.eq_of_subset_of_ncard_le hle hc | exact?
  exact eqs.ge

private theorem maximal_extension {I X : Set E17} (hi : Independent I) (hs : I ⊆ X) :
    ∃ J, I ⊆ J ∧ Maximal (fun S => Independent S ∧ S ⊆ X) J := by
  obtain ⟨J,hIJ,hJ,hJX,he⟩ := extend_inside X I hi hs
  exact ⟨J,hIJ,maximal_inside hJ hJX he⟩

private theorem full_maximal {I : Set E17} (hi : Independent I) (hf : spanF I = ⊤) :
    Maximal Independent I := by
  have hm := maximal_inside hi (Set.subset_univ I) (hf.trans span_univ.symm)
  simpa only [Set.subset_univ, and_true] using hm

private theorem maximal_full {B : Set E17} (hB : Maximal Independent B) : spanF B = ⊤ := by
  obtain ⟨J,hle,hJ,_,he⟩ := extend_inside Set.univ B hB.1 (Set.subset_univ _)
  have hback : J ⊆ B := hB.2 hJ hle
  exact (congrArg spanF (le_antisymm hle hback)).trans (he.trans span_univ)

private theorem augment_of_not_le {I B : Set E17} (hi : Independent I)
    (hn : ¬ spanF B ≤ spanF I) : ∃ a ∈ B \ I, Independent (insert a I) := by
  obtain ⟨a,ha,hout⟩ := Set.not_subset.mp (fun h => hn ((spanGC B (spanF I)).2 h))
  exact ⟨a,⟨ha,fun h => hout (self_pts I h)⟩,independent_fresh hi hout⟩

private theorem augment_maximal {I B : Set E17} (hi : Independent I)
    (hn : ¬ Maximal Independent I) (hb : Maximal Independent B) :
    ∃ a ∈ B \ I, Independent (insert a I) := by
  apply augment_of_not_le hi
  intro h
  rw [maximal_full hb] at h
  exact hn (full_maximal hi (top_unique h))

private theorem augment_card {I B : Set E17} (hi : Independent I) (hb : Independent B)
    (hc : I.ncard < B.ncard) : ∃ a ∈ B \ I, Independent (insert a I) := by
  apply augment_of_not_le hi
  intro h
  exact hc.not_ge (hb.ge.trans ((strict17.monotone h).trans hi.le))

section MatroidConstruction

open Matroid

private def presentation : IndepMatroid E17 := by
  apply IndepMatroid.mk (E := (Set.univ : Set E17)) (Indep := Independent)
  all_goals
    intros
    first
    | exact independent_empty
    | solve_by_elim [independent_sub]
    | solve_by_elim [augment_maximal, augment_card]
    | solve_by_elim [maximal_extension]
    | apply maximal_extension <;> assumption
    | simp_all only [and_comm (a := _ ⊆ _) (b := Independent _)] <;>
        solve_by_elim [maximal_extension]
    | exact Set.subset_univ _
    | trivial
    | exact?

private theorem exists_matroid_indep :
    ∃ M : Matroid E17, M.E = Set.univ ∧ ∀ I, M.Indep I ↔ Independent I := by
  first
  | refine ⟨presentation.matroid,rfl,?_⟩
  | refine ⟨presentation.toMatroid,rfl,?_⟩
  intro I
  change _ ↔ presentation.Indep I
  first
  | rfl
  | exact presentation.matroid_indep_iff
  | exact presentation.matroid_indep_iff I
  | exact?

end MatroidConstruction

abbrev MathlibFlats (M : Matroid E17) := {S : Set E17 // M.IsFlat S}

/-- The isomorphism identifies the actual Mathlib set-rank of every flat,
not just the rank of the whole matroid. -/
theorem matroid_realization :
    ∃ M : Matroid E17, M.E = Set.univ ∧ M.r M.E = 5 ∧
      ∃ e : Flat K17 ≃o MathlibFlats M, ∀ x, M.r (e x).val = rk K17 x := by
  classical
  obtain ⟨M,hE,hind⟩ := exists_matroid_indep
  have ground (X : Set E17) : X ⊆ M.E := hE ▸ Set.subset_univ X
  have basis {I X : Set E17} (hi : Independent I) (hIX : I ⊆ X)
      (hs : spanF I = spanF X) : M.IsBasis I X := by
    have hm : Maximal (fun J => M.Indep J ∧ J ⊆ X) I := by
      simpa only [hind] using maximal_inside hi hIX hs
    have hX := ground X
    have hi' := (hind I).2 hi
    first
    | exact ⟨hm,hX⟩
    | exact ⟨hX,hm⟩
    | exact hm
    | exact?
  have rank_eq (X : Set E17) : M.r X = ρ X := by
    obtain ⟨J,_,hj,hjX,he⟩ := extend_inside X ∅ independent_empty (Set.empty_subset _)
    have hb := basis hj hjX he
    have hc : M.r X = J.ncard := by
      first
      | exact hb.ncard_eq_r.symm
      | exact hb.r_eq_ncard
      | exact hb.card_eq_r.symm
      | exact congrArg ENat.toNat (show M.eR X = J.encard by
          first | exact hb.encard_eq_eR.symm | exact hb.eR_eq_encard | exact?)
      | symm; exact?
    exact hc.trans (hj.symm.trans (congrArg (rk K17) he))
  have closure_eq (X : Set E17) : M.closure X = pts (spanF X) := by
    have hX := ground X
    have hle : X ⊆ M.closure X := by first | exact M.subset_closure X | exact M.subset_closure X hX | exact?
    have hrc : M.r (M.closure X) = M.r X := by
      first
      | exact M.r_closure_eq X
      | exact M.r_closure X
      | solve | simp
      | exact congrArg ENat.toNat (show M.eR (M.closure X) = M.eR X by
          first | exact M.eR_closure_eq X | solve | simp | exact?)
      | exact?
    have he : spanF X = spanF (M.closure X) := by
      by_contra hn
      have hlt : ρ X < ρ (M.closure X) :=
        strict17 (lt_of_le_of_ne (spanF_mono hle) hn)
      rw [← rank_eq, ← rank_eq, hrc] at hlt
      exact (lt_irrefl _ hlt)
    constructor
    · rw [he]
      exact self_pts _
    · obtain ⟨J,_,hJ,hJX,heJ⟩ := extend_inside X ∅ independent_empty (Set.empty_subset _)
      have hb := basis hJ (hJX.trans (self_pts X)) (heJ.trans (span_pts _).symm)
      have hc : pts (spanF X) ⊆ M.closure J := by first | exact hb.subset_closure | exact?
      exact hc.trans (M.closure_mono hJX)
  have hflat (x : Flat K17) : M.IsFlat (pts x) := by
    have he : M.closure (pts x) = pts x := by rw [closure_eq, span_pts]
    rw [← he]
    first | exact M.isFlat_closure _ | exact?
  let e : Flat K17 ≃o MathlibFlats M :=
    { toFun := fun x => ⟨pts x,hflat x⟩
      invFun := fun s => spanF s.val
      left_inv := span_pts
      right_inv := by
        intro s
        apply Subtype.ext
        change pts (spanF s.val) = s.val
        rw [← closure_eq]
        first | exact s.2.closure | exact s.2.closure_eq | exact?
      map_rel_iff' := by
        intro x y
        change pts x ⊆ pts y ↔ x ≤ y
        rw [← spanGC, span_pts] }
  refine ⟨M,hE,(rank_eq _).trans (by rw [hE,ρ_univ]),e,?_⟩
  intro x
  change M.r (pts x) = rk K17 x
  rw [rank_eq, ρ, span_pts]

/-- Evaluate the stage-2 polynomial in lattice coordinates `e`, using the
rank of the corresponding Mathlib flat for every incidence layer. -/
def flatsDualChow (M : Matroid E17) (e : Flat K17 ≃o MathlibFlats M) : Pol :=
  dualChow (fun x => M.r (e x).val)

end Chow17

open Chow17

theorem caiolo_ferroni_hoster_conjecture_false :
    ∃ M : Matroid (Ground (ZMod 17) (GaloisField 17 4)),
      M.E = Set.univ ∧ M.r M.E = 5 ∧
      ∃ e : Flat K17 ≃o MathlibFlats M,
        (∀ x, M.r (e x).val = rk K17 x) ∧
        ∃ g : Gamma, flatsDualChow M e = g.expand ∧ g.disc < 0 := by
  obtain ⟨M,hE,h5,e,he⟩ := matroid_realization
  refine ⟨M,hE,h5,e,he,gamma (actual K17),?_⟩
  unfold flatsDualChow
  rw [show (fun x => M.r (e x).val) = rk K17 from funext he]
  exact quartic_certificate K17 degree17

end

#print axioms Chow17.rankFive
#print axioms Chow17.ranked
#print axioms Chow17.low_flag_count
#print axioms Chow17.hyperplane_flag_count
#print axioms Chow17.quartic_certificate
#print axioms Chow17.matroid_realization
#print axioms caiolo_ferroni_hoster_conjecture_false
```

The target is a rank-five Mathlib matroid at \(q=17\) whose flats have a dual Chow polynomial with negative gamma discriminant; I could not compiler-verify the reconstructed matroid portion here.

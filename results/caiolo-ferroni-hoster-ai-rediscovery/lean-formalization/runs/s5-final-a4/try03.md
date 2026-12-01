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

def gamma (f : List ℕ → ℤ) : Gamma :=
  ⟨ie [4,3,2,1] f, ie [4,3,2] f + ie [4,3,1] f + ie [4,2,1] f,
    ie [4,2] f⟩

def Gamma.disc (g : Gamma) : ℤ := g.b ^ 2 - 4 * g.a * g.c

abbrev Pol := Polynomial ℤ
local notation "X₀" => (Polynomial.X : Pol)

def Gamma.expand (g : Gamma) : Pol :=
  Polynomial.C g.a * (1 + X₀)^4 +
  Polynomial.C g.b * X₀ * (1 + X₀)^2 + Polynomial.C g.c * X₀^2

/- The two registers of the stage-2 incidence inverse. In particular
the polynomial is defined before identifying its gamma expansion. -/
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

private def chooseFast (n k : ℕ) := n.descFactorial k / k.factorial

private theorem choose_fast (n k : ℕ) : n.choose k = chooseFast n k :=
  Nat.choose_eq_descFactorial_div_factorial ..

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

private theorem hull_idem (G : D → Prop) (x : D) : hull G (hull G x) = hull G x :=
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
      actual K s = (ways s 8 (17^4) : ℤ) :=
    congrArg Int.ofNat (low_flag_count K hd s (by simpa using hs))
  have hi (s : List ℕ) (hs : s.all (fun i => decide (i < 4)) = true) :
      actual K (4 :: s) = (highWays s : ℤ) :=
    congrArg Int.ofNat (hyperplane_flag_count K hd s (by simpa using hs))
  simp (disch := decide) only [Gamma.disc, gamma, ie, hi, lo]
  decide +kernel

abbrev K17 := GaloisField 17 4

noncomputable instance fieldEnumeration : Fintype K17 := Fintype.ofFinite _

private theorem degree17 : Module.finrank F K17 = 4 := by
  apply GaloisField.finrank <;> norm_num

abbrev Chart (k : Type*) := Σ i : Fin 8, Fin i.val → k
abbrev Ground (k K : Type*) := Chart k ⊕ K
abbrev E17 := Ground F K17

private def coord (p : Chart F) (j : Fin 8) : F :=
  if h : j.val < p.1.val then p.2 ⟨j.val, h⟩
  else if j = p.1 then 1 else 0

private def frame : (Fin 8 → F) ≃ₗ[F] (K17 × K17) := by
  have h : Module.finrank F (K17 × K17) = 8 := by
    simp [Module.finrank_prod, degree17]
  rw [← h]
  exact (Module.finBasis F (K17 × K17)).equivFun.symm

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

private def point : E17 → Box K17
  | .inl p => (Submodule.span F {frame (coord p)}, ∅)
  | .inr a => (⊥, {a})

private def pts (x : Box K17) : Set E17 := {p | point p ≤ x}

private theorem geom_mem (p : Chart F) (x : Box K17) :
    Sum.inl p ∈ pts x ↔ frame (coord p) ∈ x.1 := by
  change (Submodule.span F {frame (coord p)} ≤ x.1 ∧ ∅ ⊆ x.2) ↔ _
  simp [Submodule.span_le, Set.singleton_subset_iff]

private theorem aux_mem (a : K17) (x : Box K17) :
    Sum.inr a ∈ pts x ↔ a ∈ x.2 := by
  change ((⊥ : Submodule F (K17 × K17)) ≤ x.1 ∧ {a} ⊆ x.2) ↔ _
  simp

private theorem pts_order (x y : Box K17) : pts x ⊆ pts y ↔ x ≤ y := by
  constructor
  · intro h
    constructor
    · have hs : x.1.comap frame.toLinearMap ≤ y.1.comap frame.toLinearMap :=
        chart_tests_le fun p hp => (geom_mem p y).mp (h ((geom_mem p x).mpr hp))
      intro z hz
      obtain ⟨t,rfl⟩ := frame.surjective z
      exact hs (show t ∈ x.1.comap frame.toLinearMap from hz)
    · intro a ha
      exact (aux_mem a y).mp (h ((aux_mem a x).mpr ha))
  · intro h p hp
    exact (show point p ≤ x from hp).trans h

private def rawSpan (S : Set E17) : Box K17 := ⨆ p : S, point p.val

private def flatSpan (S : Set E17) : Flat K17 :=
  ⟨hull (generator K17) (rawSpan S), hull_idem _ _⟩

private theorem span_le (S : Set E17) (x : Flat K17) :
    flatSpan S ≤ x ↔ S ⊆ pts x.val := by
  have h : rawSpan S ≤ x.val ↔ S ⊆ pts x.val := by
    constructor
    · intro h p hp
      exact (le_iSup (fun t : S => point t.val) ⟨p,hp⟩).trans h
    · intro h
      exact iSup_le fun p : S => h p.2
  exact ⟨fun he => h.mp ((extensive _ _).trans he),
    fun he => (hull_mono _ (h.mpr he)).trans_eq x.2⟩

private theorem unitSpan (S : Set E17) : S ⊆ pts (flatSpan S).val :=
  (span_le S _).mp le_rfl

private theorem span_mono {S T : Set E17} (h : S ⊆ T) : flatSpan S ≤ flatSpan T :=
  (span_le S _).mpr (h.trans (unitSpan T))

private theorem span_pts (x : Flat K17) : flatSpan (pts x.val) = x :=
  le_antisymm ((span_le _ _).mpr le_rfl) ((pts_order ..).mp (unitSpan _))

private def R (S : Set E17) := rk K17 (flatSpan S)

private theorem R_mono {S T : Set E17} (h : S ⊆ T) : R S ≤ R T :=
  (ranked K17 degree17).2.1.monotone (span_mono h)

private theorem R_empty : R ∅ = 0 := by
  have he : flatSpan ∅ = ⊥ := bot_unique ((span_le _ _).mpr (Set.empty_subset _))
  exact (congrArg (rk K17) he).trans (ranked K17 degree17).1

private theorem insert_eq_rank (S : Set E17) (p : E17) :
    R (insert p S) = R S ↔ p ∈ pts (flatSpan S).val := by
  have le := span_mono (Set.subset_insert p S)
  constructor
  · intro h
    have he : flatSpan S = flatSpan (insert p S) := by
      by_contra hn
      exact ((ranked K17 degree17).2.1 (lt_of_le_of_ne le hn)).ne h.symm
    rw [he]
    exact unitSpan _ (Set.mem_insert p S)
  · intro h
    exact congrArg (rk K17)
      (le_antisymm ((span_le _ _).mpr (Set.insert_subset h (unitSpan S))) le)

private theorem weight_insert (x : Box K17) (p : E17) :
    wt K17 (x ⊔ point p) ≤ wt K17 x + 1 := by
  classical
  cases p with
  | inl p =>
    let v := frame (coord p)
    have hd : Module.finrank F (grow x.1 v) ≤ Module.finrank F x.1 + 1 := by
      by_cases h : v ∈ x.1
      · have ht : Submodule.span F {v} ≤ x.1 :=
          Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h)
        have eg : grow x.1 v = x.1 := sup_eq_left.mpr ht
        rw [eg]
        omega
      · exact (grow_dim h).le
    change Module.finrank F (grow x.1 v) + (x.2 ∪ ∅).ncard ≤
      Module.finrank F x.1 + x.2.ncard + 1
    rw [Set.union_empty]
    omega
  | inr a =>
    change Module.finrank F ↥(x.1 ⊔ ⊥) + (x.2 ∪ {a}).ncard ≤
      Module.finrank F x.1 + x.2.ncard + 1
    rw [sup_bot_eq, show x.2 ∪ {a} = insert a x.2 by ext b; simp [or_comm]]
    have hc : (insert a x.2).ncard ≤ x.2.ncard + 1 := by
      first | exact Set.ncard_insert_le .. | exact?
    omega

private theorem bounded_flat (w : Box K17) (h : wt K17 w ≤ 4) :
    ∃ y : Flat K17, w ≤ y.val ∧ rk K17 y ≤ wt K17 w := by
  classical
  rcases lt_or_eq_of_le h with hl | he
  · let y := lowFlat K17 w hl
    exact ⟨y,le_rfl,((low_rank K17 degree17 hl y).mpr rfl).le⟩
  · by_cases hb : ∃ c, w ≤ block K17 c
    · obtain ⟨c,hc⟩ := hb
      exact ⟨blockFlat K17 c,hc,((block_rank K17 degree17 c).trans he.symm).le⟩
    · let y : Flat K17 := ⟨w,closed_gen (G := generator K17) (Or.inr (Or.inl ⟨he,hb⟩))⟩
      exact ⟨y,le_rfl,(((rank_four K17 degree17 y).mpr (Or.inl ⟨he,hb⟩)).trans he.symm).le⟩

private theorem R_step (S : Set E17) (p : E17) : R (insert p S) ≤ R S + 1 := by
  let x := flatSpan S
  have mon := (ranked K17 degree17).2.1.monotone
  by_cases h : R S < 4
  · have hx : wt K17 x.val = R S := (low_rank K17 degree17 h x).mp rfl
    have hw := weight_insert x.val p
    obtain ⟨y,hy,hry⟩ := bounded_flat (x.val ⊔ point p) (by omega)
    have hxy : x.val ≤ y.val := le_sup_left.trans hy
    have hp : p ∈ pts y.val := (show point p ≤ x.val ⊔ point p from le_sup_right).trans hy
    have hs : flatSpan (insert p S) ≤ y := (span_le _ _).mpr
      (Set.insert_subset hp ((unitSpan S).trans ((pts_order _ _).mpr hxy)))
    exact (mon hs).trans (by omega)
  · have ht := mon (show flatSpan (insert p S) ≤ ⊤ from le_top)
    change R (insert p S) ≤ rk K17 ⊤ at ht
    rw [(ranked K17 degree17).2.2] at ht
    omega

private theorem R_gap (I J : Set E17) (hIJ : I ⊆ J) :
    R J + I.ncard ≤ R I + J.ncard := by
  classical
  generalize he : J.ncard = n
  induction n using Nat.strong_induction_on generalizing J with
  | h n ih =>
    by_cases eq : J ⊆ I
    · have h := le_antisymm hIJ eq
      subst J
      omega
    · obtain ⟨e,heJ,heI⟩ := Set.not_subset.mp eq
      let T := J \ {e}
      have hn : e ∉ T := by simp [T]
      have et : insert e T = J := by ext a; simp [T]; aesop
      have hT : I ⊆ T := by
        intro a ha
        exact ⟨hIJ ha, fun he => heI ((show a = e from he) ▸ ha)⟩
      have hc := Set.ncard_insert_of_notMem hn (s := T) (by exact Set.toFinite _)
      rw [et] at hc
      have old := ih T.ncard (by omega) T hT rfl
      have step := R_step T e
      rw [et] at step
      omega

private def Independent (I : Set E17) : Prop := R I = I.ncard

private theorem independent_subset {I J : Set E17} (hJ : Independent J) (h : I ⊆ J) :
    Independent I := by
  have hu := R_gap ∅ I (Set.empty_subset _)
  simp only [R_empty, Set.ncard_empty, zero_add, add_zero] at hu
  have hv := R_gap I J h
  unfold Independent at *
  omega

private theorem independent_insert {I : Set E17} (hi : Independent I) {e : E17}
    (hn : e ∉ pts (flatSpan I).val) : Independent (insert e I) := by
  have heI : e ∉ I := fun h => hn (unitSpan I h)
  have hne : R (insert e I) ≠ R I := fun eq => hn ((insert_eq_rank I e).mp eq)
  have hle := R_mono (Set.subset_insert e I)
  have hstep := R_step I e
  unfold Independent at hi ⊢
  rw [Set.ncard_insert_of_notMem heI]
  omega

private theorem independent_augment {I J : Set E17} (hi : Independent I)
    (hj : Independent J) (hlt : I.ncard < J.ncard) :
    ∃ e ∈ J \ I, Independent (insert e I) := by
  have hn : ¬ J ⊆ pts (flatSpan I).val := by
    intro h
    have hm := (ranked K17 degree17).2.1.monotone ((span_le _ _).mpr h)
    change R J ≤ R I at hm
    unfold Independent at hi hj
    omega
  obtain ⟨e,he,hn⟩ := Set.not_subset.mp hn
  exact ⟨e,⟨he,fun h => hn (unitSpan I h)⟩,independent_insert hi hn⟩

private theorem finite_max_extension {α : Type*} [Finite α] (P : Set α → Prop)
    (I X : Set α) (hI : P I) (hIX : I ⊆ X) :
    ∃ J, I ⊆ J ∧ Maximal (fun T => P T ∧ T ⊆ X) J := by
  classical
  letI : Fintype α := Fintype.ofFinite _
  let D := Finset.univ.filter (fun T : Set α => I ⊆ T ∧ P T ∧ T ⊆ X)
  have memD (T : Set α) : T ∈ D ↔ I ⊆ T ∧ P T ∧ T ⊆ X := by simp [D]
  obtain ⟨J,hJ,hmax⟩ := Finset.exists_max_image D Set.ncard
    ⟨I,(memD I).mpr ⟨le_rfl,hI,hIX⟩⟩
  obtain ⟨hIJ,hPJ,hJX⟩ := (memD J).mp hJ
  refine ⟨J,hIJ,⟨hPJ,hJX⟩,?_⟩
  intro T hT hJT
  have hcard := hmax T ((memD T).mpr ⟨hIJ.trans hJT,hT⟩)
  have eq : J = T := by
    by_contra ne
    exact (Set.ncard_lt_ncard (lt_of_le_of_ne hJT ne) (Set.toFinite _)).not_ge hcard
  exact eq.ge

open Matroid in
private theorem build_matroid :
    ∃ M : Matroid E17, M.E = Set.univ ∧ ∀ S, M.Indep S ↔ Independent S := by
  classical
  have emp : Independent ∅ := by simp [Independent, R_empty]
  have aug {I B : Set E17} (hI : Independent I) (hnot : ¬ Maximal Independent I)
      (hB : Maximal Independent B) : ∃ e ∈ B \ I, Independent (insert e I) := by
    apply independent_augment hI hB.1
    by_contra! hn
    apply hnot
    refine ⟨hI,?_⟩
    intro J hJ hIJ
    by_contra hnJI
    have lt := Set.ncard_lt_ncard (lt_of_le_not_ge hIJ hnJI) (Set.toFinite J)
    obtain ⟨e,he,hext⟩ := independent_augment hB.1 hJ (by omega)
    have sub : insert e B ⊆ B := hB.2 hext (Set.subset_insert ..)
    exact he.2 (sub (Set.mem_insert e B))
  let N : IndepMatroid E17 := by
    apply IndepMatroid.mk (E := Set.univ) (Indep := Independent)
    all_goals first
      | exact emp
      | solve | intros; apply independent_subset <;> assumption
      | solve | intros; apply aug <;> assumption
      | solve | intros; apply independent_augment <;> assumption
      | solve | intros; apply finite_max_extension <;> assumption
      | solve
        | intros
          match goal with
          | hI : Independent ?I, hs : ?I ⊆ ?X |- _ =>
            obtain ⟨J,hIJ,hm⟩ := finite_max_extension Independent I X hI hs
            have hm' : Maximal (fun T => T ⊆ X ∧ Independent T) J := by
              simpa only [and_comm] using hm
            first
            | exact ⟨J,hIJ,hm'⟩
            | exact ⟨J,hm',hIJ⟩
            | exact ⟨J,hm,hIJ⟩
            | refine ⟨J,?_⟩
              simp only [Maximal] at hm hm' ⊢
              aesop
      | solve | intros; trivial
      | solve | intros; exact Set.subset_univ _
      | solve | intros; apply? <;> first | assumption | exact Set.toFinite _
  refine ⟨N.matroid,rfl,?_⟩
  intro S
  first | rfl | exact N.matroid_indep_iff | exact N.matroid_indep_iff S | exact?

private theorem basis_rank {M : Matroid E17} {I X : Set E17} (h : M.IsBasis I X) :
    M.eRk X = (I.ncard : ℕ∞) := by
  calc
    M.eRk X = I.encard := by
      first | exact h.encard_eq_eRk.symm | exact h.eRk_eq_encard | symm; exact?
    _ = (I.ncard : ℕ∞) := by
      first
      | exact ((Set.toFinite I).cast_ncard_eq).symm
      | exact (ENat.coe_toNat (Set.toFinite I).encard_ne_top).symm
      | symm; exact?

private theorem rank_identification (M : Matroid E17) (hE : M.E = Set.univ)
    (ind : ∀ S, M.Indep S ↔ Independent S) (X : Set E17) :
    M.eRk X = (R X : ℕ∞) := by
  classical
  have hX : X ⊆ M.E := by rw [hE]; exact Set.subset_univ _
  obtain ⟨I,hI⟩ : ∃ I, M.IsBasis I X := by
    first | exact M.exists_isBasis X hX | exact M.exists_isBasis X | exact?
  have hi := (ind I).mp hI.indep
  have hext : X ⊆ pts (flatSpan I).val := by
    intro e he
    by_contra hn
    have ne : e ∉ I := fun h => hn (unitSpan I h)
    have hm := (ind _).mpr (independent_insert hi hn)
    have hb : M.IsBasis (insert e I) (insert e I) := by
      first | exact hm.isBasis_self | exact?
    have hs : insert e I ⊆ X := Set.insert_subset he hI.subset
    have hle : M.eRk (insert e I) ≤ M.eRk X := by first | exact M.eRk_mono hs | exact?
    rw [basis_rank hb, basis_rank hI] at hle
    have bad : (insert e I).ncard ≤ I.ncard := by exact_mod_cast hle
    rw [Set.ncard_insert_of_notMem ne] at bad
    omega
  have eq : flatSpan I = flatSpan X :=
    le_antisymm (span_mono hI.subset) ((span_le _ _).mpr hext)
  exact (basis_rank hI).trans (congrArg (fun n : ℕ => (n : ℕ∞))
    (hi.symm.trans (congrArg (rk K17) eq)))

private theorem closure_identification (M : Matroid E17) (hE : M.E = Set.univ)
    (hr : ∀ X, M.eRk X = (R X : ℕ∞)) (X : Set E17) :
    M.closure X = pts (flatSpan X).val := by
  classical
  have hs : X ⊆ M.E := by rw [hE]; exact Set.subset_univ _
  ext e
  have he : e ∈ M.E := by rw [hE]; trivial
  rw [← insert_eq_rank]
  constructor
  · intro h
    have hsub : X ⊆ M.closure X := by
      first | exact M.subset_closure X | exact M.subset_closure X hs | exact?
    have hle := M.eRk_mono (Set.insert_subset h hsub)
    have hc : M.eRk (M.closure X) = M.eRk X := by first | solve | simp | exact?
    rw [hc,hr,hr] at hle
    exact le_antisymm (by exact_mod_cast hle) (R_mono (Set.subset_insert e X))
  · intro h
    by_contra hn
    have hout : e ∈ M.E \ M.closure X := ⟨he,hn⟩
    have inc : M.eRk (insert e X) = M.eRk X + 1 := by
      first
      | exact M.eRk_insert_eq_add_one hout
      | exact M.eRk_insert_eq_add_one_of_notMem_closure hout
      | exact M.eRk_insert_eq_add_one_of_notMem_closure hn
      | exact?
    rw [hr,hr] at inc
    have bad : R (insert e X) = R X + 1 := by exact_mod_cast inc
    omega

/-- The order on Mathlib closure-fixed sets is inclusion. -/
abbrev MatroidFlats {α : Type*} (M : Matroid α) :=
  {S : Set α // M.closure S = S}

theorem realization :
    ∃ M : Matroid E17, M.eRk M.E = 5 ∧
      ∃ e : Flat K17 ≃o MatroidFlats M,
        ∀ z, M.eRk (e z).val = (rk K17 z : ℕ∞) := by
  obtain ⟨M,hE,hi⟩ := build_matroid
  have hr := rank_identification M hE hi
  have hc := closure_identification M hE hr
  let e : Flat K17 ≃o MatroidFlats M :=
    { toFun := fun z => ⟨pts z.val, by rw [hc, span_pts]⟩
      invFun := fun S => flatSpan S.val
      left_inv := span_pts
      right_inv := fun S => Subtype.ext ((hc S.val).symm.trans S.2)
      map_rel_iff' := by intro x y; exact pts_order x.val y.val }
  have htop : pts (⊤ : Flat K17).val = Set.univ := by
    rw [top_eq_roof]
    exact Set.eq_univ_of_forall (fun p => (le_top : point p ≤ ⊤))
  have her (z : Flat K17) : M.eRk (pts z.val) = (rk K17 z : ℕ∞) := by
    rw [hr]
    change (rk K17 (flatSpan (pts z.val)) : ℕ∞) = _
    rw [span_pts]
  refine ⟨M,?_,e,her⟩
  rw [hE, ← htop, her, (ranked K17 degree17).2.2]
  rfl

/-- Evaluate the stage-2 polynomial on an ordered presentation of the flats,
using the pullback of Mathlib's rank of the corresponding sets. -/
def flatsDualChow {α P : Type*} [PartialOrder P] [Finite P] [BoundedOrder P]
    (M : Matroid α) (e : P ≃o MatroidFlats M) : Pol :=
  dualChow (fun z => (M.eRk (e z).val).toNat)

end CFH17

open CFH17

theorem caiolo_ferroni_hoster_conjecture_false :
    ∃ M : Matroid (Ground (ZMod 17) (GaloisField 17 4)), M.eRk M.E = 5 ∧
      ∃ e : Flat K17 ≃o MatroidFlats M,
        (∀ z, M.eRk (e z).val = (rk K17 z : ℕ∞)) ∧
        ∃ g : Gamma, flatsDualChow M e = g.expand ∧ g.disc < 0 := by
  obtain ⟨M,hM,e,he⟩ := realization
  refine ⟨M,hM,e,he,gamma (actual K17),?_⟩
  have h : (fun z => (M.eRk (e z).val).toNat) = rk K17 := by
    funext z
    simp [he z]
  unfold flatsDualChow
  rw [h]
  exact quartic_certificate K17 degree17

end

#print axioms CFH17.rankFive
#print axioms CFH17.ranked
#print axioms CFH17.low_flag_count
#print axioms CFH17.hyperplane_flag_count
#print axioms CFH17.quartic_certificate
#print axioms CFH17.realization
#print axioms caiolo_ferroni_hoster_conjecture_false
```

The theorem states that a rank-five matroid on the specified ground type has a dual Chow polynomial with negative gamma discriminant, using a rank-preserving order isomorphism to its flats; this revision has not been compiler-verified here.

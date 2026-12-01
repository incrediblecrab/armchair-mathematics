```lean
import Mathlib

noncomputable section

open scoped BigOperators
open Module

namespace ChowCounterexample

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem complex_square (v : ℂ) : ∃ s : ℂ, s ^ 2 = v := by
  have hn : (2 : ℕ) ≠ 0 := by decide
  first
  | exact ⟨Complex.sqrt v, Complex.sq_sqrt v⟩
  | exact IsAlgClosed.exists_pow_nat_eq v hn
  | exact IsAlgClosed.exists_pow_nat_eq hn v
  | exact?

private theorem quadratic_root (a b c : ℂ) (ha : a ≠ 0) :
    ∃ z : ℂ, a * z ^ 2 + b * z + c = 0 := by
  obtain ⟨s, hs⟩ := complex_square (b ^ 2 - 4 * a * c)
  let z := (s - b) / (2 * a)
  have he : 2 * a * z + b = s := by
    dsimp [z]
    field_simp [ha] <;> ring
  have h : (4 * a) * (a * z ^ 2 + b * z + c) = 0 := calc
    _ = (2 * a * z + b) ^ 2 - (b ^ 2 - 4 * a * c) := by ring
    _ = 0 := by rw [he, hs, sub_self]
  exact ⟨z, (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) ha)⟩

/-- The identity is only needed away from the pole. In fact no coefficient
sign hypotheses are needed in addition to the negative discriminant. -/
theorem gamma_nonreal_root (H : ℂ → ℂ) (d : ℕ) (a b c : ℝ)
    (hD : b ^ 2 - 4 * a * c < 0)
    (hH : ∀ z : ℂ, 1 + z ≠ 0 →
      H z = (1 + z) ^ d * ((a : ℂ) + (b : ℂ) * (z / (1 + z) ^ 2) +
        (c : ℂ) * (z / (1 + z) ^ 2) ^ 2)) :
    ∃ z : ℂ, H z = 0 ∧ z.im ≠ 0 := by
  have hc : c ≠ 0 := by
    rintro rfl
    nlinarith [sq_nonneg b]
  obtain ⟨w, hw⟩ := quadratic_root (c : ℂ) (b : ℂ) (a : ℂ) (by exact_mod_cast hc)
  have notReal (r : ℝ) : w ≠ (r : ℂ) := by
    intro he
    rw [he] at hw
    have hr : c * r ^ 2 + b * r + a = 0 := by exact_mod_cast hw
    have hsq : (2 * c * r + b) ^ 2 = b ^ 2 - 4 * a * c := by
      linear_combination 4 * c * hr
    linarith [sq_nonneg (2 * c * r + b)]
  have hw0 : w ≠ 0 := by simpa using notReal 0
  obtain ⟨z, hz⟩ := quadratic_root w (2 * w - 1) w hw0
  have he : w * (1 + z) ^ 2 = z := by linear_combination hz
  have hn : 1 + z ≠ 0 := by
    intro h
    have hz0 : z = 0 := by simpa [h] using he.symm
    simpa [hz0] using h
  have hzw : z / (1 + z) ^ 2 = w :=
    (div_eq_iff (pow_ne_zero _ hn)).mpr he.symm
  refine ⟨z, ?_, ?_⟩
  · have hG : (a : ℂ) + (b : ℂ) * w + (c : ℂ) * w ^ 2 = 0 := by
      linear_combination hw
    rw [hH z hn, hzw, hG, mul_zero]
  · intro h
    let r := z.re
    have hr : z = (r : ℂ) := Complex.ext rfl (by simpa using h)
    apply notReal (r / (1 + r) ^ 2)
    calc
      w = z / (1 + z) ^ 2 := hzw.symm
      _ = (r : ℂ) / (1 + (r : ℂ)) ^ 2 := congrArg (fun t : ℂ => t / (1 + t) ^ 2) hr
      _ = _ := by push_cast <;> rfl

abbrev Pol := Polynomial ℤ

structure Gamma where
  a : ℤ
  b : ℤ
  c : ℤ

def Gamma.disc (g : Gamma) := g.b ^ 2 - 4 * g.a * g.c

def Gamma.expand (g : Gamma) : Pol :=
  Polynomial.C g.a * (1 + Polynomial.X) ^ 4 +
  Polynomial.C g.b * Polynomial.X * (1 + Polynomial.X) ^ 2 +
  Polynomial.C g.c * Polynomial.X ^ 2

def complexify (p : Pol) : Polynomial ℂ := p.map (Int.castRingHom ℂ)

theorem expand_nonreal (g : Gamma) (hg : g.disc < 0) :
    ∃ z : ℂ, (complexify g.expand).IsRoot z ∧ z.im ≠ 0 := by
  change g.b ^ 2 - 4 * g.a * g.c < 0 at hg
  apply gamma_nonreal_root (fun z => (complexify g.expand).eval z) 4
    (g.a : ℝ) (g.b : ℝ) (g.c : ℝ) (by exact_mod_cast hg)
  intro z hz
  simp [complexify, Gamma.expand]
  <;> push_cast <;> field_simp [hz] <;> ring

abbrev Layer {P : Type*} [Preorder P] (r : P → ℕ) (t : P) (i : ℕ) :=
  {x : P // x ≤ t ∧ r x = i}

private instance layerEnum {P : Type*} [Preorder P] [Finite P]
    (r : P → ℕ) (t : P) (i : ℕ) : Fintype (Layer r t i) := Fintype.ofFinite _

def pick {P A : Type*} [Preorder P] [Finite P] [AddCommMonoid A]
    (r : P → ℕ) (i : ℕ) (f : P → A) (t : P) : A :=
  ∑ x : Layer r t i, f x.val

def flags {P : Type*} [Preorder P] [Finite P] (r : P → ℕ) : List ℕ → P → ℕ
  | [] => 1
  | i :: s => pick r i (flags r s)

def ie {A : Type*} [Sub A] : List ℕ → (List ℕ → A) → A
  | [], f => f []
  | i :: s, f => ie s (fun t => f (i :: t)) - ie s f

def gamma (f : List ℕ → ℤ) : Gamma :=
  ⟨ie [4,3,2,1] f, ie [4,3,2] f + ie [4,3,1] f + ie [4,2,1] f, ie [4,2] f⟩

section Inversion

variable {P : Type*} [PartialOrder P] [Finite P] [BoundedOrder P]

local notation "X₀" => (Polynomial.X : Pol)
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

end Inversion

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

private instance prime17 : Fact (Nat.Prime 17) := ⟨by decide⟩

abbrev F := ZMod 17
abbrev K := GaloisField 17 4
abbrev V := K × K
abbrev Box := Submodule F V × Set K
abbrev Params := K × K × K × K

private instance enumK : Fintype K := Fintype.ofFinite _

private theorem dimK : Module.finrank F K = 4 := by
  apply GaloisField.finrank <;> decide

private theorem cardK : Fintype.card K = 17 ^ 4 := by
  simpa only [ZMod.card, dimK] using (Module.card_eq_pow_finrank :
    Fintype.card K = Fintype.card F ^ Module.finrank F K)

private theorem params_card : Nat.card Params = 17 ^ 16 := by
  simp only [Params, Nat.card_eq_fintype_card, Fintype.card_prod, cardK]
  decide

private def members {T : Type*} [Fintype T] (A : Set T) : Finset T := by
  classical exact A.toFinset

@[simp] private theorem mem_members {T : Type*} [Fintype T] {A : Set T} {x : T} :
    x ∈ members A ↔ x ∈ A := by classical simp [members]

@[simp] private theorem coe_members {T : Type*} [Fintype T] (A : Set T) :
    (members A : Set T) = A := Set.ext fun _ => mem_members

@[simp] private theorem members_coe {T : Type*} [Fintype T] (a : Finset T) :
    members (a : Set T) = a := Finset.ext fun _ => mem_members

private theorem members_card {T : Type*} [Fintype T] (A : Set T) :
    (members A).card = A.ncard :=
  (Set.ncard_coe_finset _).symm.trans (congrArg Set.ncard (coe_members A))

def binom (n k : ℕ) := n.descFactorial k / k.factorial

private theorem subset_count (A : Set K) (j : ℕ) :
    Nat.card {B : Set K // B ⊆ A ∧ B.ncard = j} = binom A.ncard j := by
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
    show S = (members A).powersetCard j from rfl, Finset.card_powersetCard, members_card]
  exact Nat.choose_eq_descFactorial_div_factorial ..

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
  have deg (k : ℕ) (hk : 289 ≤ k) (ha : 4913 ≤ k ∨ c.1 = d.1) :
      f.natDegree ≤ k := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    have h1 : 1 ≠ n := by omega
    have h2 : 17 ≠ n := by omega
    have h3 : 289 ≠ n := by omega
    rcases ha with h | h
    · have h4 : 4913 ≠ n := by omega
      simp [f, poly, Polynomial.coeff_monomial, h1, h2, h3, h4]
    · simp [f, poly, Polynomial.coeff_monomial, h1, h2, h3, h]
  change Module.finrank F x.1 + x.2.ncard ≤ 3
  by_cases ha : c.1 = d.1
  · have h2 := dim 2 (deg 289 le_rfl (Or.inr ha))
    have h1 := Set.ncard_le_ncard (show x.2 ⊆ {c.1} from hc.2)
    rw [Set.ncard_singleton] at h1
    omega
  · have h3 := dim 3 (deg 4913 (by decide) (Or.inl le_rfl))
    have he : x.2 = ∅ := by
      ext t
      constructor
      · intro ht
        exact (ha ((show t = c.1 from hc.2 ht).symm.trans
          (show t = d.1 from hd.2 ht))).elim
      · exact fun ht => False.elim ht
    simpa [he] using h3

private theorem top_dim : Module.finrank F (⊤ : Box).1 = 8 := by
  change Module.finrank F (⊤ : Submodule F (K × K)) = 8
  simp [Module.finrank_prod, dimK]

private theorem top_aux : (⊤ : Box).2.ncard = 17^4 := by
  change (Set.univ : Set K).ncard = _
  simpa [Nat.card_eq_fintype_card] using cardK

private theorem top_large : 5 < wt (⊤ : Box) := by
  rw [wt, top_dim, top_aux]
  decide

private theorem bot_weight : wt (⊥ : Box) = 0 := by
  change Module.finrank F (⊥ : Submodule F V) + (∅ : Set K).ncard = 0
  simp

def Listed (x : Box) : Prop :=
  x = ⊤ ∨ wt x < 4 ∨ (wt x = 4 ∧ ¬ ∃ c, x ≤ block c) ∨ ∃ c, x = block c

abbrev Flat := {x : Box // Listed x}

private def lowFlat (x : Box) (h : wt x < 4) : Flat := ⟨x, Or.inr (Or.inl h)⟩

private def oldFlat (x : Box) (h : wt x = 4) (hn : ¬ ∃ c, x ≤ block c) : Flat :=
  ⟨x, Or.inr (Or.inr (Or.inl ⟨h,hn⟩))⟩

private def blockFlat (c : Params) : Flat :=
  ⟨block c, Or.inr (Or.inr (Or.inr ⟨c,rfl⟩))⟩

instance : BoundedOrder Flat where
  top := ⟨⊤, Or.inl rfl⟩
  bot := lowFlat ⊥ (by rw [bot_weight]; decide)
  le_top x := (le_top : x.val ≤ ⊤)
  bot_le x := (bot_le : (⊥ : Box) ≤ x.val)

def rk (x : Flat) : ℕ := by
  classical exact if x.val = ⊤ then 5 else min 4 (wt x.val)

private theorem rk_top : rk ⊤ = 5 := by classical exact if_pos rfl

private theorem rk_low {s : ℕ} (hs : s < 4) (x : Flat) :
    rk x = s ↔ wt x.val = s := by
  classical
  have ht := top_large
  by_cases hx : x.val = ⊤
  · rw [rk, if_pos hx, hx]
    omega
  · rw [rk, if_neg hx]
    omega

private theorem rk_bot : rk ⊥ = 0 := (rk_low (by decide) _).mpr bot_weight

private theorem rk_block (c : Params) : rk (blockFlat c) = 4 := by
  classical
  have hn : (blockFlat c).val ≠ ⊤ := by
    intro he
    have h : wt (block c) = wt ⊤ := congrArg wt he
    rw [block_weight] at h
    have := top_large
    omega
  rw [rk, if_neg hn]
  change min 4 (wt (block c)) = 4
  rw [block_weight]
  decide

private theorem rk_old {x : Box} (h : wt x = 4) (hn : ¬ ∃ c, x ≤ block c) :
    rk (oldFlat x h hn) = 4 := by
  classical
  have ne : x ≠ ⊤ := by
    intro he
    rw [he] at h
    have := top_large
    omega
  simp [rk, oldFlat, ne, h]

private theorem rk_strict : StrictMono rk := by
  classical
  intro x y h
  have hw := wt_strict (show x.val < y.val from h)
  have nx : x.val ≠ ⊤ := fun he => h.not_ge (show y.val ≤ x.val by rw [he]; exact le_top)
  by_cases hy : y.val = ⊤
  · simp only [rk, if_neg nx, if_pos hy]
    omega
  · simp only [rk, if_neg nx, if_neg hy]
    suffices hh : wt x.val < 4 by omega
    rcases y.property with he | hl | ⟨ho,_⟩ | ⟨d,hd⟩
    · exact (hy he).elim
    · omega
    · omega
    · have hxd : x.val ≤ block d := (show x.val ≤ y.val from h.le).trans_eq hd
      rcases x.property with he | hl | ⟨_,hn⟩ | ⟨c,hc⟩
      · exact (nx he).elim
      · exact hl
      · exact (hn ⟨d,hxd⟩).elim
      · rw [hc, hd, block_weight, block_weight] at hw
        omega

/-- Least listed flat containing an ambient product flat. -/
private def close (x : Box) : Flat := by
  classical
  exact if h : wt x < 4 then lowFlat x h
    else if hc : ∃ c, x ≤ block c then blockFlat hc.choose
    else if h4 : wt x = 4 then oldFlat x h4 hc else ⊤

private theorem close_gc (x : Box) (y : Flat) : close x ≤ y ↔ x ≤ y.val := by
  classical
  unfold close
  split_ifs with hl hc h4
  · rfl
  · have hx := hc.choose_spec
    refine ⟨fun h => hx.trans (show block hc.choose ≤ y.val from h), ?_⟩
    intro h
    rcases y.property with ht | hlow | ⟨ho,hn⟩ | ⟨d,hd⟩
    · change block hc.choose ≤ y.val
      rw [ht]
      exact le_top
    · have := wt_strict.monotone h
      omega
    · have he : x = y.val := by
        by_contra ne
        have := wt_strict (lt_of_le_of_ne h ne)
        omega
      exact (hn ⟨hc.choose, he ▸ hx⟩).elim
    · have he : hc.choose = d := by
        by_contra ne
        have := common_weight ne hx (h.trans_eq hd)
        omega
      change block hc.choose ≤ y.val
      rw [he, hd]
  · rfl
  · refine ⟨fun h => (le_top : x ≤ ⊤).trans (show (⊤ : Box) ≤ y.val from h), ?_⟩
    intro h
    rcases y.property with ht | hlow | ⟨ho,_⟩ | ⟨d,hd⟩
    · exact (show (⊤ : Box) ≤ y.val by rw [ht])
    · have := wt_strict.monotone h
      omega
    · have := wt_strict.monotone h
      omega
    · exact (hc ⟨d,h.trans_eq hd⟩).elim

private theorem le_close (x : Box) : x ≤ (close x).val := (close_gc _ _).mp le_rfl

private theorem close_small (x : Box) (hx : wt x ≤ 4) : rk (close x) ≤ wt x := by
  classical
  by_cases hl : wt x < 4
  · have he : close x = lowFlat x hl := by simp [close, hl]
    rw [he]
    exact ((rk_low hl _).mpr rfl).le
  · have h4 : wt x = 4 := by omega
    by_cases hc : ∃ c, x ≤ block c
    · simp [close, hl, hc, rk_block, h4]
    · simp [close, hl, hc, h4, rk_old]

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
    Nat.card (Below z i j) =
      gauss 17 (Module.finrank F z.1) i * binom z.2.ncard j := by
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
    ⟨y, b.2.2, (rk_low hs y).mpr hw⟩
  invFun l := by
    let x := l.val.val
    have hw : Module.finrank F x.1 + x.2.ncard = s := (rk_low hs l.val).mp l.2.2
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

private def capturedEquiv (i j : ℕ) (hij : i+j = 4) :
    (Σ c : Params, Below (block c) i j) ≃
      {x : Cell i j // ∃ c, x.val ≤ block c} := by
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

private def headMap : (Σ k, Row k) → Layer rk ⊤ 4
  | ⟨none,c⟩ => ⟨blockFlat c, le_top, rk_block c⟩
  | ⟨some i,x⟩ => by
    have hw : wt x.val.val = 4 := by
      rw [wt, x.val.2.1, x.val.2.2]
      have := i.isLt
      omega
    exact ⟨oldFlat _ hw x.2, le_top, rk_old hw x.2⟩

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
    rcases x.property with ht | hl | ⟨hw,hn⟩ | ⟨c,hc⟩
    · have he : x = ⊤ := Subtype.ext ht
      rw [he, rk_top] at hr
      contradiction
    · have hh := (rk_low hl x).mpr rfl
      omega
    · change Module.finrank F x.val.1 + x.val.2.ncard = 4 at hw
      let i : Fin 5 := ⟨Module.finrank F x.val.1, by omega⟩
      let b : Old i (4-i.val) := ⟨⟨x.val,rfl,by dsimp [i]; omega⟩,hn⟩
      exact ⟨⟨some i,b⟩,Subtype.ext (Subtype.ext rfl)⟩
    · exact ⟨⟨none,c⟩,Subtype.ext (Subtype.ext hc.symm)⟩

private def highWays (rs : List ℕ) : ℕ :=
  17^16 * ways rs 4 1 + ∑ i : Fin 5, oldWays i (4-i.val) * ways rs i (4-i.val)

private theorem high_count (rs : List ℕ) (hr : ∀ i ∈ rs, i < 4) :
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

private def actual (s : List ℕ) : ℤ := flags rk s ⊤

theorem discriminant17 : (gamma actual).disc < 0 := by
  have lo (s : List ℕ) (hs : s.all (fun i => decide (i < 4)) = true) :
      actual s = (ways s 8 (17^4) : ℤ) := by
    have h := prefix_count s (by simpa using hs) ⊤
    change flags rk s ⊤ = ways s (Module.finrank F (⊤ : Box).1) (⊤ : Box).2.ncard at h
    rw [top_dim, top_aux] at h
    exact congrArg Int.ofNat h
  have hi (s : List ℕ) (hs : s.all (fun i => decide (i < 4)) = true) :
      actual (4 :: s) = (highWays s : ℤ) :=
    congrArg Int.ofNat (high_count s (by simpa using hs))
  simp (disch := decide) only [Gamma.disc, gamma, ie, hi, lo]
  decide +kernel

/- Use all vectors as geometric labels. Scalar multiples are parallel and
the zero vector is a loop; neither changes the ranked lattice of flats. -/
abbrev Ground := V ⊕ K

private def pts (x : Box) : Set Ground := Sum.elim (fun v => v ∈ x.1) (fun a => a ∈ x.2)

private def raw (s : Set Ground) : Box :=
  (Submodule.span F (Sum.inl ⁻¹' s), Sum.inr ⁻¹' s)

private theorem raw_le (s : Set Ground) (x : Box) : raw s ≤ x ↔ s ⊆ pts x := by
  constructor
  · intro h e he
    cases e with
    | inl v => exact h.1 (Submodule.subset_span he)
    | inr a => exact h.2 he
  · intro h
    exact ⟨Submodule.span_le.mpr (fun v hv => h (show Sum.inl v ∈ s from hv)),
      fun a ha => h (show Sum.inr a ∈ s from ha)⟩

private theorem raw_pts (x : Box) : raw (pts x) = x :=
  Prod.ext (Submodule.span_eq x.1) rfl

private def sp (s : Set Ground) : Flat := close (raw s)
private def R (s : Set Ground) := rk (sp s)

private theorem gc (s : Set Ground) (x : Flat) : sp s ≤ x ↔ s ⊆ pts x.val :=
  (close_gc _ _).trans (raw_le _ _)

private theorem unitSpan (s : Set Ground) : s ⊆ pts (sp s).val := (gc _ _).mp le_rfl

private theorem sp_mono {s t : Set Ground} (h : s ⊆ t) : sp s ≤ sp t :=
  (gc _ _).mpr (h.trans (unitSpan _))

private theorem sp_pts (x : Flat) : sp (pts x.val) = x := by
  apply le_antisymm ((gc _ _).mpr Subset.rfl)
  change x.val ≤ (close (raw (pts x.val))).val
  rw [raw_pts]
  exact le_close _

private theorem inside (s : Set Ground) (e : Ground) :
    sp (insert e s) = sp s ↔ e ∈ pts (sp s).val := by
  constructor
  · intro h
    rw [← h]
    exact unitSpan _ (Set.mem_insert _ _)
  · intro he
    exact le_antisymm ((gc _ _).mpr (Set.insert_subset he (unitSpan s)))
      (sp_mono (Set.subset_insert _ _))

private theorem R_same (s : Set Ground) (e : Ground) :
    R (insert e s) = R s ↔ e ∈ pts (sp s).val := by
  constructor
  · intro h
    apply (inside s e).mp
    by_contra hn
    have hh := rk_strict (lt_of_le_of_ne (sp_mono (Set.subset_insert e s)) (Ne.symm hn))
    change rk (sp (insert e s)) = rk (sp s) at h
    omega
  · exact fun h => congrArg rk ((inside s e).mpr h)

private theorem insert_ncard {T : Type*} [Finite T] {s : Set T} {e : T} (h : e ∉ s) :
    (insert e s).ncard = s.ncard + 1 := by
  first
  | exact Set.ncard_insert_of_notMem h
  | exact Set.ncard_insert_of_notMem h (Set.toFinite _)
  | exact Set.ncard_insert_of_not_mem h
  | exact?

private theorem R_step (s : Set Ground) (e : Ground) : R (insert e s) ≤ R s + 1 := by
  let b := sp s
  by_cases hi : e ∈ pts b.val
  · rw [(R_same s e).mpr hi]
    omega
  by_cases hl : rk b < 4
  · have hb : wt b.val = rk b := (rk_low hl b).mp rfl
    obtain ⟨w,hle,he,hw⟩ : ∃ w : Box, b.val ≤ w ∧ e ∈ pts w ∧ wt w = rk b + 1 := by
      cases e with
      | inl v =>
        have hv : v ∉ b.val.1 := hi
        refine ⟨(grow b.val.1 v, b.val.2), ⟨le_sup_left, le_rfl⟩, ?_, ?_⟩
        · exact (show Submodule.span F {v} ≤ grow b.val.1 v from le_sup_right)
            (Submodule.subset_span (Set.mem_singleton v))
        · change Module.finrank F (grow b.val.1 v) + b.val.2.ncard = _
          rw [grow_dim hv, ← hb, wt]
          omega
      | inr a =>
        have ha : a ∉ b.val.2 := hi
        refine ⟨(b.val.1, insert a b.val.2), ⟨le_rfl, Set.subset_insert _ _⟩,
          Set.mem_insert _ _, ?_⟩
        change Module.finrank F b.val.1 + (insert a b.val.2).ncard = _
        rw [insert_ncard ha, ← hb, wt]
        omega
    have hp {x y : Box} (h : x ≤ y) : pts x ⊆ pts y := by
      intro z hz
      cases z with
      | inl _ => exact h.1 hz
      | inr _ => exact h.2 hz
    have hs : sp (insert e s) ≤ close w := (gc _ _).mpr
      (Set.insert_subset (hp (le_close w) he) ((unitSpan s).trans (hp (hle.trans (le_close w)))))
    exact (rk_strict.monotone hs).trans ((close_small w (by omega)).trans_eq hw)
  · have h := rk_strict.monotone (le_top : sp (insert e s) ≤ ⊤)
    rw [rk_top] at h
    change rk (sp (insert e s)) ≤ rk b + 1
    omega

private theorem R_zero : R ∅ = 0 := by
  have h : sp ∅ = ⊥ := bot_unique ((gc _ _).mpr (Set.empty_subset _))
  exact (congrArg rk h).trans rk_bot

private theorem R_card (s : Set Ground) : R s ≤ s.ncard := by
  classical
  have aux (t : Finset Ground) : R (t : Set Ground) ≤ t.card := by
    induction t using Finset.induction_on with
    | empty => simpa [R_zero]
    | @insert e t he ih =>
      rw [Finset.coe_insert, Finset.card_insert_of_notMem he]
      exact (R_step _ _).trans (Nat.add_le_add_right ih 1)
  simpa only [coe_members, members_card] using aux (members s)

private def Independent (s : Set Ground) : Prop := ∀ t ⊆ s, t.ncard ≤ R t

private theorem independent_empty : Independent ∅ := by
  intro t ht
  have he : t = ∅ := Set.Subset.antisymm ht (Set.empty_subset _)
  simp [he]

private theorem independent_sub {s t : Set Ground} (h : Independent t) (hs : s ⊆ t) :
    Independent s := fun u hu => h u (hu.trans hs)

private theorem independent_rank {s : Set Ground} (h : Independent s) : R s = s.ncard :=
  le_antisymm (R_card s) (h s Subset.rfl)

private theorem independent_add {s : Set Ground} (hs : Independent s) {e : Ground}
    (he : e ∉ pts (sp s).val) : Independent (insert e s) := by
  classical
  intro t ht
  by_cases hm : e ∈ t
  · let u := t \ {e}
    have hu : u ⊆ s := by
      intro x hx
      rcases Set.mem_insert_iff.mp (ht hx.1) with rfl | h
      · exact (hx.2 rfl).elim
      · exact h
    have hen : e ∉ u := fun h => h.2 rfl
    have ht' : insert e u = t := by
      ext x
      simp only [u, Set.mem_insert_iff, Set.mem_diff, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | ⟨h,_⟩)
        · exact hm
        · exact h
      · intro h
        by_cases hx : x = e
        · exact Or.inl hx
        · exact Or.inr ⟨h,hx⟩
    have hle := sp_mono hu
    have hne : e ∉ pts (sp u).val := by
      intro hx
      have hsub := (gc (pts (sp u).val) (sp s)).mp (by rwa [sp_pts])
      exact he (hsub hx)
    have hn := mt (R_same u e).mp hne
    have hmono := rk_strict.monotone (sp_mono (Set.subset_insert e u))
    change R u ≤ R (insert e u) at hmono
    have hh := hs u hu
    rw [← ht', insert_ncard hen]
    omega
  · apply hs t
    intro x hx
    rcases Set.mem_insert_iff.mp (ht hx) with rfl | h
    · exact (hm hx).elim
    · exact h

private theorem independent_aug {I J : Set Ground} (hI : Independent I) (hJ : Independent J)
    (h : I.ncard < J.ncard) : ∃ e ∈ J \ I, Independent (insert e I) := by
  classical
  have hn : ¬ J ⊆ pts (sp I).val := by
    intro hs
    have he := rk_strict.monotone ((gc J (sp I)).mpr hs)
    change R J ≤ R I at he
    rw [independent_rank hJ, independent_rank hI] at he
    omega
  obtain ⟨e,he,hout⟩ := Set.not_subset.mp hn
  exact ⟨e, ⟨he, fun hi => hout (unitSpan I hi)⟩, independent_add hI hout⟩

private theorem exists_matroid :
    ∃ M : Matroid Ground, M.E = Set.univ ∧ ∀ I, M.Indep I ↔ Independent I := by
  classical
  let N : IndepMatroid Ground := by
    apply IndepMatroid.ofFinite (E := (Set.univ : Set Ground)) (Indep := Independent)
    all_goals first
      | exact independent_empty
      | exact Set.toFinite _
      | solve | intros; apply independent_sub <;> assumption
      | solve | intros; apply independent_aug <;> assumption
      | solve
        | intros
          apply independent_aug <;> first
            | assumption
            | rename_i h
              exact_mod_cast (show _ from h)
            | rename_i h
              simpa only [← Set.Nat.cast_ncard, Nat.cast_lt] using h
      | solve | intros; exact Set.subset_univ _
  refine ⟨N.matroid, rfl, ?_⟩
  intro I
  change N.matroid.Indep I ↔ N.Indep I
  first | rfl | solve | simp | exact?

private theorem exists_spanning_independent (s : Set Ground) :
    ∃ I ⊆ s, Independent I ∧ sp I = sp s := by
  classical
  have aux (t : Finset Ground) :
      ∃ I ⊆ (t : Set Ground), Independent I ∧ sp I = sp (t : Set Ground) := by
    induction t using Finset.induction_on with
    | empty => exact ⟨∅, Subset.rfl, independent_empty, rfl⟩
    | @insert e t _ ih =>
      obtain ⟨I,hIt,hI,hi⟩ := ih
      rw [Finset.coe_insert]
      by_cases he : e ∈ pts (sp I).val
      · refine ⟨I, hIt.trans (Set.subset_insert _ _), hI, ?_⟩
        rw [hi] at he ⊢
        exact ((inside _ _).mpr he).symm
      · refine ⟨insert e I, Set.insert_subset_insert hIt, independent_add hI he, ?_⟩
        apply le_antisymm (sp_mono (Set.insert_subset_insert hIt))
        apply (gc _ _).mpr
        have hle : sp (t : Set Ground) ≤ sp (insert e I) := hi ▸ sp_mono (Set.subset_insert e I)
        exact Set.insert_subset (unitSpan _ (Set.mem_insert _ _)) ((gc _ _).mp hle)
  simpa only [coe_members] using aux (members s)

/-- Finite matroid rank, defined intrinsically as the largest independent
subset size. No flat presentation or coefficients enter this definition. -/
def matRank {E : Type*} (M : Matroid E) (s : Set E) : ℕ :=
  sSup {k : ℕ | ∃ I ⊆ s, M.Indep I ∧ I.ncard = k}

private theorem matRank_eq (M : Matroid Ground) (hM : ∀ I, M.Indep I ↔ Independent I)
    (s : Set Ground) : matRank M s = R s := by
  have h : IsGreatest {k : ℕ | ∃ I ⊆ s, M.Indep I ∧ I.ncard = k} (R s) := by
    constructor
    · obtain ⟨I,hIs,hi,he⟩ := exists_spanning_independent s
      exact ⟨I,hIs,(hM _).mpr hi,(independent_rank hi).symm.trans (congrArg rk he)⟩
    · rintro k ⟨I,hIs,hi,rfl⟩
      exact (independent_rank ((hM _).mp hi)).ge.trans (rk_strict.monotone (sp_mono hIs))
  exact h.csSup_eq

/-- Flats defined by the rank test: adjoining any new ground element
increases the rank. -/
abbrev MatFlat {E : Type*} (M : Matroid E) :=
  {s : Set E // s ⊆ M.E ∧ ∀ e ∈ M.E, matRank M (insert e s) = matRank M s → e ∈ s}

def groundFlat {E : Type*} (M : Matroid E) : MatFlat M :=
  ⟨M.E, Subset.rfl, fun _ he _ => he⟩

def flatRank {E : Type*} (M : Matroid E) (s : MatFlat M) := matRank M s.val

/-- CFH's rank-five flag expansion on the matroid's own flats. -/
def matroidDualChowFive {E : Type*} [Finite E] (M : Matroid E) : Pol :=
  (gamma (fun rs => (flags (flatRank M) rs (groundFlat M) : ℤ))).expand

private def flatIso (M : Matroid Ground) (hE : M.E = Set.univ)
    (hM : ∀ I, M.Indep I ↔ Independent I) : Flat ≃o MatFlat M where
  toFun x := ⟨pts x.val, by rw [hE]; exact Set.subset_univ _, by
    intro e _ he
    rw [matRank_eq M hM, matRank_eq M hM] at he
    simpa only [sp_pts] using (R_same _ _).mp he⟩
  invFun y := sp y.val
  left_inv := sp_pts
  right_inv y := by
    apply Subtype.ext
    refine Set.Subset.antisymm ?_ (unitSpan y.val)
    intro e he
    apply y.2.2 e (by rw [hE]; exact Set.mem_univ _)
    rw [matRank_eq M hM, matRank_eq M hM]
    exact (R_same _ _).mpr he
  map_rel_iff' := by
    intro x y
    change pts x.val ⊆ pts y.val ↔ x.val ≤ y.val
    rw [← raw_le, raw_pts]

private theorem flags_iso {P Q : Type*} [Preorder P] [Preorder Q] [Finite P] [Finite Q]
    (e : P ≃o Q) (r : P → ℕ) (r' : Q → ℕ) (he : ∀ x, r' (e x) = r x)
    (s : List ℕ) (t : P) : flags r' s (e t) = flags r s t := by
  classical
  induction s generalizing t with
  | nil => rfl
  | cons i s ih =>
    let f : Layer r t i ≃ Layer r' (e t) i := e.toEquiv.subtypeEquiv (by
      intro x
      change (x ≤ t ∧ r x = i) ↔ (e x ≤ e t ∧ r' (e x) = i)
      rw [he, e.le_iff_le])
    change (∑ y : Layer r' (e t) i, flags r' s y.val) = _
    rw [← f.sum_comp (fun y : Layer r' (e t) i => flags r' s y.val)]
    exact Finset.sum_congr rfl fun x _ => ih x.val

theorem matroid_certificate :
    ∃ M : Matroid Ground, M.E = Set.univ ∧ matRank M M.E = 5 ∧
      matroidDualChowFive M = dualChow rk ∧ dualChow rk = (gamma actual).expand := by
  obtain ⟨M,hE,hM⟩ := exists_matroid
  let e := flatIso M hE hM
  have htop : e ⊤ = groundFlat M := by
    apply Subtype.ext
    rw [show (groundFlat M).val = M.E from rfl, hE]
    apply Set.eq_univ_of_forall
    intro z
    cases z with
    | inl v => exact (Submodule.mem_top : v ∈ (⊤ : Submodule F V))
    | inr a => exact Set.mem_univ _
  have hr (x : Flat) : flatRank M (e x) = rk x := by
    change matRank M (pts x.val) = rk x
    rw [matRank_eq M hM, R, sp_pts]
  have h5 : matRank M M.E = 5 := by
    change flatRank M (groundFlat M) = 5
    rw [← htop, hr, rk_top]
  have hp : dualChow rk = (gamma actual).expand := rankFive rk rk_bot rk_top
  refine ⟨M,hE,h5,?_,hp⟩
  rw [hp]
  unfold matroidDualChowFive
  have heq : (fun rs => (flags (flatRank M) rs (groundFlat M) : ℤ)) = actual := by
    funext rs
    rw [← htop, flags_iso e rk (flatRank M) hr]
    rfl
  rw [heq]

end ChowCounterexample

open ChowCounterexample in
theorem conjecture_7_3_false :
    ∃ M : Matroid Ground, M.E = Set.univ ∧ matRank M M.E = 5 ∧
      ∃ z : ℂ, (complexify (matroidDualChowFive M)).IsRoot z ∧ z.im ≠ 0 := by
  obtain ⟨M,hE,h5,hP,hG⟩ := matroid_certificate
  refine ⟨M,hE,h5,?_⟩
  rw [hP,hG]
  exact expand_nonreal _ discriminant17

end

#print axioms ChowCounterexample.gamma_nonreal_root
#print axioms ChowCounterexample.expand_nonreal
#print axioms ChowCounterexample.rankFive
#print axioms ChowCounterexample.discriminant17
#print axioms ChowCounterexample.matroid_certificate
#print axioms conjecture_7_3_false
```

The file gives a nonreal-root criterion and applies it to the rank-five matroid constructed from `ZMod 17` and `GaloisField 17 4`; compilation was not verified here.

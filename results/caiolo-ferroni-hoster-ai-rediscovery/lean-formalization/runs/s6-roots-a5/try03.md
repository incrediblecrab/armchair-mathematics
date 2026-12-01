```lean
import Mathlib

noncomputable section

open scoped BigOperators
open Module

namespace GammaRoots

private theorem quadratic_zero (a b c : ℂ) (hc : c ≠ 0) :
    ∃ z : ℂ, a + b * z + c * z ^ 2 = 0 := by
  let p : Polynomial ℂ :=
    Polynomial.C a + Polynomial.monomial 1 b + Polynomial.monomial 2 c
  have h₂ : p.coeff 2 ≠ 0 := by
    simpa [p, Polynomial.coeff_monomial, Polynomial.coeff_C] using hc
  have hd : 0 < p.degree :=
    lt_of_lt_of_le (by decide : (0 : WithBot ℕ) < ↑(2 : ℕ))
      (Polynomial.le_degree_of_ne_zero h₂)
  obtain ⟨z, hz⟩ := Complex.exists_root hd
  change p.eval z = 0 at hz
  exact ⟨z, by simpa only [p, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_monomial, pow_one] using hz⟩

/-- The transformation only needs to hold away from its pole. Negative
discriminant suffices; no separate positivity assumptions are needed. -/
theorem quadratic_gamma_nonreal (a b c : ℝ) (d : ℕ) {H : ℂ → ℂ}
    (hdisc : b ^ 2 - 4 * a * c < 0)
    (hH : ∀ z : ℂ, 1 + z ≠ 0 →
      H z = (1 + z) ^ d * ((a : ℂ) + (b : ℂ) * (z / (1 + z) ^ 2) +
        (c : ℂ) * (z / (1 + z) ^ 2) ^ 2)) :
    ∃ z : ℂ, H z = 0 ∧ z.im ≠ 0 := by
  have hc : c ≠ 0 := by
    rintro rfl
    nlinarith [sq_nonneg b]
  obtain ⟨w, hw⟩ := quadratic_zero (a : ℂ) (b : ℂ) (c : ℂ) (by exact_mod_cast hc)
  have noReal (x : ℝ) : (x : ℂ) ≠ w := by
    intro he
    have hxC := hw
    rw [← he] at hxC
    have hx : a + b * x + c * x ^ 2 = 0 := by exact_mod_cast hxC
    have hs : (2 * c * x + b) ^ 2 = b ^ 2 - 4 * a * c := by
      linear_combination 4 * c * hx
    exact (not_lt_of_ge ((sq_nonneg _).trans_eq hs)) hdisc
  have hw₀ : w ≠ 0 := fun h => noReal 0 (by simpa using h.symm)
  obtain ⟨z, hz⟩ := quadratic_zero w (2 * w - 1) w hw₀
  have hzw : w * (1 + z) ^ 2 = z := by linear_combination hz
  have hden : 1 + z ≠ 0 := by
    intro h
    have hz₀ : z = 0 := by simpa [h] using hzw.symm
    simpa [hz₀] using h
  have he : z / (1 + z) ^ 2 = w :=
    (div_eq_iff (pow_ne_zero 2 hden)).2 hzw.symm
  refine ⟨z, by rw [hH z hden, he, hw, mul_zero], ?_⟩
  intro hi
  have hr : (z.re : ℂ) = z := by apply Complex.ext <;> simp [hi]
  apply noReal (z.re / (1 + z.re) ^ 2)
  simpa only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_add,
    Complex.ofReal_one, hr] using he

end GammaRoots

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

def gamma (f : List ℕ → ℤ) : Gamma :=
  ⟨ie [4,3,2,1] f, ie [4,3,2] f + ie [4,3,1] f + ie [4,2,1] f, ie [4,2] f⟩

def Gamma.disc (g : Gamma) : ℤ := g.b ^ 2 - 4 * g.a * g.c

abbrev Pol := Polynomial ℤ
local notation "X₀" => (Polynomial.X : Pol)

def Gamma.expand (g : Gamma) : Pol :=
  Polynomial.C g.a * (1 + X₀)^4 +
    Polynomial.C g.b * X₀ * (1 + X₀)^2 + Polynomial.C g.c * X₀^2

section Polynomial

variable {P : Type*} [Preorder P] [Finite P]

abbrev Vals (P : Type*) := P → Pol

private def L (r : P → ℕ) (i : ℕ) : Vals P →ₗ[Pol] Vals P where
  toFun := pick r i
  map_add' f g := by funext z; simp [pick, Finset.sum_add_distrib]
  map_smul' c f := by
    funext z
    change (∑ x : Layer r z i, c * f x.val) = c * ∑ x : Layer r z i, f x.val
    rw [Finset.mul_sum]

/-- The two registers of the incidence inverse, initialized immediately
after the unique bottom flat has contributed its unit entry. -/
private def registers (r : P → ℕ) : ℕ → Vals P × Vals P
  | 0 => ((-X₀) • (1 : Vals P), 1)
  | n+1 =>
    let s := registers r n
    let v := s.1 + L r (n+1) (s.2 - s.1)
    ((-X₀) • v, v - s.2)

def chowAt (r : P → ℕ) (z : P) : Pol :=
  match r z with
  | 0 => 1
  | n+1 => (registers r n).2 z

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

private theorem B_empty (r : P → ℕ) : B r [] = 1 := by
  funext z
  change Polynomial.C (1 : ℤ) = (1 : Pol)
  simp

private def pair (r : P → ℕ) : ℕ → Vals P × Vals P
  | 0 => (B r [], 0)
  | n+1 =>
    let s := pair r n
    (mark r (n+1) ((1 + X₀) • s.1 + X₀ • s.2), s.1)

private theorem registers_spec (r : P → ℕ) (n : ℕ) :
    registers r n = ((-X₀) • ((pair r n).1 + (pair r n).2), (pair r n).1) := by
  induction n with
  | zero => simp [registers, pair, B_empty]
  | succ n ih =>
    let p := (pair r n).1
    let q := (pair r n).2
    let v := (1 + X₀) • p + X₀ • q
    have hv : p - (-X₀) • (p + q) = v := by
      funext t
      change p t - (-X₀) * (p t + q t) = (1 + X₀) * p t + X₀ * q t
      ring
    rw [registers, ih]
    change ((-X₀) • ((-X₀) • (p+q) + L r (n+1) (p - (-X₀) • (p+q))),
        (-X₀) • (p+q) + L r (n+1) (p - (-X₀) • (p+q)) - p) =
      ((-X₀) • (mark r (n+1) v + p), mark r (n+1) v)
    rw [hv]
    change ((-X₀) • ((-X₀) • (p+q) + L r (n+1) v),
        (-X₀) • (p+q) + L r (n+1) v - p) =
      ((-X₀) • ((L r (n+1) v - v) + p), L r (n+1) v - v)
    rw [← hv]
    apply Prod.ext
    · apply congrArg (fun u : Vals P => (-X₀) • u)
      abel
    · abel

theorem rankFive (r : P → ℕ) (z : P) (ht : r z = 5) :
    chowAt r z = (gamma (fun s => (flags r s z : ℤ))).expand := by
  rw [chowAt, ht]
  change (registers r 4).2 z = _
  rw [registers_spec]
  simp only [pair, smul_zero, add_zero, map_add, map_smul, mark_B, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, B_at, Gamma.expand, gamma] <;> ring

end Polynomial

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
    have ht : x ∈ Submodule.span F ({v} : Set W) := hx.2
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp ht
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

local instance prime17 : Fact (Nat.Prime 17) := ⟨by decide⟩

abbrev F := ZMod 17
abbrev K := GaloisField 17 4
abbrev V := K × K
abbrev Box := Submodule F V × Set K
abbrev Params := K × K × K × K

local instance : Fintype K := Fintype.ofFinite _

private theorem cardF : Fintype.card F = 17 := ZMod.card _

private theorem dimK : Module.finrank F K = 4 := by
  apply GaloisField.finrank <;> decide

private theorem cardK : Fintype.card K = 17^4 := by
  simpa only [cardF, dimK] using (Module.card_eq_pow_finrank :
    Fintype.card K = Fintype.card F ^ Module.finrank F K)

private theorem params_card : Nat.card Params = 17^16 := by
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

private theorem size_top : size Set.univ = 17^4 := by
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
  let e : Below z i j ≃ SubBelow z.1 i × {A : Set K // A ⊆ z.2 ∧ size A = j} :=
    { toFun := fun x => (⟨x.val.val.1, x.2.1, x.val.2.1⟩, ⟨x.val.val.2, x.2.2, x.val.2.2⟩)
      invFun := fun ⟨U,A⟩ => ⟨⟨(U.val,A.val), U.2.2, A.2.2⟩, U.2.1, A.2.1⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [Nat.card_congr e, Nat.card_prod, subspace_count, subsets_count, cardF]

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
  c.2.1 * t + c.2.2.1 * t^17 + c.2.2.2 * t^289 + c.1 * t^4913

private def powerMap (i : ℕ) : K →ₗ[F] K where
  toFun t := t ^ (17 ^ i)
  map_add' x y := by
    induction i with
    | zero => simp
    | succ i ih =>
      simp only [pow_succ 17 i, pow_mul, ih]
      exact (frobenius K 17).map_add _ _
  map_smul' c x := by
    have hf : (algebraMap F K c)^17 = algebraMap F K c := by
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
      have ht₁ : t = c.1 := hc.2 ht
      have ht₂ : t = d.1 := hd.2 ht
      exact ha (ht₁.symm.trans ht₂)
    simpa only [he, size_empty, Nat.add_zero] using h3

def Listed (x : Box) : Prop :=
  x = ⊤ ∨ wt x < 4 ∨ (wt x = 4 ∧ ¬ ∃ c, x ≤ block c) ∨ ∃ c, x = block c

abbrev Flat := {x : Box // Listed x}

private theorem bot_weight : wt (⊥ : Box) = 0 := by
  change Module.finrank F (⊥ : Submodule F V) + size ∅ = 0
  simp [size_empty]

private theorem top_dim : Module.finrank F (⊤ : Box).1 = 8 := by
  change Module.finrank F (⊤ : Submodule F (K × K)) = 8
  simp [Module.finrank_prod, dimK]

private theorem top_large : 5 < wt (⊤ : Box) := by
  change 5 < Module.finrank F (⊤ : Box).1 + size Set.univ
  rw [top_dim, size_top]
  decide

instance : BoundedOrder Flat where
  top := ⟨⊤, Or.inl rfl⟩
  le_top x := (show x.val ≤ (⊤ : Box) from le_top)
  bot := ⟨⊥, Or.inr (Or.inl (by rw [bot_weight]; decide))⟩
  bot_le x := (show (⊥ : Box) ≤ x.val from bot_le)

private def lowFlat (x : Box) (h : wt x < 4) : Flat := ⟨x, Or.inr (Or.inl h)⟩

private def blockFlat (c : Params) : Flat :=
  ⟨block c, Or.inr (Or.inr (Or.inr ⟨c,rfl⟩))⟩

def rank (x : Flat) : ℕ := by
  classical exact if x.val = ⊤ then 5 else min 4 (wt x.val)

private theorem rank_top : rank ⊤ = 5 := by classical exact if_pos rfl

private theorem rank_low {s : ℕ} (hs : s < 4) (x : Flat) :
    rank x = s ↔ wt x.val = s := by
  classical
  by_cases ht : x.val = ⊤
  · rw [rank, if_pos ht, ht]
    have := top_large
    omega
  · rw [rank, if_neg ht]
    omega

private theorem rank_bot : rank ⊥ = 0 := (rank_low (by decide) _).mpr bot_weight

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
    rcases x.2 with ht | hl | ho | hb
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

private theorem rank_strict : StrictMono rank := by
  classical
  intro x y hxy
  have hx : x.val ≠ ⊤ := fun he => hxy.not_ge (show y.val ≤ x.val by rw [he]; exact le_top)
  by_cases hy : y.val = ⊤
  · simp only [rank, if_neg hx, if_pos hy]
    omega
  have hlt := wt_strict (show x.val < y.val from hxy)
  have small : wt x.val < 4 := by
    rcases y.2 with ht | hl | ⟨ho,_⟩ | ⟨c,hc⟩
    · contradiction
    · omega
    · omega
    · have hxb : x.val ≤ block c := (show x.val ≤ y.val from hxy.le).trans_eq hc
      rcases x.2 with ht | hl | ⟨_,hn⟩ | ⟨d,hd⟩
      · contradiction
      · exact hl
      · exact (hn ⟨c,hxb⟩).elim
      · rw [hd, hc, block_weight, block_weight] at hlt
        omega
  simp only [rank, if_neg hx, if_neg hy]
  omega

private theorem reflect_exists (x : Box) :
    ∃ z : Flat, x ≤ z.val ∧ ∀ y : Flat, x ≤ y.val → z ≤ y := by
  classical
  by_cases hx : Listed x
  · exact ⟨⟨x,hx⟩, le_rfl, fun _ h => h⟩
  have hl : ¬ wt x < 4 := fun h => hx (Or.inr (Or.inl h))
  have skip (y : Flat) (hy : x ≤ y.val) (hw : wt y.val ≤ 4) : False := by
    have hn : x ≠ y.val := fun he => hx (he.symm ▸ y.2)
    have := wt_strict (lt_of_le_of_ne hy hn)
    omega
  by_cases hc : ∃ c, x ≤ block c
  · obtain ⟨c,hc⟩ := hc
    refine ⟨blockFlat c, hc, ?_⟩
    intro y hy
    change block c ≤ y.val
    rcases y.2 with he | ho | ⟨ho,_⟩ | ⟨d,he⟩
    · rw [he]; exact le_top
    · exact (skip y hy ho.le).elim
    · exact (skip y hy ho.le).elim
    · have hcd : c = d := by
        by_contra hn
        have := common_weight hn hc (hy.trans_eq he)
        omega
      rw [he,hcd]
  · refine ⟨⊤, le_top, ?_⟩
    intro y hy
    change (⊤ : Box) ≤ y.val
    rcases y.2 with he | ho | ⟨ho,_⟩ | ⟨d,he⟩
    · rw [he]
    · exact (skip y hy ho.le).elim
    · exact (skip y hy ho.le).elim
    · exact (hc ⟨d, hy.trans_eq he⟩).elim

private theorem small_overbox (x : Box) (hx : wt x ≤ 4) :
    ∃ z : Flat, x ≤ z.val ∧ rank z ≤ wt x := by
  rcases lt_or_eq_of_le hx with hl | h
  · exact ⟨lowFlat x hl, le_rfl, ((rank_low hl _).2 rfl).le⟩
  · by_cases hb : ∃ c, x ≤ block c
    · obtain ⟨c,hc⟩ := hb
      exact ⟨blockFlat c, hc, (rank_block c).le.trans h.ge⟩
    · let z : Flat := ⟨x, Or.inr (Or.inr (Or.inl ⟨h,hb⟩))⟩
      exact ⟨z, le_rfl, ((four_iff z).2 (Or.inl ⟨h,hb⟩)).le.trans h.ge⟩

def binom (n k : ℕ) := n.descFactorial k / k.factorial

private theorem choose_fast (n k : ℕ) : n.choose k = binom n k := by
  unfold binom
  exact Nat.choose_eq_descFactorial_div_factorial ..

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

private theorem prefix_count (rs : List ℕ) (hr : ∀ i ∈ rs, i < 4) (z : Flat) :
    flags rank rs z = ways rs (Module.finrank F z.val.1) (size z.val.2) := by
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
        have hA : size (e ⟨i,b⟩).val.val.2 = s-i.val := b.val.2.2
        exact (ih ht _).trans (congrArg₂ (ways rs) hU hA)
      _ = _ := by simp only [ways, below_count, choose_fast]

private theorem low_flag_count (rs : List ℕ) (hr : ∀ i ∈ rs, i < 4) :
    flags rank rs ⊤ = ways rs 8 (17^4) :=
  (prefix_count rs hr ⊤).trans (congrArg₂ (ways rs) top_dim size_top)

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

private theorem old_count (i j : ℕ) (hij : i+j = 4) : Nat.card (Old i j) = oldWays i j := by
  let e : Cell i j ≃ Below ⊤ i j :=
    { toFun := fun x => ⟨x,le_top⟩
      invFun := Subtype.val
      left_inv _ := rfl
      right_inv _ := rfl }
  have h := (Nat.card_congr e).trans (below_count ⊤ i j)
  change Nat.card _ = gauss 17 (Module.finrank F (⊤ : Box).1) i *
    (size Set.univ).choose j at h
  rw [top_dim, size_top, choose_fast] at h
  have bad : Nat.card {x : Cell i j // ∃ c, x.val ≤ block c} =
      17^16 * (gauss 17 4 i * binom 1 j) := by
    rw [← Nat.card_congr (capturedEquiv i j hij), ← params_card]
    apply uniform_card
    intro c
    rw [below_count, block_dim, choose_fast]
    change _ * binom (size {c.1}) j = _
    rw [size_one]
  exact (complement_count (fun x : Cell i j => ∃ c, x.val ≤ block c)).trans
    (by rw [h,bad] <;> rfl)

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
    let y : Flat := ⟨x.val.val,Or.inr (Or.inr (Or.inl ⟨hw,x.2⟩))⟩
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

private def highWays (rs : List ℕ) : ℕ :=
  17^16 * ways rs 4 1 + ∑ i : Fin 5, oldWays i (4-i.val) * ways rs i (4-i.val)

private theorem hyperplane_flag_count (rs : List ℕ) (hr : ∀ i ∈ rs, i < 4) :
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
      have hA : size (headEquiv ⟨none,b⟩).val.val.2 = 1 := size_one b.1
      exact H.trans (congrArg₂ (ways rs) hU hA)
    | some i =>
      have hU : Module.finrank F (headEquiv ⟨some i,b⟩).val.val.1 = i.val := b.val.2.1
      have hA : size (headEquiv ⟨some i,b⟩).val.val.2 = 4-i.val := b.val.2.2
      exact H.trans (congrArg₂ (ways rs) hU hA))
  have hn : Nat.card (Row none) = 17^16 := params_card
  have hs (i : Fin 5) : Nat.card (Row (some i)) = oldWays i (4-i.val) :=
    old_count i (4-i.val) (by have := i.isLt; omega)
  simpa only [highWays, Fintype.sum_option, hn, hs, a, Nat.add_comm] using h

def census (s : List ℕ) : ℤ := flags rank s ⊤

theorem discriminant17 : (gamma census).disc < 0 := by
  have lo (s : List ℕ) (h : s.all (fun i => decide (i < 4)) = true) :
      census s = (ways s 8 (17^4) : ℤ) :=
    congrArg Int.ofNat (low_flag_count s (by simpa using h))
  have hi (s : List ℕ) (h : s.all (fun i => decide (i < 4)) = true) :
      census (4 :: s) = (highWays s : ℤ) :=
    congrArg Int.ofNat (hyperplane_flag_count s (by simpa using h))
  simp (disch := decide) only [Gamma.disc, gamma, ie, hi, lo]
  decide +kernel

abbrev Line := {U : Submodule F V // Module.finrank F U = 1}
abbrev Point := Line ⊕ K

noncomputable instance pointEnumeration : Fintype Point := Fintype.ofFinite _

private def atomBox : Point → Box
  | .inl U => (U.val, ∅)
  | .inr a => (⊥, {a})

private def pts (x : Box) : Set Point := {e | atomBox e ≤ x}

private theorem pts_le {x y : Box} : pts x ⊆ pts y ↔ x ≤ y := by
  constructor
  · intro h
    constructor
    · intro v hv
      by_cases hz : v = 0
      · simpa only [hz] using y.1.zero_mem
      let U := Submodule.span F ({v} : Set V)
      have hd : Module.finrank F U = 1 := by
        change Module.finrank F ↥(Submodule.span F ({v} : Set V)) = 1
        exact finrank_span_singleton hz
      have hu : U ≤ x.1 := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv)
      have hy : atomBox (.inl ⟨U,hd⟩) ≤ y :=
        h (show Sum.inl (⟨U,hd⟩ : Line) ∈ pts x from ⟨hu,Set.empty_subset _⟩)
      exact hy.1 (Submodule.subset_span (Set.mem_singleton v))
    · intro a ha
      have hy : atomBox (.inr a) ≤ y :=
        h (show Sum.inr a ∈ pts x from ⟨bot_le,Set.singleton_subset_iff.mpr ha⟩)
      exact hy.2 (Set.mem_singleton _)
  · intro h e he
    exact (show atomBox e ≤ x from he).trans h

private def spanFlat (S : Set Point) : Flat :=
  Classical.choose (reflect_exists (sSup (atomBox '' S)))

private theorem span_le (S : Set Point) (z : Flat) :
    spanFlat S ≤ z ↔ S ⊆ pts z.val := by
  have hs := Classical.choose_spec (reflect_exists (sSup (atomBox '' S)))
  constructor
  · intro h e he
    exact ((le_sSup (show atomBox e ∈ atomBox '' S from ⟨e,he,rfl⟩)).trans hs.1).trans h
  · intro h
    apply hs.2
    apply sSup_le
    rintro _ ⟨e,he,rfl⟩
    exact h he

private theorem in_span (S : Set Point) : S ⊆ pts (spanFlat S).val :=
  (span_le S _).mp le_rfl

private theorem span_mono {S T : Set Point} (h : S ⊆ T) : spanFlat S ≤ spanFlat T :=
  (span_le S _).mpr (h.trans (in_span T))

private theorem span_pts (z : Flat) : spanFlat (pts z.val) = z :=
  le_antisymm ((span_le _ _).mpr (fun _ h => h)) (pts_le.mp (in_span (pts z.val)))

private def R (S : Set Point) := rank (spanFlat S)

private theorem R_empty : R ∅ = 0 := by
  have h : spanFlat ∅ = ⊥ := bot_unique ((span_le _ _).2 (Set.empty_subset _))
  simp [R,h,rank_bot]

private theorem R_mono {S T : Set Point} (h : S ⊆ T) : R S ≤ R T :=
  rank_strict.monotone (span_mono h)

private theorem same_span {S T : Set Point} (h : S ⊆ T) (hr : R S = R T) :
    spanFlat S = spanFlat T := by
  rcases (span_mono h).lt_or_eq with hl | he
  · exact ((rank_strict hl).ne hr).elim
  · exact he

private theorem R_insert (S : Set Point) (e : Point) :
    R (insert e S) = R S ↔ e ∈ pts (spanFlat S).val := by
  constructor
  · intro h
    rw [same_span (Set.subset_insert e S) h.symm]
    exact in_span _ (Set.mem_insert e S)
  · intro h
    have hb : spanFlat (insert e S) ≤ spanFlat S := by
      apply (span_le _ _).2
      intro j hj
      rcases hj with rfl | hj
      · exact h
      · exact in_span S hj
    exact congrArg rank (le_antisymm hb (span_mono (Set.subset_insert e S)))

private theorem wt_sup_atom (x : Box) (e : Point) : wt (x ⊔ atomBox e) ≤ wt x + 1 := by
  classical
  cases e with
  | inl U =>
    change Module.finrank F ↥(x.1 ⊔ U.val) + size (x.2 ∪ ∅) ≤
      Module.finrank F x.1 + size x.2 + 1
    rw [Set.union_empty]
    have h := Submodule.finrank_sup_add_finrank_inf_eq x.1 U.val
    rw [U.2] at h
    omega
  | inr a =>
    change Module.finrank F ↥(x.1 ⊔ ⊥) + size (x.2 ∪ {a}) ≤
      Module.finrank F x.1 + size x.2 + 1
    rw [sup_bot_eq]
    have he : members (x.2 ∪ {a}) = insert a (members x.2) := by
      ext t
      simp [or_comm]
    unfold size
    rw [he]
    have h : (insert a (members x.2)).card ≤ (members x.2).card + 1 := by
      by_cases ha : a ∈ members x.2 <;> simp [ha]
    omega

private theorem R_step (S : Set Point) (e : Point) : R (insert e S) ≤ R S + 1 := by
  let z := spanFlat S
  by_cases hl : R S < 4
  · have hw : wt z.val = R S := (rank_low hl z).1 rfl
    have hb := wt_sup_atom z.val e
    obtain ⟨y,hy,hr⟩ := small_overbox (z.val ⊔ atomBox e) (by omega)
    have hle : spanFlat (insert e S) ≤ y := by
      apply (span_le _ _).2
      intro j hj
      rcases Set.mem_insert_iff.mp hj with hje | hj
      · subst j
        exact (show atomBox e ≤ z.val ⊔ atomBox e from le_sup_right).trans hy
      · exact ((show atomBox j ≤ z.val from in_span S hj).trans
          (show z.val ≤ z.val ⊔ atomBox e from le_sup_left)).trans hy
    have hu : R (insert e S) ≤ rank y := rank_strict.monotone hle
    omega
  · have h : R (insert e S) ≤ rank ⊤ := rank_strict.monotone le_top
    rw [rank_top] at h
    omega

private theorem R_inc {S : Set Point} {e : Point} (h : e ∉ pts (spanFlat S).val) :
    R (insert e S) = R S + 1 := by
  have hn : R (insert e S) ≠ R S := fun he => h ((R_insert S e).1 he)
  have := R_mono (Set.subset_insert e S)
  have := R_step S e
  omega

private def cnt (S : Set Point) : ℕ := by classical exact S.toFinset.card

private theorem cnt_insert {e : Point} {S : Set Point} (h : e ∉ S) :
    cnt (insert e S) = cnt S + 1 := by
  classical
  simp [cnt,h]

private theorem defect {S T : Set Point} (hst : S ⊆ T) :
    R T + cnt S ≤ R S + cnt T := by
  classical
  have go (l : Finset Point) :
      R (S ∪ (l : Set Point)) + cnt S ≤ R S + cnt (S ∪ (l : Set Point)) := by
    induction l using Finset.induction_on with
    | empty => simp
    | @insert e l hn ih =>
      have he : S ∪ (↑(insert e l) : Set Point) = insert e (S ∪ (l : Set Point)) := by
        ext j
        simp only [Finset.coe_insert, Set.mem_union, Set.mem_insert_iff]
        tauto
      rw [he]
      by_cases hm : e ∈ S ∪ (l : Set Point)
      · simpa only [Set.insert_eq_of_mem hm] using ih
      · rw [cnt_insert hm]
        have := R_step (S ∪ (l : Set Point)) e
        omega
  have he : S ∪ T = T := Set.Subset.antisymm (Set.union_subset hst (fun _ h => h))
    Set.subset_union_right
  simpa only [Set.coe_toFinset, he] using go T.toFinset

private theorem R_le_cnt (S : Set Point) : R S ≤ cnt S := by
  have h := defect (Set.empty_subset S)
  have he : cnt ∅ = 0 := by classical simp [cnt]
  simpa [he,R_empty] using h

private def Free (S : Set Point) := R S = cnt S

private theorem free_empty : Free ∅ := by classical simp [Free,R_empty,cnt]

private theorem free_subset {I J : Set Point} (hJ : Free J) (h : I ⊆ J) : Free I := by
  have hd := defect h
  change R J = cnt J at hJ
  have := R_le_cnt I
  change R I = cnt I
  omega

private theorem free_insert {I : Set Point} {e : Point} (hi : Free I)
    (he : e ∉ pts (spanFlat I).val) : Free (insert e I) := by
  have hn : e ∉ I := fun h => he (in_span I h)
  exact (R_inc he).trans ((congrArg (· + 1) hi).trans (cnt_insert hn).symm)

private theorem augment {I J : Set Point} (hi : Free I) (hj : Free J)
    (hlt : cnt I < cnt J) : ∃ e ∈ J \ I, Free (insert e I) := by
  classical
  have hn : ¬ J ⊆ pts (spanFlat I).val := by
    intro h
    have he : R J ≤ R I := rank_strict.monotone ((span_le _ _).2 h)
    change R I = cnt I at hi
    change R J = cnt J at hj
    omega
  obtain ⟨e,he,hn⟩ := Set.not_subset.mp hn
  exact ⟨e, ⟨he, fun h => hn (in_span I h)⟩, free_insert hi hn⟩

private theorem cnt_ncard (S : Set Point) : cnt S = S.ncard := by
  classical
  calc
    _ = (↑S.toFinset : Set Point).ncard := (Set.ncard_coe_finset _).symm
    _ = _ := by rw [Set.coe_toFinset]

private theorem augment_nat {I J : Set Point} (hi : Free I) (hj : Free J)
    (hlt : I.ncard < J.ncard) : ∃ e ∈ J \ I, Free (insert e I) :=
  augment hi hj (by simpa only [cnt_ncard] using hlt)

private theorem augment_encard {I J : Set Point} (hi : Free I) (hj : Free J)
    (hlt : I.encard < J.encard) : ∃ e ∈ J \ I, Free (insert e I) := by
  classical
  have h (S : Set Point) : S.encard = (S.toFinset.card : ℕ∞) := by
    calc
      _ = (↑S.toFinset : Set Point).encard := by rw [Set.coe_toFinset]
      _ = _ := by
        generalize S.toFinset = t
        simp
  apply augment hi hj
  change I.toFinset.card < J.toFinset.card
  rw [h I,h J] at hlt
  exact_mod_cast hlt

private theorem augment_max {I B : Set Point} (hi : Free I) (hn : ¬ Maximal Free I)
    (hb : Maximal Free B) : ∃ e ∈ B \ I, Free (insert e I) := by
  classical
  have bound {A : Set Point} (ha : Free A) : cnt A ≤ cnt B := by
    by_contra! h
    obtain ⟨e, he, hIns⟩ := augment hb.1 ha h
    have hle := Set.subset_insert e B
    have hback : insert e B ⊆ B := hb.2 hIns hle
    exact he.2 (hback (Set.mem_insert e B))
  apply augment hi hb.1
  by_contra! h
  apply hn
  refine ⟨hi, ?_⟩
  intro A h₁ h₂
  have ha : Free A := by assumption
  have hsub : I ⊆ A := by assumption
  have hs : I.toFinset ⊆ A.toFinset := fun _ hx =>
    Set.mem_toFinset.mpr (hsub (Set.mem_toFinset.mp hx))
  have eqf := Finset.eq_of_subset_of_card_le hs (show A.toFinset.card ≤ I.toFinset.card
    from (bound ha).trans h)
  have eqs : I = A := by
    simpa only [Set.coe_toFinset] using
      congrArg (fun s : Finset Point => (s : Set Point)) eqf
  subst A
  exact le_rfl

private def indepData : IndepMatroid Point := by
  classical
  apply IndepMatroid.ofFinite (E := Set.univ) (Indep := Free)
  all_goals
    first
    | exact free_empty
    | exact Set.toFinite _
    | infer_instance
    | solve
      | intros
        first
        | assumption
        | trivial
        | exact Set.subset_univ _
        | solve_by_elim [free_subset, augment_max, augment_nat, augment_encard, augment]
        | grind [free_subset, augment_max, augment_nat, augment_encard, Set.mem_sdiff]

def witness : Matroid Point := indepData.matroid

private theorem witness_ground : witness.E = Set.univ := rfl

private theorem witness_indep (S : Set Point) : witness.Indep S ↔ Free S := Iff.rfl

private theorem basis_exists (S : Set Point) :
    ∃ I ⊆ S, Free I ∧ R I = R S := by
  classical
  have go (l : Finset Point) : ∃ I ⊆ (l : Set Point), Free I ∧ R I = R (l : Set Point) := by
    induction l using Finset.induction_on with
    | empty =>
      simp only [Finset.coe_empty]
      exact ⟨∅, Set.empty_subset _, free_empty, rfl⟩
    | @insert e l hn ih =>
      rw [Finset.coe_insert]
      obtain ⟨I,hI,hi,hr⟩ := ih
      by_cases he : e ∈ pts (spanFlat (l : Set Point)).val
      · exact ⟨I, hI.trans (Set.subset_insert _ _), hi, hr.trans ((R_insert _ _).2 he).symm⟩
      · have heI : e ∉ pts (spanFlat I).val := by rwa [same_span hI hr]
        refine ⟨insert e I, Set.insert_subset_insert hI, free_insert hi heI, ?_⟩
        rw [R_inc heI, R_inc he, hr]
  simpa only [Set.coe_toFinset] using go S.toFinset

/-- Maximum cardinality of an independent subset. -/
def matRank {E : Type*} [Fintype E] (M : Matroid E) (S : Set E) : ℕ := by
  classical
  exact (S.toFinset.powerset.filter (fun t : Finset E => M.Indep (t : Set E))).sup Finset.card

abbrev MFlats {E : Type*} [Fintype E] (M : Matroid E) :=
  {S : Set E // S ⊆ M.E ∧ ∀ e ∈ M.E, matRank M (insert e S) = matRank M S → e ∈ S}

def groundFlat {E : Type*} [Fintype E] (M : Matroid E) : MFlats M :=
  ⟨M.E, fun _ h => h, fun _ h _ => h⟩

def dualChow {E : Type*} [Fintype E] (M : Matroid E) : Pol :=
  chowAt (fun z : MFlats M => matRank M z.val) (groundFlat M)

private theorem witness_rank (S : Set Point) : matRank witness S = R S := by
  classical
  unfold matRank
  apply le_antisymm
  · apply Finset.sup_le
    intro t ht
    obtain ⟨ht,hi⟩ := Finset.mem_filter.mp ht
    have hs := Finset.mem_powerset.mp ht
    have hsub : (t : Set Point) ⊆ S := fun _ h => Set.mem_toFinset.mp (hs h)
    have hf := (witness_indep _).1 hi
    calc
      t.card = cnt (t : Set Point) := by simp [cnt]
      _ = R (t : Set Point) := hf.symm
      _ ≤ _ := R_mono hsub
  · obtain ⟨I,hI,hi,hr⟩ := basis_exists S
    have hm : I.toFinset ∈ S.toFinset.powerset.filter
        (fun t : Finset Point => witness.Indep (t : Set Point)) := by
      apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_powerset.mpr
        intro e he
        exact Set.mem_toFinset.mpr (hI (Set.mem_toFinset.mp he))
      · rw [Set.coe_toFinset]
        exact (witness_indep I).2 hi
    calc
      R S = I.toFinset.card := hr.symm.trans hi
      _ ≤ _ := Finset.le_sup (f := Finset.card) hm

private def flatIso : Flat ≃o MFlats witness where
  toFun z := ⟨pts z.val, by rw [witness_ground]; exact Set.subset_univ _, by
    intro e _ he
    rw [witness_rank, witness_rank] at he
    simpa only [span_pts] using (R_insert _ e).1 he⟩
  invFun z := spanFlat z.val
  left_inv := span_pts
  right_inv z := by
    apply Subtype.ext
    apply Set.Subset.antisymm _ (in_span z.val)
    intro e he
    apply z.2.2 e (by rw [witness_ground]; exact Set.mem_univ _)
    rw [witness_rank,witness_rank]
    exact (R_insert _ e).2 he
  map_rel_iff' := by intro x y; exact pts_le

private theorem iso_rank (z : Flat) : matRank witness (flatIso z).val = rank z := by
  change matRank witness (pts z.val) = _
  rw [witness_rank, R, span_pts]

private theorem iso_top : flatIso ⊤ = groundFlat witness := by
  apply Subtype.ext
  change pts (⊤ : Box) = witness.E
  rw [witness_ground]
  exact Set.eq_univ_of_forall (fun e => (show atomBox e ≤ ⊤ from le_top))

private theorem flags_iso {P Q : Type*} [PartialOrder P] [Finite P] [PartialOrder Q] [Finite Q]
    (e : P ≃o Q) (r : P → ℕ) (s : Q → ℕ) (he : ∀ x, s (e x) = r x)
    (rs : List ℕ) (z : P) : flags s rs (e z) = flags r rs z := by
  induction rs generalizing z with
  | nil => rfl
  | cons i rs ih =>
    let k : Layer r z i ≃ Layer s (e z) i :=
      { toFun := fun x => ⟨e x.val, e.monotone x.2.1, (he _).trans x.2.2⟩
        invFun := fun y => ⟨e.symm y.val, by simpa using e.symm.monotone y.2.1,
          by simpa only [← he, e.apply_symm_apply] using y.2.2⟩
        left_inv := fun x => Subtype.ext (e.symm_apply_apply _)
        right_inv := fun y => Subtype.ext (e.apply_symm_apply _) }
    change (∑ y : Layer s (e z) i, flags s rs y.val) =
      ∑ x : Layer r z i, flags r rs x.val
    calc
      _ = ∑ x : Layer r z i, flags s rs (k x).val :=
        (k.sum_comp (fun y : Layer s (e z) i => flags s rs y.val)).symm
      _ = _ := Finset.sum_congr rfl fun x _ => ih x.val

theorem matroid_certificate :
    matRank witness witness.E = 5 ∧ dualChow witness = (gamma census).expand ∧
      (gamma census).disc < 0 := by
  let s := fun z : MFlats witness => matRank witness z.val
  have ht : s (groundFlat witness) = 5 := by
    rw [← iso_top]
    exact (iso_rank ⊤).trans rank_top
  have hc : (fun rs => (flags s rs (groundFlat witness) : ℤ)) = census := by
    funext rs
    rw [← iso_top]
    exact congrArg Int.ofNat (flags_iso flatIso rank s iso_rank rs ⊤)
  refine ⟨ht, ?_, discriminant17⟩
  change chowAt s (groundFlat witness) = _
  rw [rankFive s _ ht, hc]

theorem expand_nonreal (g : Gamma) (hg : g.disc < 0) :
    ∃ z : ℂ, (g.expand.map (Int.castRingHom ℂ)).IsRoot z ∧ z.im ≠ 0 := by
  change ∃ z : ℂ, (g.expand.map (Int.castRingHom ℂ)).eval z = 0 ∧ z.im ≠ 0
  apply GammaRoots.quadratic_gamma_nonreal (g.a : ℝ) (g.b : ℝ) (g.c : ℝ) 4
    (H := fun z => (g.expand.map (Int.castRingHom ℂ)).eval z)
  · change g.b^2 - 4*g.a*g.c < 0 at hg
    exact_mod_cast hg
  · intro z hz
    simp [Gamma.expand] <;> push_cast <;> field_simp [hz] <;> ring

end Chow17

open Chow17 in
theorem conjecture_7_3_false :
    ∃ M : Matroid Point, M.E = Set.univ ∧ matRank M M.E = 5 ∧
      ∃ z : ℂ, ((dualChow M).map (Int.castRingHom ℂ)).IsRoot z ∧ z.im ≠ 0 := by
  obtain ⟨hr,hp,hd⟩ := matroid_certificate
  refine ⟨witness, witness_ground, hr, ?_⟩
  rw [hp]
  exact expand_nonreal _ hd

end

#print axioms GammaRoots.quadratic_gamma_nonreal
#print axioms Chow17.rankFive
#print axioms Chow17.discriminant17
#print axioms Chow17.matroid_certificate
#print axioms Chow17.expand_nonreal
#print axioms conjecture_7_3_false
```

A quadratic gamma polynomial with negative discriminant forces a nonreal root; applied to the rank-five matroid constructed from `ZMod 17` and `GaloisField 17 4`, this refutes Conjecture 7.3.

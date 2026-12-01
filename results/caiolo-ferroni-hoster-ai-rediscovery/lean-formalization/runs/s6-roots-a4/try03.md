```lean
import Mathlib

noncomputable section

open scoped BigOperators
open Module

namespace Chow17

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/- A nonreal zero of the gamma polynomial lifts through z ↦ z/(1+z)^2.
The identity for H is only needed away from the pole. -/

private theorem complex_square_root (t : ℂ) : ∃ s : ℂ, s ^ 2 = t := by
  by_cases ht : t = 0
  · exact ⟨0, by simp [ht]⟩
  refine ⟨Complex.exp (Complex.log t / 2), ?_⟩
  rw [pow_two, ← Complex.exp_add,
    show Complex.log t / 2 + Complex.log t / 2 = Complex.log t by ring,
    Complex.exp_log ht]

private theorem complex_quadratic_root (a b c : ℂ) (ha : a ≠ 0) :
    ∃ z : ℂ, a * z ^ 2 + b * z + c = 0 := by
  obtain ⟨s, hs⟩ := complex_square_root (b ^ 2 - 4 * a * c)
  let z := (s - b) / (2 * a)
  have h₂ : 2 * a ≠ 0 := mul_ne_zero (by norm_num) ha
  have hz : z * (2 * a) = s - b :=
    ((div_eq_iff h₂).mp (show (s - b) / (2 * a) = z from rfl)).symm
  have he : 2 * a * z + b = s := by linear_combination hz
  have hsq : (2 * a * z + b) ^ 2 = b ^ 2 - 4 * a * c := by rw [he, hs]
  have hprod : (4 * a) * (a * z ^ 2 + b * z + c) = 0 := by
    linear_combination hsq
  exact ⟨z, (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero (by norm_num) ha)⟩

private theorem real_part_eq {z : ℂ} (h : z.im = 0) : (z.re : ℂ) = z := by
  apply Complex.ext <;> simp [h]

/-- Negative discriminant alone suffices; positivity of the coefficients
is not needed. The exponent can be arbitrary. -/
theorem gamma_nonreal_root (H : Polynomial ℂ) (d : ℕ) (a b c : ℝ)
    (hdisc : b ^ 2 - 4 * a * c < 0)
    (hH : ∀ z : ℂ, 1 + z ≠ 0 →
      H.eval z = (1 + z) ^ d *
        ((a : ℂ) + (b : ℂ) * (z / (1 + z) ^ 2) +
          (c : ℂ) * (z / (1 + z) ^ 2) ^ 2)) :
    ∃ z : ℂ, H.IsRoot z ∧ z.im ≠ 0 := by
  have hc : c ≠ 0 := by
    rintro rfl
    nlinarith [sq_nonneg b]
  obtain ⟨w, hw⟩ := complex_quadratic_root (c : ℂ) b a (by exact_mod_cast hc)
  have hwi : w.im ≠ 0 := by
    intro hi
    have hcast : (c : ℂ) * (w.re : ℂ) ^ 2 + (b : ℂ) * (w.re : ℂ) + (a : ℂ) = 0 := by
      simpa only [real_part_eq hi] using hw
    have hr : c * w.re ^ 2 + b * w.re + a = 0 := by exact_mod_cast hcast
    have hs : (2 * c * w.re + b) ^ 2 = b ^ 2 - 4 * a * c := by
      linear_combination 4 * c * hr
    exact (not_lt_of_ge (sq_nonneg _)) (hs.trans_lt hdisc)
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hwi rfl
  obtain ⟨z, hz⟩ := complex_quadratic_root w (2 * w - 1) w hw0
  have he : z = w * (1 + z) ^ 2 := by linear_combination -hz
  have hn : 1 + z ≠ 0 := by
    intro h
    have hz0 : z = 0 := by simpa [h] using he
    simpa [hz0] using h
  have hdiv : z / (1 + z) ^ 2 = w := (div_eq_iff (pow_ne_zero _ hn)).mpr he
  refine ⟨z, ?_, ?_⟩
  · change H.eval z = 0
    have hw' : (a : ℂ) + (b : ℂ) * w + (c : ℂ) * w ^ 2 = 0 := by
      linear_combination hw
    rw [hH z hn, hdiv, hw', mul_zero]
  · intro hi
    have hr : ((z.re / (1 + z.re) ^ 2 : ℝ) : ℂ) = w := by
      push_cast
      rwa [real_part_eq hi]
    exact hwi (by rw [← hr] <;> rfl)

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

theorem Gamma.expand_nonreal_root (g : Gamma) (hg : g.disc < 0) :
    ∃ z : ℂ, (g.expand.map (Int.castRingHom ℂ)).IsRoot z ∧ z.im ≠ 0 := by
  apply gamma_nonreal_root _ 4 (g.a : ℝ) (g.b : ℝ) (g.c : ℝ)
  · change g.b ^ 2 - 4 * g.a * g.c < 0 at hg
    exact_mod_cast hg
  · intro z hz
    simp [Gamma.expand, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow] <;>
      push_cast <;> field_simp [hz] <;> ring

/- Compute the dual Chow polynomial by the incidence-inverse registers,
independently of the flag enumeration. -/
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
    first | exact finrank_span_singleton F hv0 | exact finrank_span_singleton hv0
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
local instance prime17 : Fact (Nat.Prime 17) := ⟨by decide⟩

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

private theorem closed_gen {G : D → Prop} {x : D} (hx : G x) : hull G x = x :=
  le_antisymm (hull_le hx le_rfl) (extensive G x)

abbrev Closed (G : D → Prop) := {x : D // hull G x = x}

private def closeBox (G : D → Prop) (x : D) : Closed G :=
  ⟨hull G x, le_antisymm (le_sInf fun _ hz => hull_le hz.1 (hull_le hz.1 hz.2))
    (extensive G _)⟩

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

/-- Sharing the auxiliary point cancels the leading coefficient of the
difference polynomial, improving the dimension bound from three to two. -/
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

/-- Finite matroids in the closure-exchange presentation. The last three
axioms certify the rank function by its single-point increments. -/
structure FiniteClosureMatroid (E : Type*) [Finite E] where
  cl : Set E → Set E
  extensive : ∀ S, S ⊆ cl S
  mono : Monotone cl
  idem : ∀ S, cl (cl S) = cl S
  exchange : ∀ (S : Set E) (p q : E), p ∉ cl S → p ∈ cl (insert q S) →
    q ∈ cl (insert p S)
  rank : Set E → ℕ
  rank_empty : rank ∅ = 0
  rank_cl : ∀ S, rank (cl S) = rank S
  rank_insert : ∀ S p, p ∉ cl S → rank (insert p S) = rank S + 1

namespace FiniteClosureMatroid

variable {E : Type*} [Finite E] (M : FiniteClosureMatroid E)

abbrev Flats := {S : Set E // M.cl S = S}

instance : BoundedOrder M.Flats where
  top := ⟨Set.univ, Set.Subset.antisymm (Set.subset_univ _) (M.extensive _)⟩
  le_top _ := Set.subset_univ _
  bot := ⟨M.cl ∅, M.idem ∅⟩
  bot_le x := (show M.cl ∅ ≤ M.cl x.val from M.mono (Set.empty_subset _)).trans_eq x.2

def flatRank (x : M.Flats) := M.rank x.val

def dualChowPoly : Pol := dualChow M.flatRank

end FiniteClosureMatroid

/- Using all vectors retains parallel copies and the zero loop. The
rank-preserving isomorphism below identifies the actual lattice of flats. -/
abbrev Ground17 := (K17 × K17) ⊕ K17

private def pts (b : Box K17) : Set Ground17 :=
  Sum.elim (fun v => v ∈ b.1) (fun a => a ∈ b.2)

private theorem pts_le {x y : Box K17} : pts x ⊆ pts y ↔ x ≤ y := by
  constructor
  · intro h
    exact ⟨fun v hv => h (show Sum.inl v ∈ pts x from hv),
      fun a ha => h (show Sum.inr a ∈ pts x from ha)⟩
  · rintro h (v | a) hp
    · exact h.1 hp
    · exact h.2 hp

private def rawSpan (S : Set Ground17) : Box K17 :=
  (Submodule.span F (Sum.inl ⁻¹' S), Sum.inr ⁻¹' S)

private theorem rawSpan_le (S : Set Ground17) (b : Box K17) :
    rawSpan S ≤ b ↔ S ⊆ pts b := by
  constructor
  · rintro h (v | a) hp
    · exact h.1 (Submodule.subset_span (show v ∈ Sum.inl ⁻¹' S from hp))
    · exact h.2 hp
  · intro h
    refine ⟨Submodule.span_le.mpr ?_, ?_⟩
    · intro v hv
      exact h (show Sum.inl v ∈ S from hv)
    · intro a ha
      exact h (show Sum.inr a ∈ S from ha)

private def spanPts (S : Set Ground17) : Flat K17 :=
  closeBox (generator K17) (rawSpan S)

private theorem spanPts_le (S : Set Ground17) (x : Flat K17) :
    spanPts S ≤ x ↔ S ⊆ pts x.val := by
  rw [← rawSpan_le]
  exact ⟨fun h => (extensive _ _).trans h, fun h => (hull_mono _ h).trans_eq x.2⟩

private theorem subset_spanPts (S : Set Ground17) : S ⊆ pts (spanPts S).val :=
  (spanPts_le S _).mp le_rfl

private theorem spanPts_mono : Monotone spanPts := fun S T h =>
  (spanPts_le S _).mpr (h.trans (subset_spanPts T))

private theorem spanPts_pts (x : Flat K17) : spanPts (pts x.val) = x :=
  le_antisymm ((spanPts_le _ _).mpr (fun _ h => h))
    (show x.val ≤ (spanPts (pts x.val)).val from pts_le.mp (subset_spanPts _))

private theorem bounded_flat (b : Box K17) (h : wt K17 b ≤ 4) :
    ∃ x : Flat K17, b ≤ x.val ∧ rk K17 x ≤ wt K17 b := by
  rcases lt_or_eq_of_le h with hl | he
  · let x := lowFlat K17 b hl
    exact ⟨x, le_rfl, ((low_rank K17 degree17 hl x).mpr rfl).le⟩
  · by_cases cap : ∃ c, b ≤ block K17 c
    · obtain ⟨c,hc⟩ := cap
      exact ⟨blockFlat K17 c, hc, (block_rank K17 degree17 c).le.trans he.ge⟩
    · let x : Flat K17 :=
        ⟨b, closed_gen (G := generator K17) (Or.inr (Or.inl ⟨he, cap⟩))⟩
      have hx := (rank_four K17 degree17 x).mpr (Or.inl ⟨he, cap⟩)
      exact ⟨x, le_rfl, hx.le.trans he.ge⟩

private def adjoinPoint (x : Box K17) : Ground17 → Box K17
  | .inl v => (grow x.1 v, x.2)
  | .inr a => (x.1, insert a x.2)

private theorem adjoin_spec (x : Box K17) (p : Ground17) (hn : p ∉ pts x) :
    x ≤ adjoinPoint x p ∧ p ∈ pts (adjoinPoint x p) ∧
      wt K17 (adjoinPoint x p) = wt K17 x + 1 := by
  classical
  cases p with
  | inl v =>
    refine ⟨⟨le_sup_left, le_rfl⟩, ?_, ?_⟩
    · exact (show Submodule.span F {v} ≤ grow x.1 v from le_sup_right)
        (Submodule.subset_span (by simp))
    · change Module.finrank F (grow x.1 v) + x.2.ncard =
        Module.finrank F x.1 + x.2.ncard + 1
      rw [grow_dim (show v ∉ x.1 from hn)]
      omega
  | inr a =>
    refine ⟨⟨le_rfl, Set.subset_insert _ _⟩, Set.mem_insert _ _, ?_⟩
    have ha : a ∉ x.2 := hn
    have hi : members (insert a x.2) = insert a (members x.2) := by
      ext t
      simp
    have hcard : (insert a x.2).ncard = x.2.ncard + 1 := by
      rw [← members_card, hi, Finset.card_insert_of_notMem (by simpa using ha), members_card]
    change Module.finrank F x.1 + (insert a x.2).ncard =
      Module.finrank F x.1 + x.2.ncard + 1
    omega

private theorem span_step (S : Set Ground17) (p : Ground17)
    (hp : p ∉ pts (spanPts S).val) :
    rk K17 (spanPts (insert p S)) = rk K17 (spanPts S) + 1 := by
  let x := spanPts S
  let y := spanPts (insert p S)
  change rk K17 y = rk K17 x + 1
  have hy : p ∈ pts y.val := subset_spanPts _ (Set.mem_insert _ _)
  have hxy : x < y := lt_of_le_of_ne (spanPts_mono (Set.subset_insert _ _)) (by
    intro he
    exact hp (show p ∈ pts x.val by rw [he]; exact hy))
  obtain ⟨_, strict, ht⟩ := ranked K17 degree17
  have lower := strict hxy
  by_cases hl : rk K17 x < 4
  · have hx : wt K17 x.val = rk K17 x := (low_rank K17 degree17 hl x).mp rfl
    let b := adjoinPoint x.val p
    obtain ⟨hxb, hpb, hw⟩ := adjoin_spec x.val p hp
    have hb : wt K17 b = rk K17 x + 1 := hw.trans (congrArg (· + 1) hx)
    obtain ⟨t, hbt, hr⟩ := bounded_flat b (by omega)
    have hyb : insert p S ⊆ pts b :=
      Set.insert_subset hpb ((subset_spanPts S).trans (pts_le.mpr hxb))
    have hyt : y ≤ t := (spanPts_le _ _).mpr (hyb.trans (pts_le.mpr hbt))
    have upper := strict.monotone hyt
    omega
  · have upper := strict.monotone (show y ≤ ⊤ from le_top)
    omega

private theorem span_exchange (S : Set Ground17) (p q : Ground17)
    (hp : p ∉ pts (spanPts S).val) (hq : p ∈ pts (spanPts (insert q S)).val) :
    q ∈ pts (spanPts (insert p S)).val := by
  have qout : q ∉ pts (spanPts S).val := by
    intro hin
    have hle := (spanPts_le (insert q S) (spanPts S)).mpr
      (Set.insert_subset hin (subset_spanPts S))
    exact hp ((pts_le.mpr (show (spanPts (insert q S)).val ≤ (spanPts S).val from hle)) hq)
  have hle : spanPts (insert p S) ≤ spanPts (insert q S) :=
    (spanPts_le _ _).mpr (Set.insert_subset hq
      ((Set.subset_insert q S).trans (subset_spanPts _)))
  have he : spanPts (insert p S) = spanPts (insert q S) := by
    by_contra hn
    have hlt := (ranked K17 degree17).2.1 (lt_of_le_of_ne hle hn)
    rw [span_step S p hp, span_step S q qout] at hlt
    exact lt_irrefl _ hlt
  rw [he]
  exact subset_spanPts _ (Set.mem_insert _ _)

def model17 : FiniteClosureMatroid Ground17 where
  cl S := pts (spanPts S).val
  extensive := subset_spanPts
  mono := fun _ _ h => pts_le.mpr (spanPts_mono h)
  idem S := congrArg (fun x : Flat K17 => pts x.val) (spanPts_pts (spanPts S))
  exchange := span_exchange
  rank S := rk K17 (spanPts S)
  rank_empty := by
    have he : spanPts ∅ = ⊥ := bot_unique ((spanPts_le _ _).mpr (Set.empty_subset _))
    rw [he]
    exact (ranked K17 degree17).1
  rank_cl S := congrArg (rk K17) (spanPts_pts (spanPts S))
  rank_insert := span_step

def modelFlatIso : Flat K17 ≃o model17.Flats where
  toFun x := ⟨pts x.val, congrArg (fun y : Flat K17 => pts y.val) (spanPts_pts x)⟩
  invFun x := spanPts x.val
  left_inv := spanPts_pts
  right_inv x := Subtype.ext x.2
  map_rel_iff' := by intro x y; exact pts_le

private theorem flags_iso {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [Finite P] [Finite Q] (e : P ≃o Q) (r : P → ℕ) (s : Q → ℕ)
    (h : ∀ x, s (e x) = r x) (rs : List ℕ) (x : P) :
    flags s rs (e x) = flags r rs x := by
  induction rs generalizing x with
  | nil => rfl
  | cons i rs ih =>
    let k : Layer r x i ≃ Layer s (e x) i :=
      { toFun := fun y => ⟨e y.val, e.monotone y.2.1, (h _).trans y.2.2⟩
        invFun := fun y => ⟨e.symm y.val, by simpa using e.symm.monotone y.2.1, by
          rw [← h, e.apply_symm_apply]
          exact y.2.2⟩
        left_inv := fun y => Subtype.ext (e.symm_apply_apply _)
        right_inv := fun y => Subtype.ext (e.apply_symm_apply _) }
    change (∑ y : Layer s (e x) i, flags s rs y.val) =
      ∑ y : Layer r x i, flags r rs y.val
    rw [← k.sum_comp (fun y : Layer s (e x) i => flags s rs y.val)]
    exact Finset.sum_congr rfl fun y _ => ih y.val

theorem model_certificate :
    model17.rank Set.univ = 5 ∧ model17.dualChowPoly = (gamma (actual K17)).expand := by
  let r := model17.flatRank
  let e := modelFlatIso
  have pres (x : Flat K17) : r (e x) = rk K17 x := by
    change rk K17 (spanPts (pts x.val)) = rk K17 x
    rw [spanPts_pts]
  have hb : r ⊥ = 0 := by rw [← e.map_bot, pres, (ranked K17 degree17).1]
  have ht : r ⊤ = 5 := by rw [← e.map_top, pres, (ranked K17 degree17).2.2]
  refine ⟨ht, (rankFive r hb ht).trans ?_⟩
  apply congrArg (fun f : List ℕ → ℤ => (gamma f).expand)
  funext rs
  change (flags r rs ⊤ : ℤ) = (flags (rk K17) rs ⊤ : ℤ)
  rw [← e.map_top]
  exact congrArg Int.ofNat (flags_iso e (rk K17) r pres rs ⊤)

end Chow17

open Chow17 in
theorem conjecture_7_3_false :
    ∃ M : FiniteClosureMatroid Ground17, M.rank Set.univ = 5 ∧
      ∃ z : ℂ, (M.dualChowPoly.map (Int.castRingHom ℂ)).IsRoot z ∧ z.im ≠ 0 := by
  obtain ⟨ht, hpoly⟩ := model_certificate
  refine ⟨model17, ht, ?_⟩
  rw [hpoly]
  exact (gamma (actual K17)).expand_nonreal_root (quartic_certificate K17 degree17).2

end

#print axioms Chow17.gamma_nonreal_root
#print axioms Chow17.Gamma.expand_nonreal_root
#print axioms Chow17.rankFive
#print axioms Chow17.ranked
#print axioms Chow17.low_flag_count
#print axioms Chow17.hyperplane_flag_count
#print axioms Chow17.quartic_certificate
#print axioms Chow17.model_certificate
#print axioms conjecture_7_3_false
```

A quadratic gamma polynomial with negative discriminant yields a nonreal root of its gamma expansion; applied to the rank-five matroid constructed from \(\mathbb F_{17^4}/\mathbb F_{17}\), this refutes Conjecture 7.3.

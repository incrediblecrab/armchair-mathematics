```lean
import Mathlib

noncomputable section

open scoped BigOperators
open Module

namespace Chow17

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem quadratic_root (a b c : ℂ) (ha : a ≠ 0) :
    ∃ z : ℂ, a * z ^ 2 + b * z + c = 0 := by
  classical
  let p : Polynomial ℂ :=
    Polynomial.monomial 2 a + Polynomial.monomial 1 b + Polynomial.monomial 0 c
  have hp : p.natDegree ≠ 0 := by
    intro h
    have hz : p.coeff 2 = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    apply ha
    simpa [p, Polynomial.coeff_monomial] using hz
  obtain ⟨z, hz⟩ : ∃ z : ℂ, p.IsRoot z := by
    first
    | exact IsAlgClosed.exists_root p hp
    | exact IsAlgClosed.exists_root hp
    | exact?
  exact ⟨z, by
    simpa [Polynomial.IsRoot, p, Polynomial.eval_monomial] using hz⟩

/-- Only the identity away from the pole is needed. In fact no sign
assumption on the coefficients other than the discriminant inequality is needed. -/
theorem gamma_pullback_nonreal {a b c : ℝ} {d : ℕ} {H : ℂ → ℂ}
    (hdisc : b ^ 2 - 4 * a * c < 0)
    (hH : ∀ z : ℂ, 1 + z ≠ 0 →
      H z = (1 + z) ^ d *
        ((c : ℂ) * (z / (1 + z) ^ 2) ^ 2 + (b : ℂ) * (z / (1 + z) ^ 2) + a)) :
    ∃ z : ℂ, H z = 0 ∧ z.im ≠ 0 := by
  have hc : c ≠ 0 := by
    rintro rfl
    nlinarith [sq_nonneg b]
  obtain ⟨w, hw⟩ := quadratic_root (c : ℂ) b a (by exact_mod_cast hc)
  have noReal (r : ℝ) : c * r ^ 2 + b * r + a ≠ 0 := by
    intro h
    have hs : (2 * c * r + b) ^ 2 = b ^ 2 - 4 * a * c := by
      linear_combination 4 * c * h
    nlinarith [sq_nonneg (2 * c * r + b)]
  have hwr (r : ℝ) : w ≠ (r : ℂ) := by
    intro h
    rw [h] at hw
    apply noReal r
    exact_mod_cast hw
  have hw0 : w ≠ 0 := by simpa using hwr 0
  obtain ⟨z, hz⟩ := quadratic_root w (2 * w - 1) w hw0
  have hf : z = w * (1 + z) ^ 2 := by linear_combination -hz
  have hd : 1 + z ≠ 0 := by
    intro h
    have hz0 : z = 0 := by simpa [h] using hf
    simp [hz0] at h
  have he : z / (1 + z) ^ 2 = w := (div_eq_iff (pow_ne_zero _ hd)).2 hf
  refine ⟨z, ?_, ?_⟩
  · rw [hH z hd, he, hw, mul_zero]
  · intro h
    have hr : (z.re : ℂ) = z :=
      Complex.ext (by simp) (by simpa using h.symm)
    apply hwr (z.re / (1 + z.re) ^ 2)
    calc
      w = z / (1 + z) ^ 2 := he.symm
      _ = ((z.re / (1 + z.re) ^ 2 : ℝ) : ℂ) := by
        simp only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_add,
          Complex.ofReal_one, hr]

abbrev Pol := Polynomial ℤ
local notation "X₀" => (Polynomial.X : Pol)

structure Gamma where
  a : ℤ
  b : ℤ
  c : ℤ

def Gamma.disc (g : Gamma) : ℤ := g.b ^ 2 - 4 * g.a * g.c

def Gamma.expand (g : Gamma) : Pol :=
  Polynomial.C g.a * (1 + X₀)^4 +
  Polynomial.C g.b * X₀ * (1 + X₀)^2 + Polynomial.C g.c * X₀^2

theorem Gamma.nonreal_root (g : Gamma) (h : g.disc < 0) :
    ∃ z : ℂ, (g.expand.map (Int.castRingHom ℂ)).IsRoot z ∧ z.im ≠ 0 := by
  apply gamma_pullback_nonreal (a := (g.a : ℝ)) (b := (g.b : ℝ)) (c := (g.c : ℝ))
    (d := 4) (H := fun z => (g.expand.map (Int.castRingHom ℂ)).eval z)
  · exact_mod_cast (show g.b ^ 2 - 4 * g.a * g.c < 0 from h)
  · intro z hz
    simp [Gamma.expand] <;> push_cast <;> field_simp [hz] <;> ring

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

def gamma (f : List ℕ → ℤ) : Gamma :=
  ⟨ie [4,3,2,1] f, ie [4,3,2] f + ie [4,3,1] f + ie [4,2,1] f,
    ie [4,2] f⟩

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

/-- Bottom-to-top entry of the two-register incidence inverse from the
accepted files. Its definition does not use the flag census. -/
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
      invFun := fun i => if h : p i then Sum.inl ⟨i,h⟩ else Sum.inr ⟨i,h⟩
      left_inv := by rintro (⟨i,h⟩ | ⟨i,h⟩) <;> simp [h]
      right_inv := by intro i; by_cases h : p i <;> simp [h] }
  have he := Nat.card_congr e
  rw [Nat.card_sum] at he
  omega

private def draws (q d : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, r => (q^d - q^r) * draws q d k (r+1)

private def gauss (q d k : ℕ) := draws q d k 0 / draws q k k 0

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

private instance finiteSubs [Finite W] : Finite (Submodule F W) :=
  Finite.of_injective (fun U : Submodule F W => (U : Set W)) SetLike.coe_injective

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

private def binom (n k : ℕ) := n.descFactorial k / k.factorial

private theorem choose_fast (n k : ℕ) : n.choose k = binom n k :=
  Nat.choose_eq_descFactorial_div_factorial ..

private def members {T : Type*} [Fintype T] (A : Set T) : Finset T := by
  classical exact A.toFinset

@[simp] private theorem mem_members {T : Type*} [Fintype T] {A : Set T} {x : T} :
    x ∈ members A ↔ x ∈ A := by classical simp [members]

private theorem coe_members {T : Type*} [Fintype T] (A : Set T) :
    (members A : Set T) = A := Set.ext fun _ => mem_members

private theorem members_coe {T : Type*} [Fintype T] (a : Finset T) :
    members (a : Set T) = a := Finset.ext fun _ => mem_members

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
      right_inv := fun b => Subtype.ext (members_coe b.val) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    show S = (members A).powersetCard j from rfl, Finset.card_powersetCard,
    members_card, choose_fast]

instance prime17 : Fact (Nat.Prime 17) := ⟨by decide⟩

abbrev F := ZMod 17
abbrev K := GaloisField 17 4
abbrev V := K × K
abbrev Box := Submodule F V × Set K
abbrev Params := K × K × K × K

noncomputable instance fieldEnumeration : Fintype K := Fintype.ofFinite _

private theorem dimK : Module.finrank F K = 4 := by
  apply GaloisField.finrank <;> decide

private theorem cardK : Fintype.card K = 17 ^ 4 := by
  simpa only [ZMod.card, dimK] using (Module.card_eq_pow_finrank :
    Fintype.card K = Fintype.card F ^ Module.finrank F K)

private theorem params_card : Nat.card Params = 17 ^ 16 := by
  simp only [Params, Nat.card_eq_fintype_card, Fintype.card_prod, cardK]
  decide

def wt (x : Box) := Module.finrank F x.1 + x.2.ncard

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

private def close (v : Box) : Flat :=
  ⟨hull v, le_antisymm
    (le_sInf fun _ hz => hull_le hz.1 (hull_le hz.1 hz.2)) (le_hull _)⟩

private def lowFlat (x : Box) (h : wt x < 4) : Flat := ⟨x, hull_gen (Or.inl h)⟩

private def blockFlat (c : Params) : Flat :=
  ⟨block c, hull_gen (Or.inr (Or.inr ⟨c,rfl⟩))⟩

instance flatBounds : BoundedOrder Flat where
  top := ⟨⊤, top_unique (le_hull _)⟩
  le_top x := (show x.val ≤ (⊤ : Box) from le_top)
  bot := lowFlat ⊥ (by rw [bot_weight]; decide)
  bot_le x := (show (⊥ : Box) ≤ x.val from bot_le)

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

private theorem rank_bot : rank ⊥ = 0 :=
  (rank_low (by decide) _).mpr bot_weight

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

/- Use the finite matroid flats axioms: the ground set is a flat, flats
are intersection-closed, and the covers of each flat partition its
complement. The order and rank used for the polynomial are certified
to be inclusion and the ordinary cover-by-cover matroid rank. -/
structure MatroidByFlats (E P : Type*) [Finite E] [Finite P]
    [PartialOrder P] [BoundedOrder P] where
  carrier : P → Set E
  inclusion : ∀ x y, carrier x ⊆ carrier y ↔ x ≤ y
  ground_flat : carrier ⊤ = Set.univ
  intersection_flat : ∀ x y, ∃ t, carrier t = carrier x ∩ carrier y
  cover_partition : ∀ x e, e ∉ carrier x → ∃! y, x ⋖ y ∧ e ∈ carrier y
  rk : P → ℕ
  rk_bot : rk ⊥ = 0
  rk_cover : ∀ x y, x ⋖ y → rk y = rk x + 1

def MatroidByFlats.chow {E P : Type*} [Finite E] [Finite P]
    [PartialOrder P] [BoundedOrder P] (M : MatroidByFlats E P) : Pol :=
  dualChow M.rk

abbrev Point := {U : Submodule F V // Module.finrank F U = 1} ⊕ K

private def place : Point → Box
  | .inl U => (U.val, ∅)
  | .inr a => (⊥, {a})

private def pts (x : Box) : Set Point := {p | place p ≤ x}

private theorem pts_subset (x y : Box) : pts x ⊆ pts y ↔ x ≤ y := by
  constructor
  · intro h
    constructor
    · intro v hv
      by_cases hv0 : v = 0
      · simpa only [hv0] using y.1.zero_mem
      let U := Submodule.span F ({v} : Set V)
      have hU : Module.finrank F U = 1 := by
        change Module.finrank F ↥(Submodule.span F ({v} : Set V)) = 1
        first | exact finrank_span_singleton hv0 | exact finrank_span_singleton F hv0
      have hx : U ≤ x.1 := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv)
      have hy : place (.inl ⟨U,hU⟩) ≤ y :=
        h (show (.inl ⟨U,hU⟩ : Point) ∈ pts x from ⟨hx, Set.empty_subset _⟩)
      exact (show U ≤ y.1 from hy.1) (Submodule.subset_span (Set.mem_singleton v))
    · intro a ha
      have hy : place (.inr a) ≤ y :=
        h (show (.inr a : Point) ∈ pts x from ⟨bot_le, Set.singleton_subset_iff.mpr ha⟩)
      exact hy.2 (Set.mem_singleton a)
  · exact fun h _ hp => (show place _ ≤ x from hp).trans h

private theorem wt_adjoin (x : Box) (p : Point) : wt (x ⊔ place p) ≤ wt x + 1 := by
  classical
  cases p with
  | inl U =>
    change Module.finrank F ↥(x.1 ⊔ U.val) + (x.2 ∪ ∅).ncard ≤
      Module.finrank F x.1 + x.2.ncard + 1
    rw [Set.union_empty]
    have h := Submodule.finrank_sup_add_finrank_inf_eq x.1 U.val
    rw [U.2] at h
    omega
  | inr a =>
    change Module.finrank F ↥(x.1 ⊔ ⊥) + (x.2 ∪ {a}).ncard ≤
      Module.finrank F x.1 + x.2.ncard + 1
    rw [sup_bot_eq]
    have he : members (x.2 ∪ {a}) = insert a (members x.2) := by
      ext t
      simp [or_comm]
    have h : (x.2 ∪ {a}).ncard ≤ x.2.ncard + 1 := by
      rw [← members_card (x.2 ∪ {a}), ← members_card x.2, he]
      first
      | exact Finset.card_insert_le _ _
      | by_cases hm : a ∈ members x.2 <;> simp [hm]
    omega

private theorem rank_close_le (v : Box) (hv : wt v ≤ 4) : rank (close v) ≤ wt v := by
  classical
  by_cases hl : wt v < 4
  · have he : close v = lowFlat v hl := Subtype.ext (hull_gen (Or.inl hl))
    rw [he]
    exact ((rank_low hl _).2 rfl).le
  have e : wt v = 4 := by omega
  by_cases hc : ∃ c, v ≤ block c
  · obtain ⟨c,hc⟩ := hc
    have h : close v ≤ blockFlat c := hull_le (Or.inr (Or.inr ⟨c,rfl⟩)) hc
    exact (rank_strict.monotone h).trans_eq ((rank_block c).trans e.symm)
  · have hfix : (close v).val = v := hull_gen (Or.inr (Or.inl ⟨e,hc⟩))
    have hr : rank (close v) = 4 := (four_iff _).2
      (Or.inl (by rw [hfix]; exact ⟨e,hc⟩))
    exact (hr.trans e.symm).le

private theorem nextFlat (x : Flat) (p : Point) (hp : p ∉ pts x.val) :
    ∃ y : Flat, x < y ∧ p ∈ pts y.val ∧ rank y = rank x + 1 ∧
      ∀ z : Flat, x ≤ z → p ∈ pts z.val → y ≤ z := by
  let v := x.val ⊔ place p
  let y := close v
  have hx : x ≤ y := (le_sup_left : x.val ≤ v).trans (le_hull v)
  have hy : p ∈ pts y.val := (le_sup_right : place p ≤ v).trans (le_hull v)
  have hlt : x < y := lt_of_le_of_ne hx (fun he => hp (he.symm ▸ hy))
  have hr := rank_strict hlt
  have hu : rank y ≤ rank x + 1 := by
    by_cases h : rank x < 4
    · have hw := (rank_low h x).mp rfl
      have hv : wt v ≤ rank x + 1 := (wt_adjoin x.val p).trans_eq (congrArg (· + 1) hw)
      exact (rank_close_le v (by omega)).trans hv
    · have h5 : rank y ≤ 5 := (rank_strict.monotone (le_top : y ≤ ⊤)).trans_eq rank_top
      omega
  refine ⟨y,hlt,hy,by omega,?_⟩
  intro z hxz hpz
  have hvz : v ≤ z.val := sup_le (show x.val ≤ z.val from hxz) hpz
  exact (hull_mono hvz).trans_eq z.2

private theorem cover_of_step {x y : Flat} (h : x < y) (hr : rank y = rank x + 1) :
    x ⋖ y := by
  refine ⟨h, ?_⟩
  intro z hxz hzy
  have := rank_strict hxz
  have := rank_strict hzy
  omega

private theorem eq_cover {x v y : Flat} (hy : x ⋖ y) (hv : x < v) (hle : v ≤ y) :
    v = y := by
  by_contra hn
  have h := lt_of_le_of_ne hle hn
  first | exact hy.2 hv h | exact hy.2 v hv h

def matroid17 : MatroidByFlats Point Flat where
  carrier x := pts x.val
  inclusion x y := pts_subset x.val y.val
  ground_flat := Set.eq_univ_of_forall (fun p => (le_top : place p ≤ ⊤))
  intersection_flat x y := by
    let v := x.val ⊓ y.val
    have hv : hull v = v := le_antisymm
      (le_inf ((hull_mono (inf_le_left : v ≤ x.val)).trans_eq x.2)
        ((hull_mono (inf_le_right : v ≤ y.val)).trans_eq y.2)) (le_hull v)
    refine ⟨⟨v,hv⟩, ?_⟩
    ext p
    change place p ≤ x.val ⊓ y.val ↔ place p ≤ x.val ∧ place p ≤ y.val
    exact ⟨fun h => ⟨h.trans inf_le_left, h.trans inf_le_right⟩, fun h => le_inf h.1 h.2⟩
  cover_partition x p hp := by
    obtain ⟨v,hv,hp',hr,hm⟩ := nextFlat x p hp
    refine ⟨v, ⟨cover_of_step hv hr,hp'⟩, ?_⟩
    intro y hy
    exact (eq_cover hy.1 hv (hm y hy.1.1.le hy.2)).symm
  rk := rank
  rk_bot := rank_bot
  rk_cover x y h := by
    classical
    obtain ⟨p,hpy,hpx⟩ : ∃ p, p ∈ pts y.val ∧ p ∉ pts x.val := by
      by_contra! hn
      exact h.1.not_ge ((pts_subset y.val x.val).mp hn)
    obtain ⟨v,hv,_,hr,hm⟩ := nextFlat x p hpx
    exact (congrArg rank (eq_cover h hv (hm y h.1.le hpy))).symm.trans hr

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

private def ways : List ℕ → ℕ → ℕ → ℕ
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

private theorem low_flag_count (rs : List ℕ) (hr : ∀ i ∈ rs, i < 4) :
    flags rank rs ⊤ = ways rs 8 (17^4) :=
  (prefix_count rs hr ⊤).trans (congrArg₂ (ways rs) top_dim top_aux)

private def capturedEquiv (i j : ℕ) (hij : i+j = 4) :
    (Σ c : Params, Below (block c) i j) ≃
      {x : Cell i j // ∃ c, x.val ≤ block c} := by
  let f : (Σ c : Params, Below (block c) i j) →
      {x : Cell i j // ∃ c, x.val ≤ block c} :=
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

private def oldWays (i j : ℕ) : ℕ :=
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
  | ⟨none,c⟩ => ⟨blockFlat c,le_top,rank_block c⟩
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

private def actual (s : List ℕ) : ℤ := flags rank s ⊤

theorem discriminant17 :
    (gamma actual).disc = -11062769241414341239970603495681493737981374532130995 := by
  have lo (s : List ℕ) (hs : s.all (fun i => decide (i < 4)) = true) :
      actual s = (ways s 8 (17^4) : ℤ) :=
    congrArg Int.ofNat (low_flag_count s (by simpa using hs))
  have hi (s : List ℕ) (hs : s.all (fun i => decide (i < 4)) = true) :
      actual (4 :: s) = (highWays s : ℤ) :=
    congrArg Int.ofNat (hyperplane_flag_count s (by simpa using hs))
  simp (disch := decide) only [Gamma.disc, gamma, ie, hi, lo]
  decide +kernel

theorem matroid17_nonreal_root :
    ∃ z : ℂ, (matroid17.chow.map (Int.castRingHom ℂ)).IsRoot z ∧ z.im ≠ 0 := by
  have he : matroid17.chow = (gamma actual).expand := rankFive rank rank_bot rank_top
  rw [he]
  apply Gamma.nonreal_root
  rw [discriminant17]
  decide

end Chow17

open Chow17 in
theorem conjecture_7_3_false :
    ∃ M : MatroidByFlats Point Flat, M.rk ⊤ = 5 ∧
      ∃ z : ℂ, (M.chow.map (Int.castRingHom ℂ)).IsRoot z ∧ z.im ≠ 0 :=
  ⟨matroid17, rank_top, matroid17_nonreal_root⟩

end

#print axioms Chow17.gamma_pullback_nonreal
#print axioms Chow17.Gamma.nonreal_root
#print axioms Chow17.rankFive
#print axioms Chow17.matroid17
#print axioms Chow17.discriminant17
#print axioms Chow17.matroid17_nonreal_root
#print axioms conjecture_7_3_false
```

A negative quadratic gamma discriminant gives a nonreal root of the pullback, yielding a rank-five counterexample to Conjecture 7.3 in the finite-matroid flats-axiom presentation.

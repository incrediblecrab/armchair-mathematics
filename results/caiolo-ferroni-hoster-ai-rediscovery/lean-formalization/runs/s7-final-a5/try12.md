```lean
import Mathlib

noncomputable section

open scoped BigOperators
open Module

namespace CFH17

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

abbrev Pol := Polynomial ℤ
abbrev Row (P : Type*) := P → Pol
local notation "X₀" => (Polynomial.X : Pol)

abbrev Layer {P : Type*} [Preorder P] (r : P → ℕ) (t : P) (i : ℕ) :=
  {p : P // p ≤ t ∧ r p = i}

private noncomputable instance layerEnum {P : Type*} [Preorder P] [Finite P]
    (r : P → ℕ) (t : P) (i : ℕ) : Fintype (Layer r t i) :=
  Fintype.ofFinite _

private abbrev Lower {P : Type*} [Preorder P] (t : P) := {p : P // p < t}

private noncomputable instance lowerEnum {P : Type*} [Preorder P] [Finite P]
    (t : P) : Fintype (Lower t) := Fintype.ofFinite _

def flags {P : Type*} [Preorder P] [Finite P] (r : P → ℕ) :
    List ℕ → P → ℕ
  | [], _ => 1
  | i :: s, t => ∑ p : Layer r t i, flags r s p.val

private def ie {A : Type*} [Sub A] : List ℕ → (List ℕ → A) → A
  | [], f => f []
  | i :: s, f => ie s (fun t => f (i :: t)) - ie s f

structure Gamma where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq

private def gamma (f : List ℕ → ℤ) : Gamma :=
  ⟨ie [4,3,2,1] f, ie [4,3,2] f + ie [4,3,1] f + ie [4,2,1] f,
    ie [4,2] f⟩

def Gamma.expand (g : Gamma) : Pol :=
  Polynomial.C g.a * (1 + X₀)^4 +
  Polynomial.C g.b * X₀ * (1 + X₀)^2 + Polynomial.C g.c * X₀^2

section Incidence

variable {P : Type*} [PartialOrder P] [Finite P]

/-- Right incidence convolution with diagonal one and strict entry `w` of
the rank difference. In particular, the second factor is on the right. -/
def act (r : P → ℕ) (w : ℕ → Pol) (f : Row P) (t : P) : Pol :=
  f t + ∑ s : Lower t, w (r t - r s.val) * f s.val

private def D (d : ℕ) : Pol := (-X₀)^d
private def Z (d : ℕ) : Pol := (-1)^d

/-- Since `χ = ζ⁻¹ ζ.rev`, its signed reverse is `ζ(-X)⁻¹ ζ(-1)`. -/
def signedReverseChi (r : P → ℕ) (v : Row P) : Row P :=
  act r Z (Function.invFun (act r D) v)

private def exactQuot (p : Pol) : Pol :=
  Function.invFun (fun q : Pol => (1 - X₀) * q) p

private theorem exactQuot_mul (p : Pol) : exactQuot ((1 - X₀) * p) = p := by
  have hn : (1 - X₀) ≠ 0 := by
    intro h
    have e := congrArg (fun q : Pol => q.eval 0) h
    simp at e
  exact Function.leftInverse_invFun
    (show Function.Injective (fun q : Pol => (1 - X₀) * q) from
      fun _ _ h => mul_left_cancel₀ hn h) p

/-- Right multiplication by the negative reduced kernel:
`(1-X)(-κ̄) = κ - Xδ`, including the diagonal. -/
def negReduced (r : P → ℕ) (v : Row P) (t : P) : Pol :=
  exactQuot (signedReverseChi r v t - X₀ * v t)

private def delta (b t : P) : Pol := by classical exact if t = b then 1 else 0

/-- CFH Definitions 2.4, 2.8 and 3.1: the `(b,t)` entry of `(-κ̄)⁻¹`
for the signed reverse characteristic kernel. -/
def paperDualChow (r : P → ℕ) (b t : P) : Pol :=
  Function.invFun (negReduced r) (delta b) t

private def solve (r : P → ℕ) (hr : StrictMono r) (w : ℕ → Pol)
    (v : Row P) (t : P) : Pol :=
  v t - ∑ s : Lower t, w (r t - r s.val) * solve r hr w v s.val
termination_by r t
decreasing_by exact hr s.property

private theorem solve_entry (r : P → ℕ) (hr : StrictMono r) (w : ℕ → Pol)
    (v : Row P) (t : P) :
    solve r hr w v t =
      v t - ∑ s : Lower t, w (r t - r s.val) * solve r hr w v s.val := by
  conv_lhs => rw [solve]

private theorem solve_act (r : P → ℕ) (hr : StrictMono r) (w : ℕ → Pol)
    (f : Row P) : solve r hr w (act r w f) = f := by
  suffices H : ∀ n : ℕ, ∀ t : P, r t = n → solve r hr w (act r w f) t = f t by
    funext t
    exact H _ t rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t ht
    have hs :
        (∑ s : Lower t, w (r t - r s.val) * solve r hr w (act r w f) s.val) =
        ∑ s : Lower t, w (r t - r s.val) * f s.val := by
      apply Finset.sum_congr rfl
      intro s _
      rw [ih _ ((hr s.property).trans_eq ht) s.val rfl]
    rw [solve_entry, hs]
    unfold act
    abel

private def tri (r : P → ℕ) (hr : StrictMono r) (w : ℕ → Pol) : Row P ≃ Row P where
  toFun := act r w
  invFun := solve r hr w
  left_inv := solve_act r hr w
  right_inv v := by
    funext t
    change solve r hr w v t + _ = v t
    rw [solve_entry]
    abel

private def G : ℕ → Pol
  | 0 => 1
  | d+1 => D (d+1) - G d

private theorem G_reduce (d : ℕ) :
    (1 - X₀) * G d = Z d - X₀ * D d := by
  induction d with
  | zero => simp [G, Z, D]
  | succ d ih =>
    change (1 - X₀) * (D (d+1) - G d) = _
    rw [mul_sub, ih]
    simp only [D, Z, pow_succ]
    ring

private theorem reduction (r : P → ℕ) (f : Row P) (t : P) :
    (1 - X₀) * act r G f t = act r Z f t - X₀ * act r D f t := by
  simp only [act, mul_add, Finset.mul_sum, ← mul_assoc, G_reduce]
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib]
  abel

private theorem neg_act (r : P → ℕ) (hr : StrictMono r) (f : Row P) :
    negReduced r (act r D f) = act r G f := by
  have h := Function.leftInverse_invFun (tri r hr D).injective f
  change Function.invFun (act r D) (act r D f) = f at h
  funext t
  change exactQuot (act r Z (Function.invFun (act r D) (act r D f)) t -
    X₀ * act r D f t) = _
  rw [h, ← reduction, exactQuot_mul]

theorem negReduced_bijective (r : P → ℕ) (hr : StrictMono r) :
    Function.Bijective (negReduced r) := by
  constructor
  · intro u v huv
    obtain ⟨f, hf⟩ := (tri r hr D).surjective u
    obtain ⟨g, hg⟩ := (tri r hr D).surjective v
    change act r D f = u at hf
    change act r D g = v at hg
    subst u
    subst v
    rw [neg_act r hr, neg_act r hr] at huv
    exact congrArg (act r D) ((tri r hr G).injective huv)
  · intro u
    obtain ⟨f, hf⟩ := (tri r hr G).surjective u
    exact ⟨act r D f, (neg_act r hr f).trans hf⟩

theorem reduction_exact (r : P → ℕ) (hr : StrictMono r) (v : Row P) (t : P) :
    (1 - X₀) * negReduced r v t = signedReverseChi r v t - X₀ * v t := by
  obtain ⟨f,h⟩ := (tri r hr D).surjective v
  change act r D f = v at h
  subst v
  have e := Function.leftInverse_invFun (tri r hr D).injective f
  change Function.invFun (act r D) (act r D f) = f at e
  rw [neg_act r hr, signedReverseChi, e, reduction]

private def aux (r : P → ℕ) (hr : StrictMono r) (b : P) : Row P :=
  solve r hr G (delta b)

private theorem paper_formula (r : P → ℕ) (hr : StrictMono r) (b t : P) :
    paperDualChow r b t = act r D (aux r hr b) t := by
  have he : negReduced r (act r D (aux r hr b)) = delta b :=
    (neg_act r hr _).trans ((tri r hr G).apply_symm_apply (delta b))
  have h := Function.leftInverse_invFun (negReduced_bijective r hr).1
    (act r D (aux r hr b))
  rw [he] at h
  exact congrFun h t

private def L (r : P → ℕ) (i : ℕ) : Row P →ₗ[Pol] Row P where
  toFun f t := ∑ p : Layer r t i, f p.val
  map_add' f g := by funext t; simp [Finset.sum_add_distrib]
  map_smul' c f := by
    funext t
    change (∑ p : Layer r t i, c * f p.val) = c * ∑ p : Layer r t i, f p.val
    rw [Finset.mul_sum]

private theorem layer_congr (r : P → ℕ) (i : ℕ) {f g : Row P}
    (h : ∀ p, r p = i → f p = g p) : L r i f = L r i g := by
  funext t
  change (∑ p : Layer r t i, f p.val) = ∑ p : Layer r t i, g p.val
  exact Finset.sum_congr rfl (fun p _ => h p.val p.2.2)

private def pre (w : ℕ → Pol) (v : ℕ → Row P) (d : ℕ) : ℕ → Row P
  | 0 => 0
  | n+1 => pre w v d n + w (d-n) • v n

private theorem pre_sum (w : ℕ → Pol) (v : ℕ → Row P) (d n : ℕ) (t : P) :
    pre w v d n t = ∑ i : Fin n, w (d-i.val) * v i.val t := by
  induction n with
  | zero => simp [pre]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    exact congrArg (fun a : Pol => a + w (d-n) * v n t) ih

private theorem strict_sum (r : P → ℕ) (hr : StrictMono r) (w : ℕ → Pol)
    (f : Row P) (t : P) :
    (∑ s : Lower t, w (r t - r s.val) * f s.val) =
      pre w (fun i => L r i f) (r t) (r t) t := by
  let e : (Σ i : Fin (r t), Layer r t i) ≃ Lower t :=
    { toFun := fun u => ⟨u.2.val, lt_of_le_of_ne u.2.2.1 (fun h =>
        u.1.isLt.ne (u.2.2.2.symm.trans (congrArg r h)))⟩
      invFun := fun s => ⟨⟨r s.val, hr s.2⟩, s.val, s.2.le, rfl⟩
      left_inv := by
        rintro ⟨⟨i,hi⟩,⟨p,hp,he⟩⟩
        change r p = i at he
        subst i
        rfl
      right_inv _ := rfl }
  calc
    _ = ∑ u : Σ i : Fin (r t), Layer r t i,
        w (r t - r (e u).val) * f (e u).val :=
      (e.sum_comp (fun s : Lower t => w (r t - r s.val) * f s.val)).symm
    _ = _ := by
      rw [Fintype.sum_sigma, pre_sum]
      apply Finset.sum_congr rfl
      intro i _
      change (∑ p : Layer r t i, w (r t - r p.val) * f p.val) =
        w (r t - i.val) * ∑ p : Layer r t i, f p.val
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun p _ => by rw [p.2.2])

private def layers (r : P → ℕ) (hr : StrictMono r) (b : P) (i : ℕ) : Row P :=
  L r i (aux r hr b)

private theorem aux_at (r : P → ℕ) (hr : StrictMono r) (b t : P) :
    aux r hr b t = delta b t - pre G (layers r hr b) (r t) (r t) t :=
  (solve_entry r hr G (delta b) t).trans
    (congrArg (fun a => delta b t - a) (strict_sum r hr G (aux r hr b) t))

private def word (r : P → ℕ) (s : List ℕ) (t : P) : Pol :=
  Polynomial.C (flags r s t : ℤ)

private theorem word_cons (r : P → ℕ) (i : ℕ) (s : List ℕ) :
    word r (i::s) = L r i (word r s) := by
  funext t
  change Polynomial.C ((∑ p : Layer r t i, flags r s p.val : ℕ) : ℤ) =
    ∑ p : Layer r t i, Polynomial.C (flags r s p.val : ℤ)
  rw [Nat.cast_sum, map_sum]

private theorem layers_zero (r : P → ℕ) (hr : StrictMono r) (b : P)
    (hb : r b = 0) (hbot : ∀ t, b ≤ t) : layers r hr b 0 = word r [] := by
  classical
  have h : L r 0 (aux r hr b) = L r 0 (delta b) := by
    apply layer_congr
    intro t ht
    rw [aux_at, ht]
    simp [pre]
  rw [layers, h]
  funext t
  let p : Layer r t 0 := ⟨b,hbot t,hb⟩
  change (∑ s : Layer r t 0, delta b s.val) = Polynomial.C (1 : ℤ)
  rw [Finset.sum_eq_single p]
  · simp [delta,p]
  · intro s _ hs
    have hn : s.val ≠ b := fun he => hs (Subtype.ext he)
    simp [delta,hn]
  · simp

private theorem layers_succ (r : P → ℕ) (hr : StrictMono r) (b : P)
    (hb : r b = 0) (n : ℕ) :
    layers r hr b (n+1) =
      L r (n+1) (0 - pre G (layers r hr b) (n+1) (n+1)) := by
  apply layer_congr
  intro p hp
  have hn : p ≠ b := by rintro rfl; omega
  rw [aux_at, hp]
  simp only [delta, if_neg hn, Pi.sub_apply, Pi.zero_apply]

theorem rank_five_expansion (r : P → ℕ) (b t : P) (hr : StrictMono r)
    (hb : r b = 0) (hbot : ∀ x, b ≤ x) (ht : r t = 5) :
    paperDualChow r b t = (gamma (fun s => (flags r s t : ℤ))).expand := by
  have hn : t ≠ b := by rintro rfl; omega
  calc
    _ = act r D (aux r hr b) t := paper_formula r hr b t
    _ = aux r hr b t + pre D (layers r hr b) (r t) (r t) t :=
      congrArg (fun a => aux r hr b t + a) (strict_sum r hr D (aux r hr b) t)
    _ = _ := by
      rw [aux_at, ht]
      simp only [delta, if_neg hn, pre, layers_succ r hr b hb,
        layers_zero r hr b hb hbot, map_add, map_sub, map_smul, map_zero,
        RingHom.id_apply, ← word_cons, Pi.add_apply, Pi.sub_apply, Pi.zero_apply,
        Pi.smul_apply, smul_eq_mul]
      simp only [Nat.reduceSub, Nat.reduceAdd, G, D, Gamma.expand, gamma, ie,
        word, map_add, map_sub]
      ring

end Incidence

private theorem grouped {P I : Type*} [Preorder P] [Finite P] [Fintype I]
    {r : P → ℕ} {z : P} {i : ℕ} {s : List ℕ}
    {D' : I → Type*} [∀ j, Finite (D' j)]
    (e : (Σ j, D' j) ≃ Layer r z i) (a : I → ℕ)
    (ha : ∀ j (b : D' j), flags r s (e ⟨j,b⟩).val = a j) :
    flags r (i :: s) z = ∑ j, Nat.card (D' j) * a j := by
  classical
  letI (j : I) : Fintype (D' j) := Fintype.ofFinite _
  change (∑ x : Layer r z i, flags r s x.val) = _
  calc
    _ = ∑ x : Σ j, D' j, flags r s (e x).val :=
      (e.sum_comp (fun x : Layer r z i => flags r s x.val)).symm
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro j _
      calc
        _ = ∑ _b : D' j, a j := Finset.sum_congr rfl fun b _ => ha j b
        _ = _ := by simp [Nat.card_eq_fintype_card]

private theorem uniform_card {I : Type*} [Finite I] (D' : I → Type*)
    [∀ i, Finite (D' i)] (a : ℕ) (h : ∀ i, Nat.card (D' i) = a) :
    Nat.card (Σ i, D' i) = Nat.card I * a := by
  classical
  letI : Fintype I := Fintype.ofFinite _
  letI (i : I) : Fintype (D' i) := Fintype.ofFinite _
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

private abbrev SubBelow (H : Submodule F W) (k : ℕ) :=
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
  have hv0 : v ≠ 0 := by rintro rfl; exact hv U.zero_mem
  have hT : Module.finrank F T = 1 := finrank_span_singleton hv0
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
  have hc (Z' : Submodule F W) : Nat.card Z' = Fintype.card F ^ Module.finrank F Z' := by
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

instance prime17 : Fact (Nat.Prime 17) := ⟨by decide⟩

abbrev F := ZMod 17
abbrev K := GaloisField 17 4
abbrev V := K × K
abbrev Ground := V ⊕ K
private abbrev Box := Submodule F V × Set K
private abbrev Params := K × K × K × K

noncomputable instance enumK : Fintype K := Fintype.ofFinite _

private theorem dimK : Module.finrank F K = 4 := by
  apply GaloisField.finrank <;> decide

private theorem cardK : Fintype.card K = 17^4 := by
  simpa only [ZMod.card, dimK] using (Module.card_eq_pow_finrank :
    Fintype.card K = Fintype.card F ^ Module.finrank F K)

private theorem params_card : Nat.card Params = 17^16 := by
  simp only [Params, Nat.card_eq_fintype_card, Fintype.card_prod, cardK]
  decide

private def wt (x : Box) := Module.finrank F x.1 + x.2.ncard

private theorem bot_weight : wt (⊥ : Box) = 0 := by
  change Module.finrank F (⊥ : Submodule F V) + (∅ : Set K).ncard = 0
  simp

private theorem top_dim : Module.finrank F (⊤ : Box).1 = 8 := by
  change Module.finrank F (⊤ : Submodule F (K × K)) = 8
  simp [Module.finrank_prod, dimK]

private theorem top_aux : (⊤ : Box).2.ncard = 17^4 := by
  change (Set.univ : Set K).ncard = _
  simpa [Nat.card_eq_fintype_card] using cardK

private theorem top_large : 5 < wt (⊤ : Box) := by
  rw [wt, top_dim, top_aux]
  decide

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

private def block (c : Params) : Box := ((graph c).range, {c.1})

private def poly (c : Params) : Polynomial K :=
  Polynomial.monomial 1 c.2.1 + Polynomial.monomial 17 c.2.2.1 +
  Polynomial.monomial 289 c.2.2.2 + Polynomial.monomial 4913 c.1

private theorem graph_apply (c : Params) (x : K) :
    graph c x = (x, (poly c).eval x) := by
  change (x, c.2.1*x + c.2.2.1*x^17 + c.2.2.2*x^289 + c.1*x^4913) = _
  simp [poly, Polynomial.eval_monomial]

private theorem value_of_mem (c : Params) {z : V} (hz : z ∈ (block c).1) :
    z.2 = (poly c).eval z.1 := by
  obtain ⟨x,hx⟩ := hz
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

private theorem diff_degree {c d : Params} {D' : ℕ} (h : 289 ≤ D')
    (ha : 4913 ≤ D' ∨ c.1 = d.1) : (poly c - poly d).natDegree ≤ D' := by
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
  · have h2 := dim 2 (diff_degree (D' := 289) le_rfl (Or.inr ha))
    have h1 := Set.ncard_le_ncard (show x.2 ⊆ {c.1} from hc.2)
    rw [Set.ncard_singleton] at h1
    omega
  · have h3 := dim 3 (diff_degree (D' := 4913) (by decide) (Or.inl le_rfl))
    have he : x.2 = ∅ := by
      ext t
      constructor
      · intro ht
        exact (ha ((show t = c.1 from hc.2 ht).symm.trans
          (show t = d.1 from hd.2 ht))).elim
      · exact fun ht => False.elim ht
    simpa [he] using h3

private def Captured (x : Box) := ∃ c, x ≤ block c

private def Listed (x : Box) : Prop :=
  x = ⊤ ∨ wt x < 4 ∨ (wt x = 4 ∧ ¬ Captured x) ∨ ∃ c, x = block c

private abbrev Flat := {x : Box // Listed x}

private instance : BoundedOrder Flat where
  top := ⟨⊤,Or.inl rfl⟩
  le_top x := (show x.val ≤ (⊤ : Box) from le_top)
  bot := ⟨⊥,Or.inr (Or.inl (by rw [bot_weight]; decide))⟩
  bot_le x := (show (⊥ : Box) ≤ x.val from bot_le)

private def lowFlat (x : Box) (h : wt x < 4) : Flat := ⟨x,Or.inr (Or.inl h)⟩

private def blockFlat (c : Params) : Flat :=
  ⟨block c,Or.inr (Or.inr (Or.inr ⟨c,rfl⟩))⟩

private def rank (x : Flat) : ℕ := by
  classical exact if x.val = ⊤ then 5 else min 4 (wt x.val)

private theorem roof_rank : rank ⊤ = 5 := by classical exact if_pos rfl

private theorem rank_low {s : ℕ} (hs : s < 4) (x : Flat) :
    rank x = s ↔ wt x.val = s := by
  classical
  by_cases ht : x.val = ⊤
  · rw [rank, if_pos ht, ht]
    have := top_large
    omega
  · rw [rank, if_neg ht]
    omega

private theorem floor_rank : rank ⊥ = 0 :=
  (rank_low (by decide) _).mpr bot_weight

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
    (wt x.val = 4 ∧ ¬ Captured x.val) ∨ ∃ c, x.val = block c := by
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

private def close (x : Box) : Flat := by
  classical
  exact if hl : wt x < 4 then lowFlat x hl else
    if hc : Captured x then blockFlat hc.choose else
    if hw : wt x = 4 then ⟨x,Or.inr (Or.inr (Or.inl ⟨hw,hc⟩))⟩ else ⊤

private theorem le_close (x : Box) : x ≤ (close x).val := by
  classical
  unfold close
  split
  · exact le_rfl
  · split
    next hc => exact hc.choose_spec
    next hc =>
      split
      · exact le_rfl
      · exact le_top

private theorem close_le {x : Box} {y : Flat} (h : x ≤ y.val) : close x ≤ y := by
  classical
  by_cases hl : wt x < 4
  · change (close x).val ≤ y.val
    rw [close, dif_pos hl]
    exact h
  rcases y.2 with ht | hy | ⟨hw,hn⟩ | ⟨c,hc⟩
  · change (close x).val ≤ y.val
    rw [ht]
    exact le_top
  · have := wt_strict.monotone h
    omega
  · have he : x = y.val := by
      by_contra ne
      have := wt_strict (lt_of_le_of_ne h ne)
      omega
    have h4 : wt x = 4 := he ▸ hw
    have nh : ¬ Captured x := he ▸ hn
    simp only [close, dif_neg hl, dif_neg nh, dif_pos h4]
    exact h
  · have inside : x ≤ block c := h.trans_eq hc
    have cap : Captured x := ⟨c,inside⟩
    have ec : cap.choose = c := by
      by_contra ne
      have := common_weight ne cap.choose_spec inside
      omega
    simp only [close, dif_neg hl, dif_pos cap]
    change block cap.choose ≤ y.val
    rw [ec,hc]

private theorem close_fixed (y : Flat) : close y.val = y :=
  le_antisymm (close_le le_rfl) (le_close _)

private theorem close_small (x : Box) (h : wt x ≤ 4) : rank (close x) = wt x := by
  classical
  by_cases hl : wt x < 4
  · apply (rank_low hl _).2
    simp only [close, dif_pos hl, lowFlat]
  have hw : wt x = 4 := by omega
  rw [hw]
  by_cases hc : Captured x
  · simpa only [close, dif_neg hl, dif_pos hc] using rank_block hc.choose
  · apply (four_iff _).2
    exact Or.inl (by simpa only [close, dif_neg hl, dif_neg hc, dif_pos hw] using And.intro hw hc)

private def binom (n k : ℕ) := n.descFactorial k / k.factorial

private theorem subset_count (A : Set K) (j : ℕ) :
    Nat.card {B : Set K // B ⊆ A ∧ B.ncard = j} = binom A.ncard j := by
  classical
  let S := A.toFinset.powersetCard j
  have nc (T : Set K) : T.toFinset.card = T.ncard := by
    rw [← Set.ncard_coe_finset]
    simp
  let e : {B : Set K // B ⊆ A ∧ B.ncard = j} ≃ ↥S :=
    { toFun := fun B => ⟨B.val.toFinset, Finset.mem_powersetCard.mpr
        ⟨by simpa using B.2.1, (nc _).trans B.2.2⟩⟩
      invFun := fun b => by
        have hb := Finset.mem_powersetCard.mp (show b.val ∈ A.toFinset.powersetCard j from b.2)
        exact ⟨(b.val : Set K), fun _ h => Set.mem_toFinset.mp (hb.1 h),
          (Set.ncard_coe_finset _).trans hb.2⟩
      left_inv := by intro B; apply Subtype.ext; simp
      right_inv := by intro b; apply Subtype.ext; simp }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    show S = A.toFinset.powersetCard j from rfl, Finset.card_powersetCard, nc]
  exact Nat.choose_eq_descFactorial_div_factorial ..

private abbrev Cell (i j : ℕ) := {x : Box // Module.finrank F x.1 = i ∧ x.2.ncard = j}
private abbrev Below (z : Box) (i j : ℕ) := {x : Cell i j // x.val ≤ z}

private theorem below_count (z : Box) (i j : ℕ) :
    Nat.card (Below z i j) = gauss 17 (Module.finrank F z.1) i * binom z.2.ncard j := by
  let e : Below z i j ≃ SubBelow z.1 i × {A : Set K // A ⊆ z.2 ∧ A.ncard = j} :=
    { toFun := fun x => (⟨x.val.val.1, x.2.1, x.val.2.1⟩, ⟨x.val.val.2, x.2.2, x.val.2.2⟩)
      invFun := fun ⟨U,A⟩ => ⟨⟨(U.val,A.val), U.2.2, A.2.2⟩, U.2.1, A.2.1⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [Nat.card_congr e, Nat.card_prod, subspace_count, subset_count, ZMod.card]

private def ways : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 1
  | s :: rs, d, t =>
    ∑ i : Fin (s+1), gauss 17 d i.val * binom t (s-i.val) * ways rs i.val (s-i.val)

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
    exact ⟨⟨Module.finrank F x.1, by omega⟩, ⟨x,rfl,by change x.2.ncard = s - Module.finrank F x.1; omega⟩,
      l.2.1⟩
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

private def capturedEquiv (i j : ℕ) (hij : i+j = 4) :
    (Σ c : Params, Below (block c) i j) ≃ {x : Cell i j // Captured x.val} := by
  let f : (Σ c : Params, Below (block c) i j) → {x : Cell i j // Captured x.val} :=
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

private abbrev Old (i j : ℕ) := {x : Cell i j // ¬ Captured x.val}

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
  have bad : Nat.card {x : Cell i j // Captured x.val} =
      17^16 * (gauss 17 4 i * binom 1 j) := by
    rw [← Nat.card_congr (capturedEquiv i j hij), ← params_card]
    apply uniform_card
    intro c
    rw [below_count, block_dim]
    change _ * binom ({c.1} : Set K).ncard j = _
    rw [Set.ncard_singleton]
  exact (complement_count (fun x : Cell i j => Captured x.val)).trans
    (by rw [h,bad] <;> rfl)

private abbrev Head : Option (Fin 5) → Type
  | none => Params
  | some i => Old i (4-i.val)

private def headMap : (Σ k, Head k) → Layer rank ⊤ 4
  | ⟨none,c⟩ => ⟨blockFlat c,le_top,rank_block c⟩
  | ⟨some i,x⟩ => by
    have hw : wt x.val.val = 4 := by
      rw [wt, x.val.2.1, x.val.2.2]
      have := i.isLt
      omega
    let y : Flat := ⟨x.val.val,Or.inr (Or.inr (Or.inl ⟨hw,x.2⟩))⟩
    exact ⟨y,le_top,(four_iff y).mpr (Or.inl ⟨hw,x.2⟩)⟩

private def headEquiv : (Σ k, Head k) ≃ Layer rank ⊤ 4 := by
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
        exact congrArg (fun c : Params => Sigma.mk (β := Head) none c) hxy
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
        exact congrArg (fun b : Old i (4-i.val) => Sigma.mk (β := Head) (some i) b)
          (Subtype.ext (Subtype.ext hv))
  · rintro ⟨x,_,hr⟩
    rcases (four_iff x).mp hr with ⟨hw,hn⟩ | ⟨c,hc⟩
    · change Module.finrank F x.val.1 + x.val.2.ncard = 4 at hw
      let i : Fin 5 := ⟨Module.finrank F x.val.1, by omega⟩
      let b : Old i (4-i.val) :=
        ⟨⟨x.val,rfl,by change x.val.2.ncard = 4 - Module.finrank F x.val.1; omega⟩,hn⟩
      exact ⟨⟨some i,b⟩,Subtype.ext (Subtype.ext rfl)⟩
    · exact ⟨⟨none,c⟩,Subtype.ext (Subtype.ext hc.symm)⟩

private def highWays (rs : List ℕ) : ℕ :=
  17^16 * ways rs 4 1 + ∑ i : Fin 5, oldWays i (4-i.val) * ways rs i (4-i.val)

private theorem hyperplane_count (rs : List ℕ) (hr : ∀ i ∈ rs, i < 4) :
    flags rank (4 :: rs) ⊤ = highWays rs := by
  classical
  letI (k : Option (Fin 5)) : Finite (Head k) := by
    cases k <;> dsimp only [Head] <;> infer_instance
  let a : Option (Fin 5) → ℕ := fun
    | none => ways rs 4 1
    | some i => ways rs i (4-i.val)
  have h := grouped (s := rs) headEquiv a (by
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
  have hn : Nat.card (Head none) = 17^16 := params_card
  have hs (i : Fin 5) : Nat.card (Head (some i)) = oldWays i (4-i.val) :=
    old_count i.val (4-i.val) (by have := i.isLt; omega)
  simpa only [Fintype.sum_option, hn, hs, a, highWays, Nat.add_comm] using h

private def census (s : List ℕ) : ℤ := flags rank s ⊤

private theorem coefficients :
    gamma census =
      ⟨1367432169863264385040621589,677031173160167651396287043,
       85823997163784007690567699⟩ := by
  have lo (s : List ℕ) (hs : s.all (fun i => decide (i < 4)) = true) :
      census s = (ways s 8 (17^4) : ℤ) := by
    have h := prefix_count s (by simpa using hs) (⊤ : Flat)
    change flags rank s ⊤ = ways s (Module.finrank F (⊤ : Box).1) (⊤ : Box).2.ncard at h
    rw [top_dim,top_aux] at h
    exact congrArg Int.ofNat h
  have hi (s : List ℕ) (hs : s.all (fun i => decide (i < 4)) = true) :
      census (4::s) = (highWays s : ℤ) :=
    congrArg Int.ofNat (hyperplane_count s (by simpa using hs))
  simp (disch := decide) only [gamma, ie, hi, lo] <;> decide +kernel

/- Vectors rather than projective representatives give the same flat poset:
the zero vector is a loop and nonzero scalar multiples are parallel. -/
private def carrier (x : Box) : Set Ground := Sum.elim (fun v => v ∈ x.1) x.2

private theorem carrier_top : carrier (⊤ : Box) = Set.univ := by
  apply Set.eq_univ_of_forall
  rintro (v | a)
  · change v ∈ (⊤ : Submodule F V)
    simp
  · exact Set.mem_univ a

private def boxSpan (S : Set Ground) : Box :=
  (Submodule.span F (Sum.inl ⁻¹' S), Sum.inr ⁻¹' S)

private theorem span_le {S : Set Ground} {x : Box} :
    boxSpan S ≤ x ↔ S ⊆ carrier x := by
  constructor
  · intro h p hp
    cases p with
    | inl v => exact h.1 (Submodule.subset_span (show v ∈ Sum.inl ⁻¹' S from hp))
    | inr a => exact h.2 hp
  · intro h
    exact ⟨Submodule.span_le.mpr (fun _ hv => h (show Sum.inl _ ∈ S from hv)),
      fun _ ha => h (show Sum.inr _ ∈ S from ha)⟩

private theorem carrier_mono {x y : Box} (h : x ≤ y) : carrier x ⊆ carrier y := by
  rintro (v | a) hp
  · exact h.1 hp
  · exact h.2 hp

private theorem span_carrier (x : Box) : boxSpan (carrier x) = x := by
  apply Prod.ext
  · change Submodule.span F (x.1 : Set V) = x.1
    exact Submodule.span_eq _
  · rfl

private def generated (S : Set Ground) : Flat := close (boxSpan S)
private def R (S : Set Ground) := rank (generated S)

private theorem generated_le {S : Set Ground} {x : Flat} :
    generated S ≤ x ↔ S ⊆ carrier x.val := by
  constructor
  · intro h
    exact span_le.mp ((le_close _).trans (show (generated S).val ≤ x.val from h))
  · intro h
    exact close_le (span_le.mpr h)

private theorem inside (S : Set Ground) : S ⊆ carrier (generated S).val :=
  generated_le.mp le_rfl

private theorem generated_mono : Monotone generated :=
  fun _ T h => generated_le.mpr (h.trans (inside T))

private theorem Rmono : Monotone R := rank_strict.monotone.comp generated_mono

private theorem generated_empty : generated ∅ = ⊥ :=
  bot_unique (generated_le.mpr (Set.empty_subset _))

private theorem Rzero : R ∅ = 0 := by rw [R, generated_empty, floor_rank]

private theorem generated_carrier (x : Flat) : generated (carrier x.val) = x := by
  rw [generated, span_carrier, close_fixed]

private theorem generated_univ : generated Set.univ = ⊤ := by
  simpa only [show (⊤ : Flat).val = (⊤ : Box) from rfl, carrier_top] using
    generated_carrier (⊤ : Flat)

private theorem insert_same (S : Set Ground) (p : Ground) :
    R (insert p S) = R S ↔ p ∈ carrier (generated S).val := by
  have h := generated_mono (Set.subset_insert p S)
  constructor
  · intro he
    have eqc : generated S = generated (insert p S) := by
      by_contra ne
      exact (rank_strict (lt_of_le_of_ne h ne)).ne he.symm
    rw [eqc]
    exact inside _ (Set.mem_insert p S)
  · intro hp
    have hl := generated_le.mpr (Set.insert_subset hp (inside S))
    exact congrArg rank (le_antisymm hl h)

private def extendBox (x : Box) : Ground → Box
  | .inl v => (grow x.1 v, x.2)
  | .inr a => (x.1, insert a x.2)

private theorem extend_contains (x : Box) (p : Ground) :
    insert p (carrier x) ⊆ carrier (extendBox x p) := by
  cases p with
  | inl v =>
    apply Set.insert_subset
    · exact (show Submodule.span F {v} ≤ grow x.1 v from le_sup_right)
        (Submodule.subset_span (Set.mem_singleton v))
    · exact carrier_mono ⟨le_sup_left,le_rfl⟩
  | inr a =>
    exact Set.insert_subset (Set.mem_insert _ _) (carrier_mono ⟨le_rfl,Set.subset_insert _ _⟩)

private theorem extend_weight (x : Box) (p : Ground) : wt (extendBox x p) ≤ wt x + 1 := by
  classical
  cases p with
  | inl v =>
    change Module.finrank F (grow x.1 v) + x.2.ncard ≤ Module.finrank F x.1 + x.2.ncard + 1
    by_cases hv : v ∈ x.1
    · rw [le_antisymm (grow_le le_rfl hv) (show x.1 ≤ grow x.1 v from le_sup_left)]
      omega
    · rw [grow_dim hv]
      omega
  | inr a =>
    change Module.finrank F x.1 + (insert a x.2).ncard ≤ Module.finrank F x.1 + x.2.ncard + 1
    by_cases ha : a ∈ x.2
    · rw [Set.insert_eq_of_mem ha]
      omega
    · rw [Set.ncard_insert_of_notMem ha]
      omega

private theorem Rstep (S : Set Ground) (p : Ground) : R (insert p S) ≤ R S + 1 := by
  let x := generated S
  by_cases h : 4 ≤ rank x
  · have hh := rank_strict.monotone (show generated (insert p S) ≤ ⊤ from le_top)
    rw [roof_rank] at hh
    change rank (generated (insert p S)) ≤ rank x + 1
    omega
  have hw := (rank_low (lt_of_not_ge h) x).mp rfl
  let y := extendBox x.val p
  have hs : insert p S ⊆ carrier y :=
    (Set.insert_subset_insert (inside S)).trans (extend_contains x.val p)
  have hy : generated (insert p S) ≤ close y :=
    generated_le.mpr (hs.trans (carrier_mono (le_close y)))
  have hyw : wt y ≤ wt x.val + 1 := extend_weight _ _
  have hh := rank_strict.monotone hy
  rw [close_small y (by omega)] at hh
  change rank (generated (insert p S)) ≤ rank x + 1
  omega

private def Free (S : Set Ground) := S.ncard = R S

private theorem nc_fin (S : Set Ground) [Fintype S] : S.toFinset.card = S.ncard := by
  rw [← Set.ncard_coe_finset]
  simp

private theorem growth (S : Set Ground) (t : Finset Ground) :
    R ((t : Set Ground) ∪ S) ≤ R S + t.card := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert p t hp ih =>
    have e : (↑(insert p t) : Set Ground) ∪ S = insert p ((t : Set Ground) ∪ S) := by
      ext z
      simp [or_assoc]
    rw [e, Finset.card_insert_of_notMem hp]
    have := Rstep ((t : Set Ground) ∪ S) p
    omega

private theorem Rle (S : Set Ground) : R S ≤ S.ncard := by
  classical
  have h := growth ∅ S.toFinset
  rw [Set.coe_toFinset, Set.union_empty, Rzero, zero_add, nc_fin] at h
  exact h

private theorem free_down {I J : Set Ground} (hJ : Free J) (h : I ⊆ J) : Free I := by
  classical
  have hf : I.toFinset ⊆ J.toFinset := by simpa using h
  have e : (↑(J.toFinset \ I.toFinset) : Set Ground) ∪ I = J := by
    ext p
    simp only [Finset.coe_sdiff, Set.coe_toFinset, Set.mem_union, Set.mem_sdiff]
    exact ⟨fun z => z.elim And.left (fun hi => h hi),
      fun hj => by by_cases hi : p ∈ I; exact Or.inr hi; exact Or.inl ⟨hj,hi⟩⟩
  have hh := growth I (J.toFinset \ I.toFinset)
  rw [e, Finset.card_sdiff_of_subset hf, nc_fin, nc_fin] at hh
  have := Set.ncard_le_ncard h
  have := Rle I
  unfold Free at *
  omega

private theorem free_empty : Free ∅ := by simp [Free, Rzero]

private theorem augment {I T : Set Ground} (hi : Free I) (h : R I < R T) :
    ∃ p ∈ T \ I, Free (insert p I) := by
  classical
  have hn : ¬ T ⊆ carrier (generated I).val := by
    intro ht
    exact h.not_ge (rank_strict.monotone (generated_le.mpr ht))
  obtain ⟨p,hp,hout⟩ := Set.not_subset.mp hn
  have hI : p ∉ I := fun hm => hout (inside I hm)
  have ne := mt (insert_same I p).mp hout
  have hm := Rmono (Set.subset_insert p I)
  have hs := Rstep I p
  refine ⟨p,⟨hp,hI⟩,?_⟩
  have hc : (insert p I).ncard = I.ncard + 1 := Set.ncard_insert_of_notMem hI
  unfold Free at hi ⊢
  omega

private theorem extend_free (T I : Set Ground) (hi : Free I) (h : I ⊆ T) :
    ∃ J, I ⊆ J ∧ Free J ∧ J ⊆ T ∧ R J = R T := by
  classical
  by_cases he : R I = R T
  · exact ⟨I,le_rfl,hi,h,he⟩
  have hl := lt_of_le_of_ne (Rmono h) he
  obtain ⟨p,hp,hpI⟩ := augment hi hl
  obtain ⟨J,hle,hJ,hJT,heJ⟩ := extend_free T (insert p I) hpI (Set.insert_subset hp.1 h)
  exact ⟨J,(Set.subset_insert _ _).trans hle,hJ,hJT,heJ⟩
termination_by R T - R I
decreasing_by
  have hh := Rmono (Set.insert_subset hp.1 h)
  have hc : (insert p I).ncard = I.ncard + 1 := Set.ncard_insert_of_notMem hp.2
  unfold Free at hi hpI
  omega

private theorem back_subset {I J T : Set Ground} (hi : Free I) (hj : Free J)
    (h : I ⊆ J) (hjT : J ⊆ T) (he : R I = R T) : J ⊆ I := by
  by_contra hn
  have hc := Set.ncard_lt_ncard (lt_of_le_not_ge h hn) (Set.toFinite J)
  have := Rmono hjT
  unfold Free at hi hj
  omega

private theorem max_in {I T : Set Ground} (hi : Free I) (h : I ⊆ T) :
    ∃ J, I ⊆ J ∧ Maximal (fun B => Free B ∧ B ⊆ T) J := by
  obtain ⟨J,hIJ,hJ,hJT,he⟩ := extend_free T I hi h
  exact ⟨J,hIJ,⟨hJ,hJT⟩,fun _ hB hJB => back_subset hJ hB.1 hJB hB.2 he⟩

private theorem max_aug {I B : Set Ground} (hi : Free I)
    (hni : ¬ Maximal Free I) (hb : Maximal Free B) :
    ∃ p ∈ B \ I, Free (insert p I) := by
  obtain ⟨J,hBJ,hJ,_,he⟩ := extend_free Set.univ B hb.1 (Set.subset_univ _)
  have hJB : J ⊆ B := hb.2 hJ hBJ
  have hfull : R B = R Set.univ := by rw [le_antisymm hBJ hJB, he]
  apply augment hi
  rw [hfull]
  apply lt_of_le_of_ne (Rmono (Set.subset_univ _))
  intro e
  exact hni ⟨hi,fun _ hA hIA => back_subset hi hA hIA (Set.subset_univ _) e⟩

open Matroid in
private def independentSystem : IndepMatroid Ground := by
  classical
  apply IndepMatroid.mk (E := Set.univ) (Indep := Free)
  all_goals first
    | exact free_empty
    | solve | intros; apply free_down <;> assumption
    | solve | intros; apply max_aug <;> assumption
    | solve | intros; apply max_in <;> assumption
    | solve | intros; trivial
    | solve | intros; exact Set.subset_univ _
    | solve | intros; simp_all only [Set.mem_univ, Set.subset_univ, and_true, true_and]
    | solve
      | intros
        obtain ⟨p,hp,hf⟩ := max_aug (by assumption) (by assumption) (by assumption)
        exact ⟨p,hp.1,hp.2,hf⟩
    | solve
      | intros
        obtain ⟨J,hIJ,hm⟩ := max_in (by assumption) (by assumption)
        have hJ := hm.1.1
        have hJT := hm.1.2
        have hb := hm.2
        refine ⟨J,?_⟩
        first
        | exact ⟨hm,hIJ⟩
        | exact ⟨hIJ,hm⟩
        | solve_by_elim (maxDepth := 12) [And.intro]
        | aesop
    | solve | intros; exact?
    | solve | intros; aesop (add safe apply [max_in, max_aug, free_down])

def exampleMatroid : Matroid Ground := independentSystem.matroid

private theorem ground_eq : exampleMatroid.E = Set.univ := rfl

private theorem indep_iff (I : Set Ground) : exampleMatroid.Indep I ↔ Free I := Iff.rfl

private theorem rank_spec (S : Set Ground) : exampleMatroid.eRk S = (R S : ENat) := by
  classical
  have hSE : S ⊆ exampleMatroid.E := by rw [ground_eq]; exact Set.subset_univ _
  obtain ⟨B,hB⟩ := exampleMatroid.exists_isBasis S hSE
  have ec (X : Set Ground) : (X.ncard : ENat) = X.encard := (Set.toFinite X).cast_ncard_eq
  have hbe : B.encard = exampleMatroid.eRk S := hB.encard_eq_eRk
  apply le_antisymm
  · rw [← hbe, ← ec]
    have hfr := (indep_iff B).mp hB.indep
    change B.ncard = R B at hfr
    exact_mod_cast hfr.trans_le (Rmono hB.subset)
  · obtain ⟨I,_,hi,hIS,he⟩ := extend_free S ∅ free_empty (Set.empty_subset _)
    have hI := (indep_iff I).mpr hi
    have eI : exampleMatroid.eRk I = I.encard := hI.eRk_eq_encard
    have hm := exampleMatroid.eRk_mono hIS
    change I.ncard = R I at hi
    rwa [eI, ← ec, hi, he] at hm

private theorem basis_full {I S : Set Ground} (hi : Free I) (hIS : I ⊆ S)
    (he : R I = R S) : exampleMatroid.IsBasis I S := by
  have hI : exampleMatroid.Indep I := (indep_iff _).mpr hi
  have hS : S ⊆ exampleMatroid.E := Set.subset_univ _
  have hm : Maximal (fun J => exampleMatroid.Indep J ∧ J ⊆ S) I :=
    ⟨⟨hI,hIS⟩,fun _ hJ hIJ => back_subset hi ((indep_iff _).mp hJ.1) hIJ hJ.2 he⟩
  exact ⟨hm,hS⟩

private theorem closure_spec (S : Set Ground) :
    exampleMatroid.closure S = carrier (generated S).val := by
  ext p
  constructor
  · intro hp
    have h := Matroid.closure_insert_eq_of_mem_closure hp
    have e : exampleMatroid.eRk (insert p S) = exampleMatroid.eRk S := by
      simpa using congrArg exampleMatroid.eRk h
    rw [rank_spec,rank_spec] at e
    exact (insert_same S p).mp (by exact_mod_cast e)
  · intro hp
    obtain ⟨B,_,hb,hBS,he⟩ := extend_free S ∅ free_empty (Set.empty_subset _)
    have h₁ := basis_full hb hBS he
    have h₂ := basis_full hb (hBS.trans (Set.subset_insert p S))
      (he.trans ((insert_same S p).mpr hp).symm)
    have hs : insert p S ⊆ exampleMatroid.closure B := h₂.subset_closure
    have hc : exampleMatroid.closure B = exampleMatroid.closure S := h₁.closure_eq_closure
    rw [← hc]
    exact hs (Set.mem_insert p S)

abbrev Flats {E : Type*} (M : Matroid E) := {S : Set E // M.IsFlat S}

def bottomFlat {E : Type*} (M : Matroid E) : Flats M :=
  ⟨M.closure ∅,M.isFlat_closure _⟩

def topFlat {E : Type*} (M : Matroid E) : Flats M :=
  ⟨M.E,M.ground_isFlat⟩

def flatRank {E : Type*} (M : Matroid E) (s : Flats M) := (M.eRk s.val).toNat

private theorem closed_iff (S : Set Ground) :
    exampleMatroid.IsFlat S ↔ exampleMatroid.closure S = S :=
  ⟨fun h => h.closure,fun h => h ▸ exampleMatroid.isFlat_closure S⟩

private def flatIso : Flat ≃o Flats exampleMatroid where
  toFun x := ⟨carrier x.val, (closed_iff _).2 (by rw [closure_spec,generated_carrier])⟩
  invFun y := generated y.val
  left_inv x := generated_carrier x
  right_inv y := Subtype.ext ((closure_spec y.val).symm.trans ((closed_iff _).mp y.2))
  map_rel_iff' := by
    intro x y
    change carrier x.val ⊆ carrier y.val ↔ x.val ≤ y.val
    rw [← span_le, span_carrier]

private theorem flatIso_rank (x : Flat) : flatRank exampleMatroid (flatIso x) = rank x := by
  change (exampleMatroid.eRk (carrier x.val)).toNat = rank x
  rw [rank_spec]
  simp [R,generated_carrier]

private theorem flatIso_bot : flatIso ⊥ = bottomFlat exampleMatroid := by
  apply Subtype.ext
  change carrier (⊥ : Flat).val = exampleMatroid.closure ∅
  rw [closure_spec, generated_empty]

private theorem flatIso_top : flatIso ⊤ = topFlat exampleMatroid :=
  Subtype.ext (carrier_top.trans ground_eq.symm)

private theorem flags_iso {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [Finite P] [Finite Q] (e : P ≃o Q) (r : P → ℕ) (u : Q → ℕ)
    (h : ∀ x, u (e x) = r x) (s : List ℕ) (t : P) :
    flags u s (e t) = flags r s t := by
  induction s generalizing t with
  | nil => rfl
  | cons i s ih =>
    let d : Layer r t i ≃ Layer u (e t) i := e.toEquiv.subtypeEquiv (by
      intro x
      change (x ≤ t ∧ r x = i) ↔ (e x ≤ e t ∧ u (e x) = i)
      rw [e.le_iff_le, h])
    change (∑ y : Layer u (e t) i, flags u s y.val) = ∑ x : Layer r t i, flags r s x.val
    rw [← d.sum_comp (fun y : Layer u (e t) i => flags u s y.val)]
    exact Finset.sum_congr rfl (fun x _ => ih x.val)

theorem example_polynomial :
    paperDualChow (flatRank exampleMatroid) (bottomFlat exampleMatroid)
      (topFlat exampleMatroid) =
      (Gamma.mk 1367432169863264385040621589 677031173160167651396287043
        85823997163784007690567699).expand := by
  have hr : StrictMono (flatRank exampleMatroid) := by
    intro x y h
    obtain ⟨x,rfl⟩ := flatIso.surjective x
    obtain ⟨y,rfl⟩ := flatIso.surjective y
    rw [flatIso_rank,flatIso_rank]
    exact rank_strict (flatIso.lt_iff_lt.mp h)
  rw [← flatIso_bot, ← flatIso_top]
  rw [rank_five_expansion _ _ _ hr ((flatIso_rank _).trans floor_rank)
    (fun x => by
      obtain ⟨y,rfl⟩ := flatIso.surjective x
      exact flatIso.monotone bot_le) ((flatIso_rank _).trans roof_rank)]
  have he : (fun s => (flags (flatRank exampleMatroid) s (flatIso ⊤) : ℤ)) = census := by
    funext s
    exact congrArg Int.ofNat (flags_iso flatIso rank _ flatIso_rank s ⊤)
  rw [he, coefficients]

private def quartic (A : Type*) [CommRing A] (a b c : ℤ) : Polynomial A :=
  Polynomial.C (a : A) * (1 + Polynomial.X)^4 +
  Polynomial.C (b : A) * Polynomial.X * (1 + Polynomial.X)^2 +
  Polynomial.C (c : A) * Polynomial.X^2

private def value {A : Type*} [CommRing A] (a b c : ℤ) (x : A) : A :=
  (a : A) * (1+x)^4 + (b : A) * x * (1+x)^2 + (c : A) * x^2

private theorem no_real_zero (a b c : ℤ) (hd : b^2 - 4*a*c < 0) (x : ℝ) :
    value a b c x ≠ 0 := by
  have ha : a ≠ 0 := by
    rintro rfl
    simp only [mul_zero, zero_mul, sub_zero] at hd
    exact (not_lt_of_ge (sq_nonneg b)) hd
  by_cases hx : x = 0
  · subst x
    simpa [value] using (show (a : ℝ) ≠ 0 by exact_mod_cast ha)
  have hpos : 0 < 4 * (a : ℝ) * c - (b : ℝ)^2 := by
    exact_mod_cast (sub_pos.mpr (sub_neg.mp hd))
  intro hz
  have hs :
      (2 * (a : ℝ) * (1+x)^2 + b*x)^2 +
        (4 * (a : ℝ) * c - (b : ℝ)^2) * x^2 = 0 := calc
    _ = 4 * (a : ℝ) * value a b c x := by unfold value; ring
    _ = 0 := by rw [hz, mul_zero]
  have hx2 : 0 < x^2 := by positivity
  exact (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hpos hx2))) hs

open Polynomial in
theorem nonreal_root (a b c : ℤ) (hd : b^2 - 4*a*c < 0) :
    ∃ z : ℂ, z.im ≠ 0 ∧
      (Gamma.mk a b c).expand.eval₂ (Int.castRingHom ℂ) z = 0 := by
  let p := quartic ℂ a b c
  have ev (z : ℂ) : p.eval z = value a b c z := by
    simp [p, quartic, value, eval_add, eval_mul, eval_pow]
  have hn : p.natDegree ≠ 0 := by
    intro h
    have same (x y : ℂ) : p.eval x = p.eval y := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero h] <;> simp
    have hm : (c : ℂ) = a := calc
      _ = p.eval (-1) := by simp only [ev, value]; ring
      _ = p.eval 0 := same _ _
      _ = _ := by simp only [ev, value]; ring
    have h1 : (a : ℂ)*16 + (b : ℂ)*4 + c = a := calc
      _ = p.eval 1 := by simp only [ev, value]; ring
      _ = p.eval 0 := same _ _
      _ = _ := by simp only [ev, value]; ring
    have hc : c = a := by exact_mod_cast hm
    have he : a*16 + b*4 + c = a := by exact_mod_cast h1
    have hb : b = -(4*a) := by omega
    rw [hb, hc] at hd
    nlinarith [sq_nonneg a]
  have hdeg : p.degree ≠ 0 := by
    intro h
    apply hn
    simpa [Polynomial.natDegree, h]
  obtain ⟨z, hz⟩ : ∃ z : ℂ, p.IsRoot z := IsAlgClosed.exists_root p hdeg
  have hv : value a b c z = 0 := (ev z).symm.trans hz
  refine ⟨z, ?_, ?_⟩
  · intro him
    have he : (z.re : ℂ) = z := by
      apply Complex.ext <;> simp [him]
    have hc : ((value a b c z.re : ℝ) : ℂ) = value a b c (z.re : ℂ) := by
      unfold value
      push_cast <;> rfl
    have hr : ((value a b c z.re : ℝ) : ℂ) = 0 := by rw [hc,he]; exact hv
    exact no_real_zero a b c hd z.re (by exact_mod_cast hr)
  · simp only [Gamma.expand, eval₂_add, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X, eval₂_one]
    exact hv

end CFH17

open CFH17 in
theorem caiolo_ferroni_hoster_7_3_false :
    ∃ M : Matroid Ground, M.E.Finite ∧ M.eRk M.E = 5 ∧
      ∃ z : ℂ, z.im ≠ 0 ∧
        (paperDualChow (flatRank M) (bottomFlat M) (topFlat M)).eval₂
          (Int.castRingHom ℂ) z = 0 := by
  refine ⟨exampleMatroid, Set.toFinite _, ?_, ?_⟩
  · rw [ground_eq, rank_spec]
    simp [R, generated_univ, roof_rank]
  · rw [example_polynomial]
    apply nonreal_root
    decide +kernel

end

#print axioms CFH17.negReduced_bijective
#print axioms CFH17.reduction_exact
#print axioms CFH17.rank_five_expansion
#print axioms CFH17.example_polynomial
#print axioms CFH17.nonreal_root
#print axioms caiolo_ferroni_hoster_7_3_false
```

The theorem exhibits a finite rank-five Mathlib matroid whose incidence-algebra dual Chow polynomial has a nonreal complex root; I could not run Lean on this file here.

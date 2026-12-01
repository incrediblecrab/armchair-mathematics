```lean
import Mathlib

noncomputable section

open scoped BigOperators Classical
open Polynomial

namespace Chow17

/- The two-register definition from the supplied end-to-end file. -/

abbrev Pol := Polynomial ℤ
abbrev Vals (P : Type*) := P → Pol

abbrev Layer {P : Type*} [Preorder P] (r : P → ℕ) (t : P) (i : ℕ) :=
  {p : P // p ≤ t ∧ r p = i}

private noncomputable instance layerFintype {P : Type*} [Preorder P] [Finite P]
    (r : P → ℕ) (t : P) (i : ℕ) : Fintype (Layer r t i) :=
  Fintype.ofFinite _

def pick {P A : Type*} [Preorder P] [Finite P] [AddCommMonoid A]
    (r : P → ℕ) (i : ℕ) (f : P → A) (t : P) : A :=
  ∑ p : Layer r t i, f p.val

variable {P : Type*} [PartialOrder P] [Finite P]

def L (r : P → ℕ) (i : ℕ) : Vals P →ₗ[Pol] Vals P where
  toFun := pick r i
  map_add' f g := by funext t; simp [pick, Finset.sum_add_distrib]
  map_smul' c f := by
    funext t
    change (∑ p : Layer r t i, c * f p.val) = c * ∑ p : Layer r t i, f p.val
    rw [Finset.mul_sum]

def advance (r : P → ℕ) (i : ℕ) (s : Vals P × Vals P) (y : Vals P) :
    Vals P × Vals P :=
  let v := s.1 + L r i (y - s.1)
  ((-X : Pol) • v, v - s.2)

def write (r : P → ℕ) (b : ℕ → Vals P) : ℕ → Vals P × Vals P
  | 0 => (0, 0)
  | i + 1 =>
    let s := write r b i
    advance r i s (b i + s.2)

variable [BoundedOrder P]

def seed (t : P) : Pol := if t = ⊥ then 1 else 0

def input : ℕ → Vals P
  | 0 => seed
  | _ + 1 => 0

def dualChow (r : P → ℕ) : Pol :=
  input (P := P) (r ⊤) ⊤ + (write r (input (P := P)) (r ⊤)).2 ⊤

end Chow17

namespace PaperChow

abbrev Pol := Polynomial ℤ

/-- Zero extension identifies interval functions with the matrices supported
on comparable pairs. Multiplication in this subring is interval convolution. -/
def incidence (P R : Type*) [PartialOrder P] [Fintype P] [CommRing R] :
    Subring (Matrix P P R) where
  carrier := {a | ∀ s t, ¬ s ≤ t → a s t = 0}
  zero_mem' := by intro s t h; rfl
  one_mem' := by
    intro s t h
    have hn : s ≠ t := fun e => h e.le
    change (1 : Matrix P P R) s t = 0
    rw [Matrix.one_apply, if_neg hn]
  add_mem' := by
    intro a b ha hb s t h
    change a s t + b s t = 0
    rw [ha s t h, hb s t h, add_zero]
  neg_mem' := by
    intro a ha s t h
    change -(a s t) = 0
    rw [ha s t h, neg_zero]
  mul_mem' := by
    intro a b ha hb s t h
    change (∑ w, a s w * b w t) = 0
    apply Finset.sum_eq_zero
    intro w _
    by_cases hw : s ≤ w
    · rw [hb w t (fun hwt => h (hw.trans hwt)), mul_zero]
    · rw [ha s w hw, zero_mul]

abbrev IA (P R : Type*) [PartialOrder P] [Fintype P] [CommRing R] :=
  ↥(incidence P R)

variable {P R S : Type*} [PartialOrder P] [Fintype P] [CommRing R] [CommRing S]

private theorem extI {a b : IA P R} (h : ∀ s t, a.val s t = b.val s t) : a = b := by
  apply Subtype.ext
  funext s t
  exact h s t

private theorem off (a : IA P R) {s t : P} (h : ¬ s ≤ t) : a.val s t = 0 :=
  a.property s t h

private theorem mulEntry (a b : IA P R) (s t : P) :
    (a * b).val s t = ∑ w, a.val s w * b.val w t := rfl

private theorem oneEntry (s t : P) :
    (1 : IA P R).val s t = if s = t then 1 else 0 := by
  change (1 : Matrix P P R) s t = _
  rw [Matrix.one_apply]

private theorem mulDiag (a b : IA P R) (t : P) :
    (a * b).val t t = a.val t t * b.val t t := by
  rw [mulEntry]
  apply Finset.sum_eq_single t
  · intro w _ hw
    by_cases h : t ≤ w
    · rw [off b (fun h' : w ≤ t => hw (le_antisymm h' h)), mul_zero]
    · rw [off a h, zero_mul]
  · simp

def tab (f : P → P → R) : IA P R :=
  ⟨Matrix.of fun s t => if s ≤ t then f s t else 0,
    fun _ _ h => if_neg h⟩

private theorem tab_on (f : P → P → R) {s t : P} (h : s ≤ t) :
    (tab f).val s t = f s t := if_pos h

def zeta (P R : Type*) [PartialOrder P] [Fintype P] [CommRing R] : IA P R :=
  tab fun _ _ => 1

private theorem zeta_on {s t : P} (h : s ≤ t) : (zeta P R).val s t = 1 :=
  tab_on _ h

/-- Right convolution on an entire row. -/
def act (a : IA P R) (f : P → R) (t : P) : R :=
  ∑ p, f p * a.val p t

private theorem act_one (f : P → R) : act (1 : IA P R) f = f := by
  funext t
  simp [act, oneEntry, mul_ite]

private theorem act_mul (a b : IA P R) (f : P → R) :
    act (a * b) f = act b (act a f) := by
  funext t
  simp only [act, mulEntry, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

private theorem act_tri (a : IA P R) (ha : ∀ t, a.val t t = 1) (f : P → R) (t : P) :
    act a f t = f t + ∑ p, if p < t then f p * a.val p t else 0 := by
  calc
    _ = ∑ p : P, ((if p = t then f t else 0) +
          (if p < t then f p * a.val p t else 0)) := by
      apply Finset.sum_congr rfl
      intro p _
      by_cases he : p = t
      · subst p; simp [ha]
      · by_cases hp : p ≤ t
        · simp [he, lt_of_le_of_ne hp he]
        · simp [he, off a hp, show ¬ p < t from fun h => hp h.le]
    _ = _ := by simp [Finset.sum_add_distrib]

private def solve (r : P → ℕ) (hr : StrictMono r) (a : IA P R) (b : P → R) (t : P) : R :=
  b t - ∑ p : P, if _h : p < t then solve r hr a b p * a.val p t else 0
termination_by r t
decreasing_by apply hr; assumption

private theorem solve_step (r : P → ℕ) (hr : StrictMono r) (a : IA P R)
    (b : P → R) (t : P) :
    solve r hr a b t =
      b t - ∑ p, if p < t then solve r hr a b p * a.val p t else 0 := by
  conv_lhs => rw [solve]
  all_goals
    apply congrArg (fun x : R => b t - x)
    apply Finset.sum_congr rfl
    intro p _
    by_cases h : p < t <;> simp [h]

private theorem solve_ok (r : P → ℕ) (hr : StrictMono r) (a : IA P R)
    (ha : ∀ t, a.val t t = 1) (b : P → R) :
    act a (solve r hr a b) = b := by
  funext t
  rw [act_tri a ha, solve_step r hr a b t]
  abel

private theorem act_inj (r : P → ℕ) (hr : StrictMono r) (a : IA P R)
    (ha : ∀ t, a.val t t = 1) : Function.Injective (act a) := by
  intro f g e
  suffices hh : ∀ n (t : P), r t = n → f t = g t by
    funext t
    exact hh _ t rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t ht
    have hl : (∑ p, if p < t then f p * a.val p t else 0) =
        ∑ p, if p < t then g p * a.val p t else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : p < t
      · have hh := hr hp
        simp only [if_pos hp, ih (r p) (by omega) p rfl]
      · simp [hp]
    have he := congrFun e t
    rw [act_tri a ha f, act_tri a ha g, hl] at he
    exact add_right_cancel he

/-- Invert a unit-diagonal interval function inside the incidence algebra. -/
private def asUnit (r : P → ℕ) (hr : StrictMono r) (a : IA P R)
    (ha : ∀ t, a.val t t = 1) : (IA P R)ˣ := by
  let g (s : P) := solve r hr a ((1 : IA P R).val s)
  have hg : ∀ n (t : P), r t = n → ∀ s, ¬ s ≤ t → g s t = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro t ht s hn
      change solve r hr a ((1 : IA P R).val s) t = 0
      rw [solve_step, off (1 : IA P R) hn, zero_sub, neg_eq_zero]
      apply Finset.sum_eq_zero
      intro p _
      by_cases hp : p < t
      · have hh := hr hp
        have hsp := ih (r p) (by omega) p rfl s (fun h => hn (h.trans hp.le))
        rw [if_pos hp]
        exact (congrArg (fun z : R => z * a.val p t) hsp).trans (zero_mul _)
      · simp only [if_neg hp]
  let b : IA P R := ⟨Matrix.of g, fun s t hn => hg _ t rfl s hn⟩
  have hba : b * a = 1 := by
    apply extI
    intro s t
    exact congrFun (solve_ok r hr a ha ((1 : IA P R).val s)) t
  have hab : a * b = 1 := by
    have e : (a * b) * a = (1 : IA P R) * a := by
      rw [mul_assoc, hba, mul_one, one_mul]
    apply extI
    intro s t
    have he : act a ((a * b).val s) = act a ((1 : IA P R).val s) :=
      congrArg (fun k : IA P R => k.val s) e
    exact congrFun (act_inj r hr a ha he) t
  exact ⟨a, b, hab, hba⟩

private def zetaUnit (r : P → ℕ) (hr : StrictMono r) : (IA P ℤ)ˣ :=
  asUnit r hr (zeta P ℤ) (fun _ => zeta_on le_rfl)

def mobius (r : P → ℕ) (hr : StrictMono r) : IA P ℤ :=
  ↑(zetaUnit r hr)⁻¹

theorem mobius_inverse (r : P → ℕ) (hr : StrictMono r) :
    mobius r hr * zeta P ℤ = 1 ∧ zeta P ℤ * mobius r hr = 1 :=
  ⟨(zetaUnit r hr).inv_val, (zetaUnit r hr).val_inv⟩

/-- Change coefficients and multiply each interval entry by `c^rankGap`. -/
def weight (r : P → ℕ) (φ : R →+* S) (c : S) (a : IA P R) : IA P S :=
  ⟨Matrix.of fun s t => c ^ (r t - r s) * φ (a.val s t), by
    intro s t h
    change c ^ (r t - r s) * φ (a.val s t) = 0
    rw [off a h, map_zero, mul_zero]⟩

private theorem weight_entry (r : P → ℕ) (φ : R →+* S) (c : S) (a : IA P R)
    (s t : P) :
    (weight r φ c a).val s t = c ^ (r t - r s) * φ (a.val s t) := rfl

private theorem weight_one (r : P → ℕ) (φ : R →+* S) (c : S) :
    weight r φ c (1 : IA P R) = 1 := by
  apply extI
  intro s t
  by_cases h : s = t
  · subst t; simp [weight_entry, oneEntry]
  · simp [weight_entry, oneEntry, h]

private theorem weight_mul (r : P → ℕ) (hr : StrictMono r) (φ : R →+* S) (c : S)
    (a b : IA P R) :
    weight r φ c (a * b) = weight r φ c a * weight r φ c b := by
  apply extI
  intro s t
  simp only [mulEntry, weight_entry, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : s ≤ w
  · by_cases h' : w ≤ t
    · have hs := hr.monotone h
      have ht := hr.monotone h'
      rw [show r t - r s = (r w - r s) + (r t - r w) by omega, pow_add, map_mul]
      ring
    · simp [off b h']
  · simp [off a h]

private theorem reweight (r : P → ℕ) (φ : R →+* S) (b c : S) (a : IA P R) :
    weight r (RingHom.id S) b (weight r φ c a) = weight r φ (b*c) a := by
  apply extI
  intro s t
  simp only [weight_entry, RingHom.id_apply, mul_pow, mul_assoc]

/-- On degree at most `d`, this is `X^d f(1/X)`. The reversal length is
the interval rank, not the actual degree of the polynomial. -/
def flip (d : ℕ) : Pol →+ Pol where
  toFun f := ∑ i ∈ Finset.range (d+1), monomial (d-i) (f.coeff i)
  map_zero' := by simp
  map_add' f g := by simp [Polynomial.coeff_add, Finset.sum_add_distrib]

private theorem flip_term (d k : ℕ) (a : ℤ) (h : k ≤ d) :
    flip d (C a * X^k) = C a * X^(d-k) := by
  simp only [C_mul_X_pow_eq_monomial]
  change (∑ i ∈ Finset.range (d+1), monomial (d-i) ((monomial k a).coeff i)) = _
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hi
    simp [coeff_monomial, Ne.symm hi]
  · intro hn
    exact (hn (Finset.mem_range.mpr (by omega))).elim

def rev (r : P → ℕ) (a : IA P Pol) : IA P Pol :=
  ⟨Matrix.of fun s t => flip (r t-r s) (a.val s t), by
    intro s t h
    change flip (r t-r s) (a.val s t) = 0
    rw [off a h, map_zero]⟩

private theorem rev_entry (r : P → ℕ) (a : IA P Pol) (s t : P) :
    (rev r a).val s t = flip (r t-r s) (a.val s t) := rfl

def Z (r : P → ℕ) (c : Pol) : IA P Pol := weight r C c (zeta P ℤ)

private def M (r : P → ℕ) (hr : StrictMono r) (c : Pol) : IA P Pol :=
  weight r C c (mobius r hr)

private theorem Z_on (r : P → ℕ) (c : Pol) {s t : P} (h : s ≤ t) :
    (Z r c).val s t = c ^ (r t-r s) := by
  simp only [Z, weight_entry, zeta_on h, map_one, mul_one]

private theorem weighted_inverse (r : P → ℕ) (hr : StrictMono r) (c : Pol) :
    M r hr c * Z r c = 1 ∧ Z r c * M r hr c = 1 := by
  constructor
  · rw [M, Z, ← weight_mul r hr, (mobius_inverse r hr).1, weight_one]
  · rw [M, Z, ← weight_mul r hr, (mobius_inverse r hr).2, weight_one]

private theorem rev_zeta (r : P → ℕ) : rev r (zeta P Pol) = Z r X := by
  apply extI
  intro s t
  by_cases h : s ≤ t
  · rw [rev_entry, zeta_on h, Z_on r X h]
    simpa using flip_term (r t-r s) 0 1 (Nat.zero_le _)
  · rw [off _ h, off _ h]

/-- CFH Definition 2.8. Weight one is the constant-polynomial lift of μ. -/
def chi (r : P → ℕ) (hr : StrictMono r) : IA P Pol :=
  M r hr 1 * rev r (zeta P Pol)

theorem rev_chi (r : P → ℕ) (hr : StrictMono r) :
    rev r (chi r hr) = M r hr X * Z r 1 := by
  apply extI
  intro s t
  simp only [chi, rev_zeta, rev_entry, mulEntry, map_sum]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : s ≤ w
  · by_cases h' : w ≤ t
    · have hs := hr.monotone h
      have ht := hr.monotone h'
      simp only [M, weight_entry, one_pow, one_mul, Z_on r X h', Z_on r 1 h', mul_one]
      rw [flip_term _ _ _ (by omega),
        show r t-r s-(r t-r w) = r w-r s by omega]
      exact mul_comm _ _
    · simp only [off (Z r X) h', off (Z r 1) h', mul_zero, map_zero]
  · simp only [off (M r hr 1) h, off (M r hr X) h, zero_mul, map_zero]

private def coeffAt (i : ℕ) : Pol →+ ℤ where
  toFun p := p.coeff i
  map_zero' := by simp
  map_add' := by simp

theorem chi_degree (r : P → ℕ) (hr : StrictMono r) (s t : P) :
    ((chi r hr).val s t).natDegree ≤ r t-r s := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  change coeffAt n ((chi r hr).val s t) = 0
  rw [chi, rev_zeta, mulEntry, map_sum]
  apply Finset.sum_eq_zero
  intro w _
  by_cases h : s ≤ w
  · by_cases h' : w ≤ t
    · have hs := hr.monotone h
      have ne : r t-r w ≠ n := by omega
      simp only [M, weight_entry, one_pow, one_mul, Z_on r X h', C_mul_X_pow_eq_monomial]
      change (monomial (r t-r w) ((mobius r hr).val s w)).coeff n = 0
      simp [coeff_monomial, ne, Ne.symm ne]
    · simp only [off (Z r X) h', mul_zero, map_zero]
  · simp only [off (M r hr 1) h, zero_mul, map_zero]

private theorem sandwich {A : Type*} [Monoid A] (a b c d : A)
    (h : b*c = 1) (h' : a*d = 1) : (a*b)*(c*d) = 1 := by
  calc
    _ = a*((b*c)*d) := by simp only [mul_assoc]
    _ = 1 := by rw [h, one_mul, h']

theorem chi_kernel (r : P → ℕ) (hr : StrictMono r) :
    (∀ t, (chi r hr).val t t = 1) ∧
    chi r hr * rev r (chi r hr) = 1 ∧ rev r (chi r hr) * chi r hr = 1 := by
  have hdiag (t : P) : (M r hr 1).val t t = 1 := by
    calc
      _ = (M r hr 1 * Z r 1).val t t := by
        rw [mulDiag, Z_on r 1 (le_refl t), one_pow, mul_one]
      _ = (1 : IA P Pol).val t t :=
        congrArg (fun a : IA P Pol => a.val t t) (weighted_inverse r hr 1).1
      _ = 1 := (oneEntry (R := Pol) t t).trans (if_pos rfl)
  rw [rev_chi, chi, rev_zeta]
  refine ⟨fun t => ?_, ?_, ?_⟩
  · simp only [mulDiag, hdiag, Z_on r X (le_refl t), Nat.sub_self, pow_zero, mul_one]
  · exact sandwich _ _ _ _ (weighted_inverse r hr X).2 (weighted_inverse r hr 1).1
  · exact sandwich _ _ _ _ (weighted_inverse r hr 1).2 (weighted_inverse r hr X).1

def signTwist (r : P → ℕ) (a : IA P Pol) : IA P Pol :=
  weight r (RingHom.id Pol) (-1) a

def dualKernel (r : P → ℕ) (κ : IA P Pol) : IA P Pol :=
  signTwist r (rev r κ)

theorem dualChi_factor (r : P → ℕ) (hr : StrictMono r) :
    dualKernel r (chi r hr) = M r hr (-X) * Z r (-1) := by
  rw [dualKernel, signTwist, rev_chi, weight_mul r hr]
  simp only [M, Z, reweight, neg_one_mul, mul_one]

private theorem Z_dualChi (r : P → ℕ) (hr : StrictMono r) :
    Z r (-X) * dualKernel r (chi r hr) = Z r (-1) := by
  rw [dualChi_factor, ← mul_assoc, (weighted_inverse r hr (-X)).2, one_mul]

/-- Specializing the dual characteristic kernel at one gives the identity.
In particular its strict entries are divisible by `X-1`. -/
theorem dualChi_reducible (r : P → ℕ) (hr : StrictMono r) :
    (∀ t, (dualKernel r (chi r hr)).val t t = 1) ∧
    ∀ s t, ((dualKernel r (chi r hr)).val s t).eval 1 = ((1 : IA P Pol).val s t).eval 1 := by
  constructor
  · intro t
    have e := congrArg (fun k : IA P Pol => k.val t t) (Z_dualChi r hr)
    simpa only [mulDiag, Z_on r (-X) (le_refl t), Z_on r (-1) (le_refl t),
      Nat.sub_self, pow_zero, one_mul] using e
  · intro s t
    let E := Polynomial.evalRingHom (1 : ℤ)
    have hx : E (-X) = E (-1) := by simp [E]
    have h (u v : P) : E ((M r hr (-X)).val u v) = E ((M r hr (-1)).val u v) := by
      simp only [M, weight_entry, map_mul, map_pow, hx]
    change E _ = E _
    calc
      _ = E ((M r hr (-1) * Z r (-1)).val s t) := by
        rw [dualChi_factor]
        simp only [mulEntry, map_sum, map_mul, h]
      _ = _ := by rw [(weighted_inverse r hr (-1)).1]

private theorem quotient_exists (p : Pol) : X - 1 ∣ p - C (p.eval 1) := by
  have h : X - C (1 : ℤ) ∣ p - C (p.eval 1) := by
    apply Polynomial.dvd_iff_isRoot.mpr
    simp [Polynomial.IsRoot]
  simpa using h

/-- Polynomial quotient by `X-1`, with remainder `C (p.eval 1)`. -/
def quotient (p : Pol) : Pol := (quotient_exists p).choose

private theorem quotient_spec (p : Pol) :
    (X-1) * quotient p = p - C (p.eval 1) :=
  (quotient_exists p).choose_spec.symm

def reduced (κ : IA P Pol) : IA P Pol :=
  tab fun s t => if s = t then -1 else quotient (κ.val s t)

private theorem reduced_diag (κ : IA P Pol) (t : P) : (reduced κ).val t t = -1 := by
  rw [reduced, tab_on _ (le_refl t), if_pos rfl]

private def reducedUnit (r : P → ℕ) (hr : StrictMono r) (κ : IA P Pol) : (IA P Pol)ˣ :=
  -(asUnit r hr (-(reduced κ)) (by
    intro t
    change -((reduced κ).val t t) = 1
    rw [reduced_diag, neg_neg]))

private theorem reducedUnit_val (r : P → ℕ) (hr : StrictMono r) (κ : IA P Pol) :
    (reducedUnit r hr κ : IA P Pol) = reduced κ :=
  neg_neg _

/-- CFH Definition 2.4: minus the convolution inverse of the reduced kernel. -/
def chow (r : P → ℕ) (hr : StrictMono r) (κ : IA P Pol) : IA P Pol :=
  -((↑(reducedUnit r hr κ)⁻¹) : IA P Pol)

theorem chow_inverse (r : P → ℕ) (hr : StrictMono r) (κ : IA P Pol) :
    chow r hr κ * reduced κ = -1 ∧ reduced κ * chow r hr κ = -1 := by
  let u := reducedUnit r hr κ
  have hu : (u : IA P Pol) = reduced κ := reducedUnit_val r hr κ
  have h₁ : (↑u⁻¹ : IA P Pol) * (↑u : IA P Pol) = 1 := u.inv_val
  have h₂ : (↑u : IA P Pol) * (↑u⁻¹ : IA P Pol) = 1 := u.val_inv
  constructor
  · change -(↑u⁻¹ : IA P Pol) * reduced κ = -1
    rw [← hu, neg_mul, h₁]
  · change reduced κ * -(↑u⁻¹ : IA P Pol) = -1
    rw [← hu, mul_neg, h₂]

/-- CFH Definition 3.1, applied to the supplied kernel `κ`. -/
def dualChowFunction (r : P → ℕ) (hr : StrictMono r) (κ : IA P Pol) : IA P Pol :=
  chow r hr (dualKernel r κ)

def polynomial [BoundedOrder P] (r : P → ℕ) (hr : StrictMono r) : Pol :=
  (dualChowFunction r hr (chi r hr)).val ⊥ ⊤

private theorem scaled_entry (r : P → ℕ) (hr : StrictMono r) (s t : P) :
    let k := dualKernel r (chi r hr)
    (X-1) * (reduced k).val s t = k.val s t - X * (1 : IA P Pol).val s t := by
  dsimp only
  let k := dualKernel r (chi r hr)
  change (X-1) * (reduced k).val s t = k.val s t - X * (1 : IA P Pol).val s t
  obtain ⟨hd, he⟩ := dualChi_reducible r hr
  by_cases h : s ≤ t
  · by_cases eq : s = t
    · subst t
      rw [reduced_diag, show k.val s s = 1 from hd s, oneEntry, if_pos rfl]
      ring
    · have hz : (k.val s t).eval 1 = 0 := by simpa [oneEntry, eq] using he s t
      rw [reduced, tab_on _ h, if_neg eq, quotient_spec, hz, oneEntry, if_neg eq]
      simp
  · rw [off (reduced k) h, off k h, off (1 : IA P Pol) h]
    simp

private theorem scaled_act (r : P → ℕ) (hr : StrictMono r) (f : P → Pol) (t : P) :
    let k := dualKernel r (chi r hr)
    (X-1) * act (reduced k) f t = act k f t - X * f t := by
  let k := dualKernel r (chi r hr)
  change (X-1) * act (reduced k) f t = act k f t - X * f t
  calc
    _ = ∑ p, f p * ((X-1) * (reduced k).val p t) := by
      unfold act
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      ring
    _ = ∑ p, (f p * k.val p t - X * (f p * (1 : IA P Pol).val p t)) := by
      apply Finset.sum_congr rfl
      intro p _
      rw [show (X-1) * (reduced k).val p t =
        k.val p t - X * (1 : IA P Pol).val p t from scaled_entry r hr p t]
      ring
    _ = act k f t - X * act (1 : IA P Pol) f t := by
      simp only [act, Finset.sum_sub_distrib, Finset.mul_sum]
    _ = _ := by rw [act_one]

/- Only the coordinate `(r t,t)` represents an actual endpoint. The strict
part of a weighted zeta convolution at this coordinate is `past ... (r t) t`. -/

private theorem layer_sum (r : P → ℕ) (n : ℕ) (f : P → Pol) (t : P) :
    Chow17.L r n f t = ∑ p : P, if p ≤ t ∧ r p = n then f p else 0 := by
  symm
  rw [← Finset.sum_filter]
  change (∑ p ∈ Finset.univ.filter (fun p : P => p ≤ t ∧ r p = n), f p) =
    ∑ p ∈ @Finset.univ (Chow17.Layer r t n) (Chow17.layerFintype r t n), f p.val
  apply Finset.sum_bij
    (fun p hp => (⟨p, (Finset.mem_filter.mp hp).2⟩ : Chow17.Layer r t n))
  · intro p hp; exact Finset.mem_univ _
  · intro a ha b hb e; exact congrArg Subtype.val e
  · intro p _; exact ⟨p.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.property⟩, rfl⟩
  · intro p hp; rfl

private def past (r : P → ℕ) (c : Pol) (f : P → Pol) (n : ℕ) (t : P) : Pol :=
  ∑ p, if p ≤ t ∧ r p < n then c^(n-r p) * f p else 0

private theorem past_succ (r : P → ℕ) (c : Pol) (f : P → Pol) (n : ℕ) (t : P) :
    past r c f (n+1) t = c * (past r c f n t + Chow17.L r n f t) := by
  rw [layer_sum]
  unfold past
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : p ≤ t
  · rcases lt_trichotomy (r p) n with hp | hp | hp
    · have h' : r p < n+1 := by omega
      have d : n+1-r p = (n-r p)+1 := by omega
      simp [h, hp, hp.ne, h', d, pow_succ] <;> ring
    · simp [h, hp]
    · simp [h, hp.ne', not_lt_of_ge hp.le, show ¬r p < n+1 by omega]
  · simp [h]

private theorem act_Z (r : P → ℕ) (hr : StrictMono r) (c : Pol) (f : P → Pol) (t : P) :
    act (Z r c) f t = f t + past r c f (r t) t := by
  rw [act_tri (Z r c) (fun u => by simp [Z_on r c (le_refl u)])]
  apply congrArg (fun v => f t + v)
  unfold past
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : p < t
  · simp [h, h.le, hr h, Z_on r c h.le, mul_comm]
  · by_cases hp : p ≤ t
    · have e : p = t := by by_contra hn; exact h (lt_of_le_of_ne hp hn)
      subst p; simp
    · simp [h, hp]

private def row (r : P → ℕ) (b : ℕ → P → Pol) (t : P) : Pol :=
  b (r t) t + (Chow17.write r b (r t)).2 t

private def aux (r : P → ℕ) (b : ℕ → P → Pol) (t : P) : Pol :=
  row r b t - (Chow17.write r b (r t)).1 t

private theorem aux_layer (r : P → ℕ) (b : ℕ → P → Pol) (n : ℕ) :
    Chow17.L r n (aux r b) =
      Chow17.L r n (b n + (Chow17.write r b n).2 - (Chow17.write r b n).1) := by
  funext t
  apply Finset.sum_congr rfl
  intro p _
  change b (r p.val) p.val + (Chow17.write r b (r p.val)).2 p.val -
    (Chow17.write r b (r p.val)).1 p.val =
    b n p.val + (Chow17.write r b n).2 p.val - (Chow17.write r b n).1 p.val
  rw [p.property.2]

private theorem histories (r : P → ℕ) (b : ℕ → P → Pol) (n : ℕ) (t : P) :
    past r (-X) (aux r b) n t = (Chow17.write r b n).1 t ∧
    past r (-1) (aux r b) n t =
      (Chow17.write r b n).1 t + (X-1) * (Chow17.write r b n).2 t := by
  induction n with
  | zero => simp [past, Chow17.write]
  | succ n ih =>
    let s := Chow17.write r b n
    let v := Chow17.L r n (b n + s.2 - s.1) t
    have hl : Chow17.L r n (aux r b) t = v := congrFun (aux_layer r b n) t
    constructor
    · rw [past_succ, ih.1, hl] <;> rfl
    · rw [past_succ, ih.2, hl]
      change (-1 : Pol) * (s.1 t + (X-1)*s.2 t + v) =
        (-X) * (s.1 t + v) + (X-1) * ((s.1 t + v) - s.2 t)
      ring

theorem register_kernel_equation (r : P → ℕ) (hr : StrictMono r)
    (b : ℕ → P → Pol) (t : P) :
    act (dualKernel r (chi r hr)) (row r b) t =
      X * row r b t - (X-1) * b (r t) t := by
  have hd : act (Z r (-X)) (aux r b) = row r b := by
    funext u
    rw [act_Z r hr, (histories r b (r u) u).1]
    change row r b u - (Chow17.write r b (r u)).1 u +
      (Chow17.write r b (r u)).1 u = _
    abel
  calc
    _ = act (Z r (-1)) (aux r b) t := by
      rw [← hd, ← act_mul, Z_dualChi]
    _ = _ := by
      rw [act_Z r hr, (histories r b (r t) t).2]
      simp only [aux, row]
      ring

private theorem x_sub_one_ne : (X : Pol) - 1 ≠ 0 := by
  intro h
  have e := congrArg (Polynomial.eval (0 : ℤ)) h
  norm_num at e

theorem register_reduced_inverse (r : P → ℕ) (hr : StrictMono r) (b : ℕ → P → Pol) :
    act (reduced (dualKernel r (chi r hr))) (row r b) = fun t => -b (r t) t := by
  funext t
  apply mul_left_cancel₀ x_sub_one_ne
  rw [scaled_act r hr, register_kernel_equation r hr]
  ring

theorem bottom_row [BoundedOrder P] (r : P → ℕ) (hr : StrictMono r) (hb : r ⊥ = 0) :
    row r (Chow17.input (P := P)) = (dualChowFunction r hr (chi r hr)).val ⊥ := by
  let k := dualKernel r (chi r hr)
  let u := reducedUnit r hr k
  have hu : (↑u : IA P Pol) = reduced k := reducedUnit_val r hr k
  have inj : Function.Injective (act (reduced k)) := by
    intro f g h
    rw [← hu] at h
    have e := congrArg (act (↑u⁻¹ : IA P Pol)) h
    have hui : (↑u : IA P Pol) * (↑u⁻¹ : IA P Pol) = 1 := u.val_inv
    simpa only [← act_mul, hui, act_one] using e
  apply inj
  funext t
  have hs : Chow17.input (P := P) (r t) t = (1 : IA P Pol).val ⊥ t := by
    by_cases ht : t = ⊥
    · subst t; simp [hb, Chow17.input, Chow17.seed, oneEntry]
    · cases e : r t <;> simp [Chow17.input, Chow17.seed, ht, Ne.symm ht, oneEntry]
  have hl := congrFun (register_reduced_inverse r hr (Chow17.input (P := P))) t
  have hr' := congrArg (fun a : IA P Pol => a.val ⊥ t) (chow_inverse r hr k).1
  change act (reduced k) ((dualChowFunction r hr (chi r hr)).val ⊥) t =
    -((1 : IA P Pol).val ⊥ t) at hr'
  exact hl.trans ((congrArg Neg.neg hs).trans hr'.symm)

end PaperChow

theorem dualChow_eq_paper_def {P : Type*} [PartialOrder P] [Fintype P] [BoundedOrder P]
    (r : P → ℕ) (hb : r ⊥ = 0) (hr : StrictMono r) :
    Chow17.dualChow r = PaperChow.polynomial r hr :=
  congrFun (PaperChow.bottom_row r hr hb) ⊤

end

#print axioms PaperChow.mobius_inverse
#print axioms PaperChow.chi_degree
#print axioms PaperChow.chi_kernel
#print axioms PaperChow.dualChi_factor
#print axioms PaperChow.dualChi_reducible
#print axioms PaperChow.chow_inverse
#print axioms PaperChow.register_kernel_equation
#print axioms PaperChow.register_reduced_inverse
#print axioms PaperChow.bottom_row
#print axioms dualChow_eq_paper_def
```

The theorem identifies the supplied two-register `dualChow` with CFH’s \(H^*_{\bot,\top}\) for every finite bounded poset with a normalized strictly increasing rank; I could not rerun Lean or independently compare the omitted `s5-final` source.

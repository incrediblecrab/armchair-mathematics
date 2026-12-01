```lean
import Mathlib

noncomputable section

open scoped BigOperators Classical

namespace Chow17

abbrev Pol := Polynomial ℤ
abbrev Vals (P : Type*) := P → Pol

abbrev Layer {P : Type*} [Preorder P] (r : P → ℕ) (z : P) (i : ℕ) :=
  {p : P // p ≤ z ∧ r p = i}

private noncomputable instance layerFintype {P : Type*} [Preorder P] [Finite P]
    (r : P → ℕ) (z : P) (i : ℕ) : Fintype (Layer r z i) :=
  Fintype.ofFinite _

def pick {P A : Type*} [Preorder P] [Finite P] [AddCommMonoid A]
    (r : P → ℕ) (i : ℕ) (f : P → A) (z : P) : A :=
  ∑ p : Layer r z i, f p.val

/- The register implementation from the supplied Chow17 file. -/
section Registers

variable {P : Type*} [PartialOrder P] [Finite P] [BoundedOrder P]

private def L (r : P → ℕ) (i : ℕ) : Vals P →ₗ[Pol] Vals P where
  toFun := pick r i
  map_add' f g := by funext z; simp [pick, Finset.sum_add_distrib]
  map_smul' c f := by
    funext z
    change (∑ p : Layer r z i, c * f p.val) = c * ∑ p : Layer r z i, f p.val
    rw [Finset.mul_sum]

private def seed (z : P) : Pol := if z = ⊥ then 1 else 0

private def input : ℕ → Vals P
  | 0 => seed
  | _ + 1 => 0

private def advance (r : P → ℕ) (i : ℕ) (s : Vals P × Vals P) (y : Vals P) :
    Vals P × Vals P :=
  let v := s.1 + L r i (y - s.1)
  ((-Polynomial.X : Pol) • v, v - s.2)

private def write (r : P → ℕ) (b : ℕ → Vals P) : ℕ → Vals P × Vals P
  | 0 => (0, 0)
  | i + 1 =>
    let s := write r b i
    advance r i s (b i + s.2)

def dualChow (r : P → ℕ) : Pol :=
  input (P := P) (r ⊤) ⊤ + (write r (input (P := P)) (r ⊤)).2 ⊤

end Registers

namespace Paper

open Polynomial

set_option maxHeartbeats 2000000

/- Zero extension identifies functions on intervals with the following
subring. In particular multiplication below is convolution, not pointwise
multiplication; no linear extension of the poset is needed. -/
def incidenceRing (P R : Type*) [PartialOrder P] [Fintype P] [CommRing R] :
    Subring (Matrix P P R) where
  carrier := {a | ∀ s t, ¬ s ≤ t → a s t = 0}
  zero_mem' := by intro s t _; rfl
  one_mem' := by
    intro s t h
    have hn : s ≠ t := fun e => h e.le
    simp [Matrix.one_apply, hn]
  add_mem' := by
    intro a b ha hb s t h
    change a s t + b s t = 0
    rw [ha s t h, hb s t h, add_zero]
  neg_mem' := by
    intro a ha s t h
    change -a s t = 0
    rw [ha s t h, neg_zero]
  mul_mem' := by
    intro a b ha hb s t h
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro w _
    by_cases hw : s ≤ w
    · rw [hb w t (fun hwt => h (hw.trans hwt)), mul_zero]
    · rw [ha s w hw, zero_mul]

abbrev IA (P R : Type*) [PartialOrder P] [Fintype P] [CommRing R] :=
  ↥(incidenceRing P R)

variable {P R S : Type*} [PartialOrder P] [Fintype P] [CommRing R] [CommRing S]

def ent (a : IA P R) (s t : P) : R := a.val s t

private theorem extI {a b : IA P R} (h : ∀ s t, ent a s t = ent b s t) : a = b :=
  Subtype.ext (funext fun s => funext (h s))

private theorem off (a : IA P R) {s t : P} (h : ¬ s ≤ t) : ent a s t = 0 :=
  a.property s t h

private theorem ent_one (s t : P) :
    ent (1 : IA P R) s t = if s = t then 1 else 0 := by
  exact Matrix.one_apply ..

private theorem ent_neg (a : IA P R) (s t : P) : ent (-a) s t = -ent a s t := rfl

private theorem ent_sub (a b : IA P R) (s t : P) :
    ent (a - b) s t = ent a s t - ent b s t := rfl

theorem convolution (a b : IA P R) (s t : P) :
    ent (a * b) s t = ∑ w : P, ent a s w * ent b w t := by
  exact Matrix.mul_apply ..

private theorem diag_mul (a b : IA P R) (s : P) :
    ent (a * b) s s = ent a s s * ent b s s := by
  rw [convolution]
  apply Finset.sum_eq_single s
  · intro w _ hn
    by_cases h : w ≤ s
    · rw [off a (fun h' => hn (le_antisymm h h')), zero_mul]
    · rw [off b h, mul_zero]
  · simp

def onIntervals (f : P → P → R) : IA P R :=
  ⟨fun s t => if s ≤ t then f s t else 0, fun _ _ h => if_neg h⟩

private theorem ent_on (f : P → P → R) (s t : P) :
    ent (onIntervals f) s t = if s ≤ t then f s t else 0 := rfl

/- The same operation implements coefficient change, rank weighting, and
the sign twist. Its product law uses additivity of the interval rank. -/
def weight (r : P → ℕ) (φ : R →+* S) (c : S) (a : IA P R) : IA P S :=
  ⟨fun s t => φ (ent a s t) * c ^ (r t - r s), by
    intro s t h
    change φ (ent a s t) * c ^ (r t - r s) = 0
    simp [off a h]⟩

private theorem ent_weight (r : P → ℕ) (φ : R →+* S) (c : S) (a : IA P R) (s t : P) :
    ent (weight r φ c a) s t = φ (ent a s t) * c ^ (r t - r s) := rfl

private theorem weight_one (r : P → ℕ) (φ : R →+* S) (c : S) :
    weight r φ c (1 : IA P R) = 1 := by
  apply extI
  intro s t
  by_cases e : s = t <;> simp [ent_weight, ent_one, e]

private theorem weight_mul {r : P → ℕ} (hr : Monotone r) (φ : R →+* S)
    (c : S) (a b : IA P R) :
    weight r φ c (a * b) = weight r φ c a * weight r φ c b := by
  apply extI
  intro s t
  simp only [ent_weight, convolution, map_sum, map_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hs : s ≤ w
  · by_cases ht : w ≤ t
    · have h₁ := hr hs
      have h₂ := hr ht
      rw [show r t - r s = (r w - r s) + (r t - r w) by omega, pow_add]
      ring
    · simp [off b ht]
  · simp [off a hs]

/- A unit with prescribed value, constructed in the incidence algebra
itself. A product of n strictly triangular factors needs rank gap ≥ n. -/
private theorem nil_entry (r : P → ℕ) (hr : StrictMono r) (a : IA P R)
    (ha : ∀ s, ent a s s = 0) (n : ℕ) (s t : P) (h : r t < r s + n) :
    ent (a ^ n) s t = 0 := by
  induction n generalizing s t with
  | zero =>
    have hn : s ≠ t := by rintro rfl; omega
    simp [ent_one, hn]
  | succ n ih =>
    rw [pow_succ, convolution]
    apply Finset.sum_eq_zero
    intro w _
    by_cases he : w = t
    · subst w
      simp [ha]
    · by_cases hw : w ≤ t
      · have := hr (lt_of_le_of_ne hw he)
        rw [ih s w (by omega), zero_mul]
      · rw [off a hw, mul_zero]

private theorem geometric (a : IA P R) (n : ℕ) :
    (∑ i ∈ Finset.range n, a ^ i) * (1 - a) = 1 - a ^ n ∧
    (1 - a) * (∑ i ∈ Finset.range n, a ^ i) = 1 - a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    constructor
    · rw [add_mul, ih.1, mul_sub, mul_one, ← pow_succ] <;> abel
    · rw [mul_add, ih.2, sub_mul, one_mul, ← pow_succ'] <;> abel

variable [BoundedOrder P]

private def unitOfDiag (r : P → ℕ) (hr : StrictMono r) (a : IA P R)
    (ha : ∀ s, ent a s s = 1) : (IA P R)ˣ := by
  let N := 1 - a
  let n := r ⊤ + 1
  have hd (s : P) : ent N s s = 0 := by simp [N, ent_sub, ent_one, ha]
  have hz : N ^ n = 0 := by
    apply extI
    intro s t
    have ht := hr.monotone (show t ≤ ⊤ from le_top)
    exact nil_entry r hr N hd n s t (by dsimp only [n]; omega)
  have he : 1 - N = a := by dsimp only [N]; abel
  have h := geometric N n
  simp only [hz, sub_zero, he] at h
  exact ⟨a, ∑ i ∈ Finset.range n, N ^ i, h.2, h.1⟩

def zeta : IA P ℤ := onIntervals fun _ _ => 1

private theorem ent_zeta (s t : P) :
    ent (zeta : IA P ℤ) s t = if s ≤ t then 1 else 0 := rfl

private def zetaUnit (r : P → ℕ) (hr : StrictMono r) : (IA P ℤ)ˣ :=
  unitOfDiag r hr zeta (by intro s; simp [ent_zeta])

def mobius (r : P → ℕ) (hr : StrictMono r) : IA P ℤ :=
  ↑(zetaUnit r hr)⁻¹

theorem mobius_inverse (r : P → ℕ) (hr : StrictMono r) :
    mobius r hr * zeta = 1 ∧ zeta * mobius r hr = 1 :=
  ⟨(zetaUnit r hr).inv_val, (zetaUnit r hr).val_inv⟩

abbrev weighted (r : P → ℕ) (c : Pol) (a : IA P ℤ) : IA P Pol :=
  weight r (C : ℤ →+* Pol) c a

def Z (r : P → ℕ) (c : Pol) : IA P Pol := weighted r c zeta

private theorem ent_Z (r : P → ℕ) (c : Pol) (s t : P) :
    ent (Z r c) s t = if s ≤ t then c ^ (r t - r s) else 0 := by
  by_cases h : s ≤ t <;> simp [Z, ent_weight, ent_zeta, h]

/-- Reflection in the *interval rank*, not in the polynomial's actual
degree. On degree ≤ d this is exactly X^d p(1/X). -/
def reflectAt (d : ℕ) : Pol →+ Pol where
  toFun p := ∑ i ∈ Finset.range (d + 1), monomial (d - i) (p.coeff i)
  map_zero' := by simp
  map_add' p q := by simp [Finset.sum_add_distrib]

private theorem reflect_term (d k : ℕ) (hk : k ≤ d) (a : ℤ) :
    reflectAt d (C a * X ^ k) = C a * X ^ (d - k) := by
  simp only [C_mul_X_pow_eq_monomial]
  change (∑ i ∈ Finset.range (d + 1),
    monomial (d - i) ((monomial k a).coeff i)) = _
  rw [Finset.sum_eq_single k]
  · simp [coeff_monomial]
  · intro j _ hn
    simp [coeff_monomial, hn, Ne.symm hn]
  · intro h
    exact (h (Finset.mem_range.mpr (by omega))).elim

def rev (r : P → ℕ) (a : IA P Pol) : IA P Pol :=
  ⟨fun s t => reflectAt (r t - r s) (ent a s t), by
    intro s t h
    change reflectAt (r t - r s) (ent a s t) = 0
    simp [off a h]⟩

private theorem ent_rev (r : P → ℕ) (a : IA P Pol) (s t : P) :
    ent (rev r a) s t = reflectAt (r t - r s) (ent a s t) := rfl

private theorem rev_const (r : P → ℕ) (a : IA P ℤ) :
    rev r (weighted r 1 a) = weighted r X a := by
  apply extI
  intro s t
  simp only [ent_rev, ent_weight, one_pow, mul_one]
  simpa only [pow_zero, mul_one, Nat.sub_zero] using
    reflect_term (r t - r s) 0 (Nat.zero_le _) (ent a s t)

/-- Definition 2.8, embedding integer entries as constant polynomials. -/
def chi (r : P → ℕ) (hr : StrictMono r) : IA P Pol :=
  weighted r 1 (mobius r hr) * rev r (weighted r 1 zeta)

private theorem rev_product {r : P → ℕ} (hr : Monotone r) (a b : IA P ℤ) :
    rev r (weighted r 1 a * weighted r X b) =
      weighted r X a * weighted r 1 b := by
  apply extI
  intro s t
  simp only [ent_rev, convolution, ent_weight, one_pow, mul_one, map_sum]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hs : s ≤ w
  · by_cases ht : w ≤ t
    · have h₁ := hr hs
      have h₂ := hr ht
      have he : r t - r s - (r t - r w) = r w - r s := by omega
      calc
        _ = reflectAt (r t - r s)
            (C (ent a s w * ent b w t) * X ^ (r t - r w)) := by
              rw [map_mul, mul_assoc]
        _ = _ := by
          rw [reflect_term _ _ (by omega), he, map_mul]
          ring
    · simp [off b ht]
  · simp [off a hs]

private theorem sum_bound {ι : Type*} (s : Finset ι) (f : ι → Pol) (d : ℕ)
    (h : ∀ i ∈ s, (f i).natDegree ≤ d) : (∑ i ∈ s, f i).natDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (natDegree_add_le _ _).trans (max_le (h i (by simp))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))))

theorem chi_rank_bound (r : P → ℕ) (hr : StrictMono r) (s t : P) :
    (ent (chi r hr) s t).natDegree ≤ r t - r s := by
  rw [chi, rev_const, convolution]
  apply sum_bound
  intro w _
  by_cases h : s ≤ w
  · have hw := hr.monotone h
    simp only [ent_weight, one_pow, mul_one, ← mul_assoc, ← map_mul,
      C_mul_X_pow_eq_monomial]
    exact (natDegree_monomial_le _).trans (by omega)
  · simp [ent_weight, off (mobius r hr) h]

theorem chi_inverse (r : P → ℕ) (hr : StrictMono r) :
    chi r hr * rev r (chi r hr) = 1 ∧ rev r (chi r hr) * chi r hr = 1 := by
  let m := mobius r hr
  have l (c : Pol) : weighted r c zeta * weighted r c m = 1 := by
    rw [← weight_mul hr.monotone, (mobius_inverse r hr).2, weight_one]
  have u (c : Pol) : weighted r c m * weighted r c zeta = 1 := by
    rw [← weight_mul hr.monotone, (mobius_inverse r hr).1, weight_one]
  have cancel (c d : Pol) :
      (weighted r c m * weighted r d zeta) *
        (weighted r d m * weighted r c zeta) = 1 := calc
    _ = weighted r c m * ((weighted r d zeta * weighted r d m) *
          weighted r c zeta) := by simp only [mul_assoc]
    _ = 1 := by rw [l, one_mul, u]
  simp only [chi, rev_const, rev_product hr.monotone]
  exact ⟨cancel 1 X, cancel X 1⟩

def sgn (r : P → ℕ) (a : IA P Pol) : IA P Pol :=
  weight r (RingHom.id Pol) (-1) a

def dualKernel (r : P → ℕ) (κ : IA P Pol) : IA P Pol := sgn r (rev r κ)

private theorem sign_weight (r : P → ℕ) (c : Pol) (a : IA P ℤ) :
    weight r (RingHom.id Pol) (-1) (weighted r c a) = weighted r (-c) a := by
  apply extI
  intro s t
  simp only [ent_weight, RingHom.id_apply]
  rw [show -c = c * (-1) by ring, mul_pow]
  ring

theorem dual_factor (r : P → ℕ) (hr : StrictMono r) :
    dualKernel r (chi r hr) = weighted r (-X) (mobius r hr) * Z r (-1) := by
  simp only [dualKernel, sgn, chi, rev_const, rev_product hr.monotone,
    weight_mul hr.monotone, sign_weight, Z]

private theorem z_dual (r : P → ℕ) (hr : StrictMono r) :
    Z r (-X) * dualKernel r (chi r hr) = Z r (-1) := by
  rw [dual_factor, ← mul_assoc]
  unfold Z
  rw [← weight_mul hr.monotone, (mobius_inverse r hr).2, weight_one, one_mul]

private theorem eval_weight (r : P → ℕ) (c : Pol) (a : IA P ℤ) :
    weight r (evalRingHom (1 : ℤ)) 1 (weighted r c a) =
      weight r (RingHom.id ℤ) (c.eval 1) a := by
  apply extI
  intro s t
  change (C (ent a s t) * c ^ (r t - r s)).eval 1 * 1 ^ (r t - r s) =
    ent a s t * c.eval 1 ^ (r t - r s)
  simp

private theorem dual_eval_one (r : P → ℕ) (hr : StrictMono r) :
    weight r (evalRingHom (1 : ℤ)) 1 (dualKernel r (chi r hr)) = 1 := by
  rw [dual_factor, weight_mul hr.monotone]
  simp only [Z, eval_weight, eval_neg, eval_X, eval_one]
  rw [← weight_mul hr.monotone, (mobius_inverse r hr).1, weight_one]

/- Synthetic division by X-1. The remainder is p(1), so this definition
is total and agrees with exact division whenever p(1) = 0. -/
private theorem dvd_sub_eval (p : Pol) : (X - 1 : Pol) ∣ p - C (p.eval 1) := by
  have h : IsRoot (p - C (p.eval 1)) (1 : ℤ) := by simp [IsRoot]
  simpa using (dvd_iff_isRoot.mpr h)

def quotient (p : Pol) : Pol := Classical.choose (dvd_sub_eval p)

private theorem quotient_spec (p : Pol) :
    (X - 1) * quotient p = p - C (p.eval 1) :=
  (Classical.choose_spec (dvd_sub_eval p)).symm

def reduced (κ : IA P Pol) : IA P Pol :=
  onIntervals fun s t => if s = t then -1 else quotient (ent κ s t)

private theorem red_diag (κ : IA P Pol) (s : P) : ent (reduced κ) s s = -1 := by
  simp [reduced, ent_on]

private def redUnit (r : P → ℕ) (hr : StrictMono r) (κ : IA P Pol) : (IA P Pol)ˣ :=
  -(unitOfDiag r hr (-(reduced κ)) (by intro s; simp [ent_neg, red_diag]))

private theorem redUnit_val (r : P → ℕ) (hr : StrictMono r) (κ : IA P Pol) :
    (↑(redUnit r hr κ) : IA P Pol) = reduced κ := by
  change -(-(reduced κ)) = reduced κ
  exact neg_neg _

/-- Definition 2.4: minus the convolution inverse, including on the diagonal. -/
def chow (r : P → ℕ) (hr : StrictMono r) (κ : IA P Pol) : IA P Pol :=
  -(↑(redUnit r hr κ)⁻¹ : IA P Pol)

theorem chow_inverse (r : P → ℕ) (hr : StrictMono r) (κ : IA P Pol) :
    chow r hr κ * reduced κ = -1 ∧ reduced κ * chow r hr κ = -1 := by
  let u := redUnit r hr κ
  have hv : (↑u : IA P Pol) = reduced κ := redUnit_val .. 
  change (-(↑u⁻¹ : IA P Pol)) * reduced κ = -1 ∧
    reduced κ * (-(↑u⁻¹ : IA P Pol)) = -1
  rw [← hv, neg_mul, mul_neg, u.inv_val, u.val_inv]
  exact ⟨rfl, rfl⟩

/-- Definition 3.1 for an arbitrary kernel, then its characteristic specialization. -/
def dualChowFunction (r : P → ℕ) (hr : StrictMono r) (κ : IA P Pol) : IA P Pol :=
  chow r hr (dualKernel r κ)

def Hstar (r : P → ℕ) (hr : StrictMono r) : IA P Pol :=
  dualChowFunction r hr (chi r hr)

def paperDualChow (r : P → ℕ) (hr : StrictMono r) : Pol := ent (Hstar r hr) ⊥ ⊤

theorem reduction_identity (r : P → ℕ) (hr : StrictMono r) (s t : P) :
    let k := dualKernel r (chi r hr)
    ent k s t = (X - 1) * ent (reduced k) s t + X * ent (1 : IA P Pol) s t := by
  let k := dualKernel r (chi r hr)
  change ent k s t = (X - 1) * ent (reduced k) s t + X * ent (1 : IA P Pol) s t
  by_cases e : s = t
  · subst t
    have hd : ent k s s = 1 := by
      simpa only [diag_mul, ent_Z, if_pos le_rfl, Nat.sub_self, pow_zero, one_mul]
        using congrArg (fun a : IA P Pol => ent a s s) (z_dual r hr)
    rw [hd, red_diag, ent_one, if_pos rfl]
    ring
  · by_cases h : s ≤ t
    · have he := congrArg (fun a : IA P ℤ => ent a s t) (dual_eval_one r hr)
      have hz : (ent k s t).eval 1 = 0 := by
        change (ent k s t).eval 1 * 1 ^ (r t - r s) = ent (1 : IA P ℤ) s t at he
        simpa [ent_one, e] using he
      simp [reduced, ent_on, ent_one, e, h, quotient_spec, hz]
    · simp [off k h, off (reduced k) h, ent_one, e]

/- Right action of the actual incidence algebra on rows. -/
def act (v : P → R) (a : IA P R) (t : P) : R :=
  ∑ w : P, v w * ent a w t

private theorem act_one (v : P → R) : act v (1 : IA P R) = v := by
  funext t
  simp [act, ent_one, mul_ite]

private theorem act_mul (v : P → R) (a b : IA P R) :
    act (act v a) b = act v (a * b) := by
  funext t
  simp only [act, convolution, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

private theorem act_neg (v : P → R) (a : IA P R) : act v (-a) = -act v a := by
  funext t
  simp [act, ent_neg, Finset.sum_neg_distrib]

private theorem neg_act (v : P → R) (a : IA P R) : act (-v) a = -act v a := by
  funext t
  simp [act, Finset.sum_neg_distrib]

private theorem delta_act (a : IA P R) (s t : P) :
    act (ent (1 : IA P R) s) a t = ent a s t := by
  change (∑ w : P, ent (1 : IA P R) s w * ent a w t) = _
  rw [← convolution, one_mul]

private theorem act_reduction (r : P → ℕ) (hr : StrictMono r) (v : Vals P) (t : P) :
    let k := dualKernel r (chi r hr)
    act v k t = (X - 1) * act v (reduced k) t + X * v t := by
  let k := dualKernel r (chi r hr)
  change act v k t = (X - 1) * act v (reduced k) t + X * v t
  calc
    _ = ∑ w : P, ((X - 1) * (v w * ent (reduced k) w t) +
          X * (v w * ent (1 : IA P Pol) w t)) := by
            apply Finset.sum_congr rfl
            intro w _
            rw [show ent k w t = (X - 1) * ent (reduced k) w t +
              X * ent (1 : IA P Pol) w t from reduction_identity r hr w t]
            ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      change (X - 1) * act v (reduced k) t + X * act v 1 t = _
      rw [act_one]

private theorem layer_sum (r : P → ℕ) (i : ℕ) (v : Vals P) (t : P) :
    L r i v t = ∑ p : P, if p ≤ t ∧ r p = i then v p else 0 := by
  let S := Finset.univ.filter (fun p : P => p ≤ t ∧ r p = i)
  calc
    _ = ∑ p ∈ S, v p := by
      change (∑ p : Layer r t i, v p.val) = _
      apply Finset.sum_bij (fun p _ => p.val)
      · intro p _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.property⟩
      · intro a _ b _ h
        exact Subtype.ext h
      · intro p hp
        exact ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    _ = _ := by simp only [S, Finset.sum_filter]

private def hist (r : P → ℕ) (c : Pol) (v : ℕ → Vals P) : ℕ → Vals P
  | 0 => 0
  | n + 1 => c • (hist r c v n + L r n (v n))

private theorem hist_sum (r : P → ℕ) (c : Pol) (v : ℕ → Vals P) (n : ℕ) (t : P) :
    hist r c v n t = ∑ p : P, if p ≤ t ∧ r p < n
      then c ^ (n - r p) * v (r p) p else 0 := by
  induction n with
  | zero => simp [hist]
  | succ n ih =>
    change c * (hist r c v n t + L r n (v n) t) = _
    rw [ih, layer_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : p ≤ t
    · rcases lt_trichotomy (r p) n with h | h | h
      · have he : n + 1 - r p = (n - r p) + 1 := by omega
        simp [hp, h, h.ne, show r p < n + 1 by omega, he, pow_succ] <;> ring
      · simp [hp, h, show n + 1 - n = 1 by omega]
      · simp [hp, h.ne', show ¬ r p < n by omega, show ¬ r p < n + 1 by omega]
    · simp [hp]

private def actual (r : P → ℕ) (v : ℕ → Vals P) (p : P) : Pol := v (r p) p

private theorem act_Z (r : P → ℕ) (hr : StrictMono r) (v : ℕ → Vals P)
    (c : Pol) (t : P) :
    act (actual r v) (Z r c) t = v (r t) t + hist r c v (r t) t := by
  calc
    _ = ∑ w : P, ((if w = t then v (r w) w else 0) +
        (if w ≤ t ∧ r w < r t then c ^ (r t - r w) * v (r w) w else 0)) := by
          apply Finset.sum_congr rfl
          intro w _
          by_cases e : w = t
          · subst w; simp [actual, ent_Z]
          · by_cases h : w ≤ t
            · have h' := hr (lt_of_le_of_ne h e)
              simp [actual, ent_Z, h, e, h', mul_comm]
            · simp [actual, ent_Z, h, e]
    _ = _ := by rw [Finset.sum_add_distrib, hist_sum]; simp

private def output (r : P → ℕ) (b : ℕ → Vals P) (n : ℕ) : Vals P :=
  b n + (write r b n).2

private def aux (r : P → ℕ) (b : ℕ → Vals P) (n : ℕ) : Vals P :=
  output r b n - (write r b n).1

/- The first register is the strict (-X)-zeta history. The second
identity recovers the strict (-1)-zeta history without division. -/
private theorem tracked (r : P → ℕ) (b : ℕ → Vals P) (n : ℕ) (t : P) :
    hist r (-X) (aux r b) n t = (write r b n).1 t ∧
    hist r (-1) (aux r b) n t =
      (write r b n).1 t + (X - 1) * (write r b n).2 t := by
  induction n with
  | zero => simp [hist, write]
  | succ n ih =>
    let s := write r b n
    let l := L r n (aux r b n)
    change -X * (hist r (-X) (aux r b) n t + l t) = -X * (s.1 t + l t) ∧
      (-1 : Pol) * (hist r (-1) (aux r b) n t + l t) =
        -X * (s.1 t + l t) + (X - 1) * ((s.1 t + l t) - s.2 t)
    rw [ih.1, ih.2]
    constructor <;> dsimp only [s] <;> ring

private theorem x_sub_one_ne : (X : Pol) - 1 ≠ 0 := by
  intro h
  have e := congrArg (fun p : Pol => p.eval 0) h
  norm_num at e

/-- At actual endpoints the registers act by right convolution with H*.
The forcing row is arbitrary; only its actual entries affect the answer. -/
theorem register_action (r : P → ℕ) (hr : StrictMono r) (b : ℕ → Vals P) :
    actual r (output r b) = act (actual r b) (Hstar r hr) := by
  let a := actual r (aux r b)
  let v := actual r b
  let h := actual r (output r b)
  let k := dualKernel r (chi r hr)
  have hA : act a (Z r (-X)) = h := by
    funext t
    change act (actual r (aux r b)) (Z r (-X)) t = output r b (r t) t
    rw [act_Z r hr, (tracked r b (r t) t).1]
    change (output r b (r t) t - (write r b (r t)).1 t) +
      (write r b (r t)).1 t = _
    abel
  have hB (t : P) : act a (Z r (-1)) t = X * h t - (X - 1) * v t := by
    change act (actual r (aux r b)) (Z r (-1)) t = _
    rw [act_Z r hr, (tracked r b (r t) t).2]
    let s := write r b (r t)
    change (b (r t) t + s.2 t - s.1 t) + (s.1 t + (X - 1) * s.2 t) =
      X * (b (r t) t + s.2 t) - (X - 1) * b (r t) t
    ring
  have hK (t : P) : act h k t = X * h t - (X - 1) * v t := calc
    _ = act (act a (Z r (-X))) k t := by rw [hA]
    _ = act a (Z r (-X) * k) t := congrFun (act_mul ..) t
    _ = _ := by rw [show Z r (-X) * k = Z r (-1) from z_dual r hr]; exact hB t
  have hred : act h (reduced k) = -v := by
    funext t
    change act h (reduced k) t = -v t
    apply mul_left_cancel₀ x_sub_one_ne
    have e : (X - 1) * act h (reduced k) t + X * h t =
        X * h t - (X - 1) * v t :=
      (act_reduction r hr h t).symm.trans (hK t)
    linear_combination e
  have he : act (act h (reduced k)) (chow r hr k) = act h (-1) :=
    (act_mul ..).trans (congrArg (act h) (chow_inverse r hr k).2)
  rw [hred, neg_act, act_neg, act_one] at he
  exact neg_inj.mp he.symm

theorem bottom_entry (r : P → ℕ) (hr : StrictMono r) (hb : r ⊥ = 0) :
    dualChow r = paperDualChow r hr := by
  have hseed : actual r (input (P := P)) = ent (1 : IA P Pol) ⊥ := by
    funext p
    by_cases e : p = ⊥
    · subst p
      simp [actual, hb, input, seed, ent_one]
    · cases h : r p <;> simp [actual, h, input, seed, ent_one, e, Ne.symm e]
  change actual r (output r (input (P := P))) ⊤ = ent (Hstar r hr) ⊥ ⊤
  rw [register_action r hr, hseed, delta_act]

end Paper
end Chow17

theorem dualChow_eq_paper_def {P : Type*} [PartialOrder P] [BoundedOrder P] [Fintype P]
    (r : P → ℕ) (hb : r ⊥ = 0) (hr : StrictMono r) :
    Chow17.dualChow r = Chow17.Paper.paperDualChow r hr :=
  Chow17.Paper.bottom_entry r hr hb

end

#print axioms Chow17.Paper.mobius_inverse
#print axioms Chow17.Paper.chi_rank_bound
#print axioms Chow17.Paper.chi_inverse
#print axioms Chow17.Paper.dual_factor
#print axioms Chow17.Paper.chow_inverse
#print axioms Chow17.Paper.reduction_identity
#print axioms Chow17.Paper.register_action
#print axioms dualChow_eq_paper_def
```

The file identifies the supplied two-register `dualChow` with the paper’s bottom-to-top entry for every finite bounded poset with normalized strictly increasing rank; compilation and comparison with the omitted `s5-final` source were not verified here.

```lean
import Mathlib

noncomputable section

open scoped BigOperators Classical
open Polynomial

namespace Chow17

/- The two-register definition from the supplied s4-end-to-end-a1 file.
It is independent of the incidence-algebra construction below. -/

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
  ((-X : Pol) • v, v - s.2)

private def write (r : P → ℕ) (b : ℕ → Vals P) : ℕ → Vals P × Vals P
  | 0 => (0, 0)
  | i + 1 =>
    let s := write r b i
    advance r i s (b i + s.2)

def dualChow (r : P → ℕ) : Pol :=
  input (P := P) (r ⊤) ⊤ + (write r (input (P := P)) (r ⊤)).2 ⊤

end Registers
end Chow17

namespace PaperChow

abbrev Pol := Polynomial ℤ

/-- Zero extension from comparable pairs embeds the incidence algebra
as a subalgebra of the matrix algebra. -/
def incidence (P R : Type*) [PartialOrder P] [Fintype P] [CommRing R] :
    Subalgebra R (Matrix P P R) where
  carrier := {a | ∀ s t, ¬ s ≤ t → a s t = 0}
  zero_mem' := by intro s t _; rfl
  one_mem' := by
    intro s t hn
    have ne : s ≠ t := by rintro rfl; exact hn le_rfl
    simp [ne]
  add_mem' := by
    intro a b ha hb s t hn
    change a s t + b s t = 0
    rw [ha s t hn, hb s t hn, add_zero]
  mul_mem' := by
    intro a b ha hb s t hn
    change (∑ w : P, a s w * b w t) = 0
    apply Finset.sum_eq_zero
    intro w _
    by_cases h : s ≤ w
    · rw [hb w t (fun k => hn (h.trans k)), mul_zero]
    · rw [ha s w h, zero_mul]
  algebraMap_mem' := by
    intro c s t hn
    have ne : s ≠ t := by rintro rfl; exact hn le_rfl
    rw [Algebra.algebraMap_eq_smul_one]
    simp [Matrix.smul_apply, ne]

abbrev IA (P R : Type*) [PartialOrder P] [Fintype P] [CommRing R] :=
  ↥(incidence P R)

variable {P R : Type*} [PartialOrder P] [Fintype P] [CommRing R]

def table (f : P → P → R) : IA P R :=
  ⟨fun s t => if s ≤ t then f s t else 0, by
    intro s t hn
    exact if_neg hn⟩

private theorem table_on (f : P → P → R) {s t : P} (h : s ≤ t) :
    (table f).val s t = f s t := if_pos h

private theorem ext_on {a b : IA P R}
    (h : ∀ s t, s ≤ t → a.val s t = b.val s t) : a = b := by
  apply Subtype.ext
  funext s t
  by_cases hs : s ≤ t
  · exact h s t hs
  · exact (a.property s t hs).trans (b.property s t hs).symm

def interval (s t : P) : Finset P := Finset.univ.filter fun w => s ≤ w ∧ w ≤ t

@[simp] private theorem mem_interval {s t w : P} :
    w ∈ interval s t ↔ s ≤ w ∧ w ≤ t := by simp [interval]

private theorem interval_self (s : P) : interval s s = {s} := by
  ext w
  simp only [mem_interval, Finset.mem_singleton]
  exact ⟨fun ⟨h, k⟩ => le_antisymm k h, by rintro rfl; exact ⟨le_rfl, le_rfl⟩⟩

theorem convolution (a b : IA P R) (s t : P) :
    (a * b).val s t = ∑ w ∈ interval s t, a.val s w * b.val w t := by
  change (∑ w : P, a.val s w * b.val w t) = _
  rw [interval, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro w _
  split_ifs with h
  · rfl
  · by_cases hs : s ≤ w
    · rw [b.property w t (fun ht => h ⟨hs, ht⟩), mul_zero]
    · rw [a.property s w hs, zero_mul]

private theorem diagonal_mul (a b : IA P R) (s : P) :
    (a * b).val s s = a.val s s * b.val s s := by
  rw [convolution, interval_self, Finset.sum_singleton]

def zeta (P R : Type*) [PartialOrder P] [Fintype P] [CommRing R] : IA P R :=
  table fun _ _ => 1

private theorem zeta_on {s t : P} (h : s ≤ t) : (zeta P R).val s t = 1 :=
  table_on _ h

section Inversion

variable [BoundedOrder P]

private theorem nilpotent_strict (r : P → ℕ) (hr : StrictMono r) (a : IA P R)
    (ha : ∀ s, a.val s s = 0) : a ^ (r ⊤ + 1) = 0 := by
  have vanish (n : ℕ) : ∀ s t, s ≤ t → r t < r s + n → (a ^ n).val s t = 0 := by
    induction n with
    | zero =>
      intro s t h hn
      have := hr.monotone h
      omega
    | succ n ih =>
      intro s t h hn
      rw [pow_succ, convolution]
      apply Finset.sum_eq_zero
      intro w hw
      obtain ⟨hs, ht⟩ := mem_interval.mp hw
      by_cases e : w = t
      · subst w
        rw [ha, mul_zero]
      · have := hr (lt_of_le_of_ne ht e)
        rw [ih s w hs (by omega), zero_mul]
  apply ext_on
  intro s t h
  have := hr.monotone (show t ≤ ⊤ from le_top)
  exact vanish _ s t h (by omega)

private theorem geometric_products {T : Type*} [Ring T] (a : T) (n : ℕ) :
    (∑ i ∈ Finset.range n, a ^ i) * (1 - a) = 1 - a ^ n ∧
    (1 - a) * (∑ i ∈ Finset.range n, a ^ i) = 1 - a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    constructor
    · rw [add_mul, ih.1, pow_succ]
      noncomm_ring
    · rw [mul_add, ih.2, pow_succ']
      noncomm_ring

/-- A unit-diagonal incidence function has a two-sided inverse given
by a finite geometric series in its strictly supported part. -/
def normalizedUnit (r : P → ℕ) (hr : StrictMono r) (a : IA P R)
    (ha : ∀ s, a.val s s = 1) : (IA P R)ˣ := by
  let N := 1 - a
  let n := r ⊤ + 1
  have hN : N ^ n = 0 := nilpotent_strict r hr N (by
    intro s
    change (1 : Matrix P P R) s s - a.val s s = 0
    simp [ha])
  have he : 1 - N = a := by dsimp [N]; abel
  have h := geometric_products N n
  simp only [he, hN, sub_zero] at h
  exact ⟨a, ∑ i ∈ Finset.range n, N ^ i, h.2, h.1⟩

private def zetaUnit (r : P → ℕ) (hr : StrictMono r) : (IA P ℤ)ˣ :=
  normalizedUnit r hr (zeta P ℤ) (fun s => zeta_on (le_refl s))

def mobius (r : P → ℕ) (hr : StrictMono r) : IA P ℤ :=
  ↑((zetaUnit r hr)⁻¹)

theorem mobius_inverse (r : P → ℕ) (hr : StrictMono r) :
    mobius r hr * zeta P ℤ = 1 ∧ zeta P ℤ * mobius r hr = 1 :=
  ⟨(zetaUnit r hr).inv_val, (zetaUnit r hr).val_inv⟩

private theorem mobius_sum (r : P → ℕ) (hr : StrictMono r) (s t : P) :
    (∑ w ∈ interval s t, (mobius r hr).val s w) = (1 : Matrix P P ℤ) s t := by
  calc
    _ = (mobius r hr * zeta P ℤ).val s t := by
      rw [convolution]
      apply Finset.sum_congr rfl
      intro w hw
      rw [zeta_on (mem_interval.mp hw).2, mul_one]
    _ = _ := congrArg (fun a : IA P ℤ => a.val s t) (mobius_inverse r hr).1

end Inversion

/-- Reversal relative to interval rank `d`, not to actual polynomial degree.
For degree at most `d`, this sends `p` to `X^d p(1/X)`. -/
def reversePoly (d : ℕ) (p : Pol) : Pol :=
  ∑ i ∈ Finset.range (d + 1), monomial (d - i) (p.coeff i)

private theorem reverse_sum {I : Type*} (d : ℕ) (S : Finset I) (f : I → Pol) :
    reversePoly d (∑ i ∈ S, f i) = ∑ i ∈ S, reversePoly d (f i) := by
  have add (p q : Pol) :
      reversePoly d (p + q) = reversePoly d p + reversePoly d q := by
    simp only [reversePoly, coeff_add, map_add, Finset.sum_add_distrib]
  induction S using Finset.induction_on with
  | empty => simp [reversePoly]
  | insert i S hi ih => simp only [Finset.sum_insert hi, add, ih]

private theorem reverse_monomial (d i : ℕ) (hi : i ≤ d) (a : ℤ) :
    reversePoly d (monomial i a) = monomial (d - i) a := by
  unfold reversePoly
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [coeff_monomial, Ne.symm hj]
  · intro h
    exact (h (Finset.mem_range.mpr (by omega))).elim

private theorem reverse_one (d : ℕ) : reversePoly d 1 = X ^ d := by
  calc
    _ = reversePoly d (monomial 0 (1 : ℤ)) := by simp
    _ = monomial (d - 0) 1 := reverse_monomial d 0 (Nat.zero_le _) 1
    _ = _ := by rw [← C_mul_X_pow_eq_monomial]; simp

def rev (r : P → ℕ) (a : IA P Pol) : IA P Pol :=
  table fun s t => reversePoly (r t - r s) (a.val s t)

def twist (r : P → ℕ) (c : Pol) (a : IA P Pol) : IA P Pol :=
  table fun s t => c ^ (r t - r s) * a.val s t

def sgn (r : P → ℕ) := twist r (-1)

def dualKernel (r : P → ℕ) (κ : IA P Pol) : IA P Pol :=
  sgn r (rev r κ)

private theorem twist_one (r : P → ℕ) (a : IA P Pol) : twist r 1 a = a := by
  apply ext_on
  intro s t h
  simp [twist, table_on _ h]

/-- At weight one this is coefficient extension from integers to polynomials. -/
def weight (r : P → ℕ) (c : Pol) (a : IA P ℤ) : IA P Pol :=
  ⟨fun s t => C (a.val s t) * c ^ (r t - r s), by
    intro s t hn
    simp [a.property s t hn]⟩

def Z (r : P → ℕ) (c : Pol) := weight r c (zeta P ℤ)

theorem Z_on (r : P → ℕ) (c : Pol) {s t : P} (h : s ≤ t) :
    (Z r c).val s t = c ^ (r t - r s) := by
  change C ((zeta P ℤ).val s t) * _ = _
  simp [zeta_on h]

private theorem rev_zeta (r : P → ℕ) : rev r (zeta P Pol) = Z r X := by
  apply ext_on
  intro s t h
  rw [rev, table_on _ h, zeta_on h, reverse_one, Z_on r X h]

omit [Fintype P] in
private theorem gap_add (r : P → ℕ) (hr : Monotone r) {s w t : P}
    (hs : s ≤ w) (ht : w ≤ t) : r t - r s = (r w - r s) + (r t - r w) := by
  have := hr hs
  have := hr ht
  omega

private theorem weight_mul (r : P → ℕ) (hr : Monotone r) (c : Pol)
    (a b : IA P ℤ) : weight r c (a * b) = weight r c a * weight r c b := by
  apply ext_on
  intro s t _
  change C ((a*b).val s t) * c ^ (r t - r s) = _
  rw [convolution a b, map_sum, Finset.sum_mul, convolution]
  apply Finset.sum_congr rfl
  intro w hw
  obtain ⟨hs, ht⟩ := mem_interval.mp hw
  change C (a.val s w * b.val w t) * c ^ (r t - r s) =
    (C (a.val s w) * c ^ (r w - r s)) * (C (b.val w t) * c ^ (r t - r w))
  rw [map_mul, gap_add r hr hs ht, pow_add]
  ring

private theorem weight_identity (r : P → ℕ) (c : Pol) :
    weight r c (1 : IA P ℤ) = 1 := by
  apply ext_on
  intro s t _
  change C ((1 : Matrix P P ℤ) s t) * _ = (1 : Matrix P P Pol) s t
  by_cases e : s = t <;> simp [Matrix.one_apply, e]

variable [BoundedOrder P]

/-- Definition 2.8: `χ = μ * ζ.rev`. -/
def chi (r : P → ℕ) (hr : StrictMono r) : IA P Pol :=
  weight r 1 (mobius r hr) * rev r (zeta P Pol)

theorem chi_entries (r : P → ℕ) (hr : StrictMono r) (s t : P) :
    (chi r hr).val s t =
      ∑ w ∈ interval s t, monomial (r t - r w) ((mobius r hr).val s w) := by
  rw [chi, rev_zeta, convolution]
  apply Finset.sum_congr rfl
  intro w hw
  rw [Z_on r X (mem_interval.mp hw).2]
  change (C _ * (1 : Pol) ^ _) * X ^ _ = _
  simp only [one_pow, mul_one, C_mul_X_pow_eq_monomial]

private theorem degree_sum {I : Type*} (S : Finset I) (f : I → Pol) (d : ℕ)
    (h : ∀ i ∈ S, (f i).natDegree ≤ d) : (∑ i ∈ S, f i).natDegree ≤ d := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (natDegree_add_le _ _).trans (max_le (h i (by simp))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))))

theorem chi_degree (r : P → ℕ) (hr : StrictMono r) (s t : P) :
    ((chi r hr).val s t).natDegree ≤ r t - r s := by
  rw [chi_entries]
  apply degree_sum
  intro w hw
  have := hr.monotone (mem_interval.mp hw).1
  exact (natDegree_monomial_le _).trans (by omega)

private theorem rev_chi_entries (r : P → ℕ) (hr : StrictMono r) {s t : P}
    (hst : s ≤ t) :
    (rev r (chi r hr)).val s t =
      ∑ w ∈ interval s t, monomial (r w - r s) ((mobius r hr).val s w) := by
  rw [rev, table_on _ hst, chi_entries, reverse_sum]
  apply Finset.sum_congr rfl
  intro w hw
  obtain ⟨hs, ht⟩ := mem_interval.mp hw
  have e := gap_add r hr.monotone hs ht
  rw [reverse_monomial _ _ (by omega), show r t - r s - (r t - r w) = r w - r s by omega]

/-- Reversal exchanges the two rank gaps in each summand without
exchanging the order of the convolution factors. -/
private theorem factor (r : P → ℕ) (hr : StrictMono r) (c : Pol) :
    twist r c (rev r (chi r hr)) = weight r (c * X) (mobius r hr) * Z r c := by
  apply ext_on
  intro s t h
  rw [twist, table_on _ h, rev_chi_entries r hr h, Finset.mul_sum, convolution]
  apply Finset.sum_congr rfl
  intro w hw
  obtain ⟨hs, ht⟩ := mem_interval.mp hw
  rw [Z_on r c ht, ← C_mul_X_pow_eq_monomial]
  change c ^ (r t - r s) * (C _ * X ^ (r w - r s)) =
    (C _ * (c * X) ^ (r w - r s)) * c ^ (r t - r w)
  rw [gap_add r hr.monotone hs ht, pow_add, mul_pow]
  ring

private theorem weighted_inverse (r : P → ℕ) (hr : StrictMono r) (c : Pol) :
    weight r c (mobius r hr) * Z r c = 1 ∧
    Z r c * weight r c (mobius r hr) = 1 := by
  obtain ⟨hm, hz⟩ := mobius_inverse r hr
  unfold Z
  constructor
  · rw [← weight_mul r hr.monotone, hm, weight_identity]
  · rw [← weight_mul r hr.monotone, hz, weight_identity]

private theorem cross {T : Type*} [Monoid T] {a b c d : T}
    (h : b * c = 1) (k : a * d = 1) : (a*b)*(c*d) = 1 := calc
  _ = a * ((b*c)*d) := by simp only [mul_assoc]
  _ = 1 := by rw [h, one_mul, k]

theorem chi_reverse_inverse (r : P → ℕ) (hr : StrictMono r) :
    chi r hr * rev r (chi r hr) = 1 ∧ rev r (chi r hr) * chi r hr = 1 := by
  have he := factor r hr 1
  rw [twist_one, one_mul] at he
  rw [he]
  simp only [chi, rev_zeta]
  exact ⟨cross (weighted_inverse r hr X).2 (weighted_inverse r hr 1).1,
    cross (weighted_inverse r hr 1).2 (weighted_inverse r hr X).1⟩

theorem dual_factor (r : P → ℕ) (hr : StrictMono r) :
    dualKernel r (chi r hr) = weight r (-X) (mobius r hr) * Z r (-1) := by
  simpa only [dualKernel, sgn, neg_one_mul] using factor r hr (-1)

theorem intertwine (r : P → ℕ) (hr : StrictMono r) :
    Z r (-X) * dualKernel r (chi r hr) = Z r (-1) := by
  rw [dual_factor, ← mul_assoc, (weighted_inverse r hr (-X)).2, one_mul]

private theorem dual_diag (r : P → ℕ) (hr : StrictMono r) (s : P) :
    (dualKernel r (chi r hr)).val s s = 1 := by
  have h := congrArg (fun a : IA P Pol => a.val s s) (intertwine r hr)
  change (Z r (-X) * dualKernel r (chi r hr)).val s s = (Z r (-1)).val s s at h
  simpa only [diagonal_mul, Z_on r _ (le_refl s), Nat.sub_self, pow_zero, one_mul] using h

theorem strict_divisible (r : P → ℕ) (hr : StrictMono r) {s t : P} (h : s < t) :
    (X : Pol) - 1 ∣ (dualKernel r (chi r hr)).val s t := by
  have root : IsRoot ((dualKernel r (chi r hr)).val s t) (1 : ℤ) := by
    change evalRingHom (1 : ℤ) ((twist r (-1) (rev r (chi r hr))).val s t) = 0
    rw [twist, table_on _ h.le, rev_chi_entries r hr h.le, map_mul, map_sum]
    have hm (i : ℕ) (a : ℤ) : evalRingHom (1 : ℤ) (monomial i a) = a := by
      change (monomial i a).eval 1 = a
      simp [eval_monomial]
    simp only [hm, mobius_sum, Matrix.one_apply, if_neg h.ne, mul_zero]
  have hd : X - C (1 : ℤ) ∣ (dualKernel r (chi r hr)).val s t :=
    Polynomial.dvd_iff_isRoot.mpr root
  simpa using hd

private theorem denominator_ne : (X : Pol) - 1 ≠ 0 := by
  intro h
  have he := congrArg (Polynomial.eval (0 : ℤ)) h
  norm_num at he

private def quotient (p : Pol) : Pol :=
  Function.invFun (fun q : Pol => (X - 1) * q) p

private theorem quotient_spec {p : Pol} (h : X - 1 ∣ p) : (X-1) * quotient p = p := by
  obtain ⟨q, rfl⟩ := h
  have inj : Function.Injective (fun u : Pol => (X-1) * u) :=
    fun _ _ he => mul_left_cancel₀ denominator_ne he
  exact congrArg (fun u : Pol => (X-1) * u) (Function.leftInverse_invFun inj q)

/-- The reduced kernel has diagonal `-1`. On strict intervals the
division is exact for the kernel used here, by `strict_divisible`. -/
def reduced (κ : IA P Pol) : IA P Pol :=
  table fun s t => if s = t then -1 else quotient (κ.val s t)

omit [BoundedOrder P] in
private theorem reduced_diag (κ : IA P Pol) (s : P) : (reduced κ).val s s = -1 := by
  simp [reduced, table_on _ (le_refl s)]

private def reducedUnit (r : P → ℕ) (hr : StrictMono r) (κ : IA P Pol) :
    (IA P Pol)ˣ :=
  -(normalizedUnit r hr (-(reduced κ)) (by
    intro s
    change -((reduced κ).val s s) = 1
    simp [reduced_diag]))

private theorem reducedUnit_val (r : P → ℕ) (hr : StrictMono r) (κ : IA P Pol) :
    (reducedUnit r hr κ).val = reduced κ := by
  change -(-(reduced κ)) = reduced κ
  exact neg_neg _

/-- Definition 2.4: minus the convolution inverse of the reduced kernel. -/
def chow (r : P → ℕ) (hr : StrictMono r) (κ : IA P Pol) : IA P Pol :=
  -((reducedUnit r hr κ)⁻¹.val)

/-- Definition 3.1, before specializing the kernel. -/
def dualChowFunction (r : P → ℕ) (hr : StrictMono r) (κ : IA P Pol) : IA P Pol :=
  chow r hr (dualKernel r κ)

def Hstar (r : P → ℕ) (hr : StrictMono r) : IA P Pol :=
  dualChowFunction r hr (chi r hr)

def paperPolynomial (r : P → ℕ) (hr : StrictMono r) : Pol := (Hstar r hr).val ⊥ ⊤

private theorem neg_pair_product {T : Type*} [Ring T] (a b : T) (h : a * b = 1) :
    (-a) * (-b) = 1 := calc
  (-a) * (-b) = a * b := by noncomm_ring
  _ = 1 := h

theorem chow_inverse (r : P → ℕ) (hr : StrictMono r) (κ : IA P Pol) :
    chow r hr κ * (-reduced κ) = 1 ∧ (-reduced κ) * chow r hr κ = 1 := by
  let U := reducedUnit r hr κ
  have he : U.val = reduced κ := reducedUnit_val r hr κ
  change (-U.inv) * (-reduced κ) = 1 ∧ (-reduced κ) * (-U.inv) = 1
  rw [← he]
  exact ⟨neg_pair_product U.inv U.val U.inv_val,
    neg_pair_product U.val U.inv U.val_inv⟩

private theorem reduction (r : P → ℕ) (hr : StrictMono r) (s t : P) :
    let K := dualKernel r (chi r hr)
    (X-1) * (reduced K).val s t = K.val s t - X * (1 : Matrix P P Pol) s t := by
  dsimp only
  by_cases e : s = t
  · subst t
    rw [reduced_diag, dual_diag]
    simp
  · by_cases h : s ≤ t
    · rw [reduced, table_on _ h, if_neg e, quotient_spec (strict_divisible r hr
        (lt_of_le_of_ne h e))]
      simp [e]
    · rw [(reduced _).property s t h, (dualKernel r (chi r hr)).property s t h]
      simp [e]

def act (v : P → R) (a : IA P R) (t : P) : R :=
  ∑ p : P, v p * a.val p t

omit [BoundedOrder P] in
theorem act_mul (v : P → R) (a b : IA P R) : act (act v a) b = act v (a*b) := by
  funext t
  change (∑ w : P, (∑ p : P, v p * a.val p w) * b.val w t) =
    ∑ p : P, v p * (∑ w : P, a.val p w * b.val w t)
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

omit [BoundedOrder P] in
theorem act_one (v : P → R) : act v 1 = v := by
  funext t
  change (∑ p : P, v p * (1 : Matrix P P R) p t) = v t
  simp [Matrix.one_apply, mul_ite]

omit [BoundedOrder P] in
theorem act_delta (s : P) (a : IA P R) :
    act (fun p => if p = s then 1 else 0) a = a.val s := by
  funext t
  simp [act, ite_mul]

theorem reduction_on_rows (r : P → ℕ) (hr : StrictMono r) (v : P → Pol) (t : P) :
    let K := dualKernel r (chi r hr)
    (1-X) * act v (-reduced K) t = act v K t - X * v t := by
  let K := dualKernel r (chi r hr)
  change (1-X) * act v (-reduced K) t = act v K t - X * v t
  have he (p : P) : (1-X) * (-reduced K).val p t =
      K.val p t - X * (1 : Matrix P P Pol) p t := by
    change (1-X) * -((reduced K).val p t) = _
    calc
      _ = (X-1) * (reduced K).val p t := by ring
      _ = _ := reduction r hr p t
  calc
    _ = ∑ p : P, v p * ((1-X) * (-reduced K).val p t) := by
      rw [act, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      ring
    _ = ∑ p : P, (v p * K.val p t - X * (v p * (1 : Matrix P P Pol) p t)) := by
      apply Finset.sum_congr rfl
      intro p _
      rw [he]
      ring
    _ = act v K t - X * act v 1 t := by
      simp only [act, Finset.sum_sub_distrib, Finset.mul_sum]
      rfl
    _ = _ := by rw [act_one]

end PaperChow

namespace Chow17

open PaperChow

variable {P : Type*} [PartialOrder P] [Fintype P] [BoundedOrder P]

omit [BoundedOrder P] in
private theorem layer_sum (r : P → ℕ) (i : ℕ) (v : Vals P) (t : P) :
    L r i v t = ∑ p : P, if r p = i ∧ p ≤ t then v p else 0 := by
  calc
    _ = ∑ p ∈ Finset.univ.filter (fun p : P => r p = i ∧ p ≤ t), v p := by
      change (pick r i v t) = _
      unfold pick
      apply Finset.sum_bij (fun (p : Layer r t i) _ => p.val)
      · intro p _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2.2, p.2.1⟩
      · intro a _ b _ he
        exact Subtype.ext he
      · intro p hp
        obtain ⟨_, hi, ht⟩ := Finset.mem_filter.mp hp
        exact ⟨⟨p, ht, hi⟩, Finset.mem_univ _, rfl⟩
      · intro _ _
        rfl
    _ = _ := by rw [Finset.sum_filter]

private def history (r : P → ℕ) (c : Pol) (f : ℕ → Vals P) : ℕ → Vals P
  | 0 => 0
  | n+1 => c • (history r c f n + L r n (f n))

private theorem history_sum (r : P → ℕ) (c : Pol) (f : ℕ → Vals P) (t : P) (n : ℕ) :
    history r c f n t =
      ∑ p : P, if r p < n ∧ p ≤ t then c^(n - r p) * f (r p) p else 0 := by
  induction n with
  | zero => simp [history]
  | succ n ih =>
    change c * (history r c f n t + L r n (f n) t) = _
    rw [ih, layer_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rcases lt_trichotomy (r p) n with hp | hp | hp
    · have hgap : n+1-r p = (n-r p)+1 := by omega
      by_cases ht : p ≤ t <;>
        simp [hp, hp.ne, ht, Nat.lt_succ_of_lt hp, hgap, pow_succ] <;> ring
    · by_cases ht : p ≤ t <;> simp [hp, ht, show n+1-n = 1 by omega]
    · have hn : ¬r p < n+1 := by omega
      simp [hp.ne', not_lt_of_ge hp.le, hn]

private theorem weighted_entry (r : P → ℕ) (hr : StrictMono r) (c : Pol)
    (f : ℕ → Vals P) (t : P) :
    act (fun p => f (r p) p) (Z r c) t = f (r t) t + history r c f (r t) t := by
  have single : (∑ p : P, if p = t then f (r p) p else 0) = f (r t) t := by simp
  rw [history_sum, ← single, ← Finset.sum_add_distrib]
  unfold act
  apply Finset.sum_congr rfl
  intro p _
  by_cases e : p = t
  · subst p
    simp [Z_on r c (le_refl t)]
  · by_cases h : p ≤ t
    · have hlt := hr (lt_of_le_of_ne h e)
      rw [Z_on r c h]
      simp [h, hlt, e, mul_comm]
    · rw [(Z r c).property p t h]
      simp [h, e]

private def output (r : P → ℕ) (b : ℕ → Vals P) (n : ℕ) :=
  b n + (write r b n).2

private def auxiliary (r : P → ℕ) (b : ℕ → Vals P) (n : ℕ) :=
  output r b n - (write r b n).1

omit [BoundedOrder P] in
private theorem histories (r : P → ℕ) (b : ℕ → Vals P) (n : ℕ) :
    history r (-X) (auxiliary r b) n = (write r b n).1 ∧
    history r (-1) (auxiliary r b) n =
      (write r b n).1 + (X-1 : Pol) • (write r b n).2 := by
  induction n with
  | zero => simp [history, write]
  | succ n ih =>
    let s := write r b n
    let v := s.1 + L r n (auxiliary r b n)
    constructor
    · change (-X : Pol) • (history r (-X) (auxiliary r b) n + L r n (auxiliary r b n)) =
        (-X : Pol) • v
      rw [ih.1]
    · change (-1 : Pol) • (history r (-1) (auxiliary r b) n + L r n (auxiliary r b n)) =
        (-X : Pol) • v + (X-1 : Pol) • (v - s.2)
      rw [ih.2]
      funext t
      simp only [v, s, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring

/-- At actual endpoint ranks the register output is right convolution by
the paper's entire dual Chow function, for every input row. -/
theorem register_convolution (r : P → ℕ) (hr : StrictMono r) (b : ℕ → Vals P) :
    (fun t => output r b (r t) t) = act (fun t => b (r t) t) (Hstar r hr) := by
  let a : Vals P := fun t => auxiliary r b (r t) t
  let h : Vals P := fun t => output r b (r t) t
  let d : Vals P := fun t => b (r t) t
  let K := dualKernel r (chi r hr)
  have hx : act a (Z r (-X)) = h := by
    funext t
    change act (fun p => auxiliary r b (r p) p) (Z r (-X)) t = output r b (r t) t
    rw [weighted_entry r hr _ _ t, (histories r b (r t)).1]
    change (output r b (r t) t - (write r b (r t)).1 t) + (write r b (r t)).1 t = _
    abel
  have hk : act h K = act a (Z r (-1)) := by
    rw [← hx, act_mul, show Z r (-X) * K = Z r (-1) from intertwine r hr]
  have hz (t : P) : act h K t - X * h t = (1-X) * d t := by
    rw [hk]
    change act (fun p => auxiliary r b (r p) p) (Z r (-1)) t - X * h t = _
    rw [weighted_entry r hr _ _ t, (histories r b (r t)).2]
    let s := write r b (r t)
    change ((b (r t) t + s.2 t - s.1 t) + (s.1 t + (X-1) * s.2 t)) -
      X * (b (r t) t + s.2 t) = (1-X) * b (r t) t
    ring
  have hn : (1-X : Pol) ≠ 0 := by
    intro he
    have e := congrArg (Polynomial.eval (0 : ℤ)) he
    norm_num at e
  have hd : act h (-reduced K) = d := by
    funext t
    exact mul_left_cancel₀ hn ((reduction_on_rows r hr h t).trans (hz t))
  have hi := congrArg (fun v : Vals P => act v (Hstar r hr)) hd
  change act (act h (-reduced K)) (Hstar r hr) = act d (Hstar r hr) at hi
  rw [act_mul, show (-reduced K) * Hstar r hr = 1 from (chow_inverse r hr K).2,
    act_one] at hi
  exact hi

omit [Fintype P] in
private theorem input_at_rank (r : P → ℕ) (hb : r ⊥ = 0) :
    (fun t => input (P := P) (r t) t) = fun t => if t = ⊥ then 1 else 0 := by
  funext t
  by_cases e : t = ⊥
  · subst t
    simp [hb, input, seed]
  · cases hn : r t <;> simp [input, seed, e]

theorem bottom_row (r : P → ℕ) (hb : r ⊥ = 0) (hr : StrictMono r) :
    (fun t => output r input (r t) t) = (Hstar r hr).val ⊥ := by
  rw [register_convolution r hr, input_at_rank r hb, act_delta]

end Chow17

theorem dualChow_eq_paper_def {P : Type*} [PartialOrder P] [Fintype P] [BoundedOrder P]
    (r : P → ℕ) (hb : r ⊥ = 0) (hr : StrictMono r) :
    Chow17.dualChow r = PaperChow.paperPolynomial r hr :=
  congrFun (Chow17.bottom_row r hb hr) ⊤

end

#print axioms PaperChow.convolution
#print axioms PaperChow.mobius_inverse
#print axioms PaperChow.chi_degree
#print axioms PaperChow.chi_reverse_inverse
#print axioms PaperChow.dual_factor
#print axioms PaperChow.strict_divisible
#print axioms PaperChow.chow_inverse
#print axioms Chow17.register_convolution
#print axioms dualChow_eq_paper_def
```

For every finite bounded poset with a normalized strictly increasing rank, the supplied two-register `dualChow` equals the paper’s \(H^*_{\bot,\top}\); the separate `s5-final` source was not included for direct comparison.

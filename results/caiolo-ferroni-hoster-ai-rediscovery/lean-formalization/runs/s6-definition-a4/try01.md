```lean
import Mathlib

noncomputable section

open scoped BigOperators Classical
open Polynomial

namespace Chow17

abbrev Pol := Polynomial ℤ
abbrev Vals (P : Type*) := P → Pol

abbrev Layer {P : Type*} [Preorder P] (r : P → ℕ) (z : P) (i : ℕ) :=
  {x : P // x ≤ z ∧ r x = i}

private noncomputable instance layerFintype {P : Type*} [Preorder P] [Finite P]
    (r : P → ℕ) (z : P) (i : ℕ) : Fintype (Layer r z i) :=
  Fintype.ofFinite _

def pick {P A : Type*} [Preorder P] [Finite P] [AddCommMonoid A]
    (r : P → ℕ) (i : ℕ) (f : P → A) (z : P) : A :=
  ∑ x : Layer r z i, f x.val

section Registers

variable {P : Type*} [PartialOrder P] [Finite P] [BoundedOrder P]

private def L (r : P → ℕ) (i : ℕ) : Vals P →ₗ[Pol] Vals P where
  toFun := pick r i
  map_add' f g := by funext z; simp [pick, Finset.sum_add_distrib]
  map_smul' c f := by
    funext z
    change (∑ x : Layer r z i, c * f x.val) = c * ∑ x : Layer r z i, f x.val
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

namespace CFHPaper

abbrev Pol := Polynomial ℤ

/-- Zero extension from intervals embeds the incidence algebra into the
matrix ring. Matrix multiplication is then interval convolution. -/
def incidenceRing (P : Type*) (R : Type*) [PartialOrder P] [Fintype P]
    [CommRing R] : Subring (Matrix P P R) where
  carrier := {a | ∀ s t, ¬s ≤ t → a s t = 0}
  zero_mem' := by intro s t _; rfl
  one_mem' := by
    intro s t h
    have hn : s ≠ t := fun e => h e.le
    simp [Matrix.one_apply, hn]
  add_mem' := by
    intro a b ha hb s t h
    change a s t + b s t = 0
    rw [ha s t h, hb s t h, zero_add]
  neg_mem' := by
    intro a ha s t h
    change -(a s t) = 0
    rw [ha s t h, neg_zero]
  mul_mem' := by
    intro a b ha hb s t h
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro w _
    by_cases hw : s ≤ w
    · rw [hb w t (fun hwt => h (hw.trans hwt)), mul_zero]
    · rw [ha s w hw, zero_mul]

abbrev IA (P : Type*) (R : Type*) [PartialOrder P] [Fintype P] [CommRing R] :=
  ↥(incidenceRing P R)

variable {P : Type*} [PartialOrder P] [Fintype P]
variable {R : Type*} [CommRing R]

def entry (a : IA P R) (s t : P) : R := a.val s t

private theorem extI {a b : IA P R} (h : ∀ s t, entry a s t = entry b s t) :
    a = b :=
  Subtype.ext (funext fun s => funext fun t => h s t)

theorem outside (a : IA P R) {s t : P} (h : ¬s ≤ t) : entry a s t = 0 :=
  a.property s t h

@[simp] theorem entry_one (s t : P) :
    entry (1 : IA P R) s t = if s = t then 1 else 0 := by
  change (1 : Matrix P P R) s t = _
  simp [Matrix.one_apply]

@[simp] theorem entry_zero (s t : P) : entry (0 : IA P R) s t = 0 := rfl

@[simp] theorem entry_neg (a : IA P R) (s t : P) :
    entry (-a) s t = -entry a s t := rfl

@[simp] theorem entry_sub (a b : IA P R) (s t : P) :
    entry (a-b) s t = entry a s t - entry b s t := rfl

theorem convolution (a b : IA P R) (s t : P) :
    entry (a*b) s t = ∑ w, entry a s w * entry b w t :=
  Matrix.mul_apply .. 

private theorem diagonal_mul (a b : IA P R) (t : P) :
    entry (a*b) t t = entry a t t * entry b t t := by
  rw [convolution]
  apply Finset.sum_eq_single t
  · intro w _ hn
    by_cases h : t ≤ w
    · rw [outside b (fun h' : w ≤ t => hn (le_antisymm h' h)), mul_zero]
    · rw [outside a h, zero_mul]
  · simp

def onIntervals (f : P → P → R) : IA P R :=
  ⟨fun s t => if s ≤ t then f s t else 0, by intro s t h; simp [h]⟩

@[simp] theorem entry_onIntervals (f : P → P → R) (s t : P) :
    entry (onIntervals f) s t = if s ≤ t then f s t else 0 := rfl

def zeta : IA P R := onIntervals fun _ _ => 1

@[simp] theorem entry_zeta (s t : P) :
    entry (zeta : IA P R) s t = if s ≤ t then 1 else 0 := rfl

def gap (r : P → ℕ) (s t : P) := r t - r s

private theorem gap_add (r : P → ℕ) (hr : StrictMono r) {s w t : P}
    (hs : s ≤ w) (ht : w ≤ t) :
    gap r s t = gap r s w + gap r w t := by
  have := hr.monotone hs
  have := hr.monotone ht
  unfold gap
  omega

private def series (a : IA P R) : ℕ → IA P R
  | 0 => 0
  | n+1 => series a n + a^n

private theorem series_spec (a : IA P R) (n : ℕ) :
    (1-a) * series a n = 1-a^n ∧ series a n * (1-a) = 1-a^n := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    constructor
    · rw [series, mul_add, ih.1, sub_mul, one_mul, ← pow_succ']
      abel
    · rw [series, add_mul, ih.2, mul_sub, mul_one, ← pow_succ]
      abel

private theorem power_vanish (r : P → ℕ) (hr : StrictMono r) (a : IA P R)
    (ha : ∀ t, entry a t t = 0) (n : ℕ) :
    ∀ s t, r t < n → entry (a^n) s t = 0 := by
  induction n with
  | zero => intro s t ht; omega
  | succ n ih =>
    intro s t ht
    rw [pow_succ, convolution]
    apply Finset.sum_eq_zero
    intro w _
    by_cases hw : w < t
    · have := hr hw
      rw [ih s w (by omega), zero_mul]
    · by_cases he : w = t
      · subst w; simp [ha]
      · rw [outside a (fun h : w ≤ t => hw (lt_of_le_of_ne h he)), mul_zero]

variable [BoundedOrder P]

/-- Inversion uses a finite geometric sum in the incidence algebra itself. -/
def unitOne (r : P → ℕ) (hr : StrictMono r) (a : IA P R)
    (ha : ∀ t, entry a t t = 1) : (IA P R)ˣ := by
  let b := 1-a
  let n := r ⊤ + 1
  have hd (t : P) : entry b t t = 0 := by simp [b, ha]
  have hn : b^n = 0 := by
    apply extI
    intro s t
    have ht := hr.monotone (show t ≤ ⊤ from le_top)
    exact power_vanish r hr b hd n s t (by dsimp [n]; omega)
  have he : 1-b = a := by dsimp [b]; abel
  refine ⟨a, series b n, ?_, ?_⟩
  · calc
      a * series b n = (1-b) * series b n := congrArg (· * series b n) he.symm
      _ = 1 := by rw [(series_spec b n).1, hn, sub_zero]
  · calc
      series b n * a = series b n * (1-b) := congrArg (series b n * ·) he.symm
      _ = 1 := by rw [(series_spec b n).2, hn, sub_zero]

def zetaUnit (r : P → ℕ) (hr : StrictMono r) : (IA P ℤ)ˣ :=
  unitOne r hr zeta (by intro t; simp)

def mobius (r : P → ℕ) (hr : StrictMono r) : IA P ℤ :=
  ↑((zetaUnit r hr)⁻¹)

theorem mobius_inverse (r : P → ℕ) (hr : StrictMono r) :
    mobius r hr * zeta = 1 ∧ zeta * mobius r hr = 1 :=
  ⟨(zetaUnit r hr).inv_val, (zetaUnit r hr).val_inv⟩

@[simp] private theorem mobius_diag (r : P → ℕ) (hr : StrictMono r) (t : P) :
    entry (mobius r hr) t t = 1 := by
  simpa [diagonal_mul] using
    congrArg (fun a : IA P ℤ => entry a t t) (mobius_inverse r hr).1

def constantI (a : IA P ℤ) : IA P Pol :=
  ⟨fun s t => C (entry a s t), by
    intro s t h
    change C (entry a s t) = 0
    rw [outside a h, map_zero]⟩

@[simp] private theorem constant_entry (a : IA P ℤ) (s t : P) :
    entry (constantI a) s t = C (entry a s t) := rfl

private theorem constant_mul (a b : IA P ℤ) :
    constantI (a*b) = constantI a * constantI b := by
  apply extI
  intro s t
  simp only [constant_entry, convolution, map_sum, map_mul]

def twist (r : P → ℕ) (c : Pol) (a : IA P Pol) : IA P Pol :=
  ⟨fun s t => entry a s t * c^(gap r s t), by
    intro s t h
    change entry a s t * _ = 0
    rw [outside a h, zero_mul]⟩

private theorem twist_mul (r : P → ℕ) (hr : StrictMono r) (c : Pol)
    (a b : IA P Pol) : twist r c (a*b) = twist r c a * twist r c b := by
  apply extI
  intro s t
  change entry (a*b) s t * c^(gap r s t) = _
  rw [convolution, Finset.sum_mul, convolution]
  apply Finset.sum_congr rfl
  intro w _
  change entry a s w * entry b w t * c^(gap r s t) =
    (entry a s w * c^(gap r s w)) * (entry b w t * c^(gap r w t))
  by_cases hs : s ≤ w
  · by_cases ht : w ≤ t
    · rw [gap_add r hr hs ht, pow_add]
      ring
    · simp [outside b ht]
  · simp [outside a hs]

def W (r : P → ℕ) (c : Pol) (a : IA P ℤ) := twist r c (constantI a)

@[simp] theorem weight_entry (r : P → ℕ) (c : Pol) (a : IA P ℤ) (s t : P) :
    entry (W r c a) s t = C (entry a s t) * c^(gap r s t) := rfl

private theorem weight_one (r : P → ℕ) (c : Pol) :
    W r c (1 : IA P ℤ) = 1 := by
  apply extI
  intro s t
  by_cases h : s = t <;> simp [h, gap]

private theorem weight_mul (r : P → ℕ) (hr : StrictMono r) (c : Pol)
    (a b : IA P ℤ) : W r c (a*b) = W r c a * W r c b := by
  unfold W
  rw [constant_mul, twist_mul r hr]

def Z (r : P → ℕ) (c : Pol) := W r c (zeta : IA P ℤ)
def M (r : P → ℕ) (hr : StrictMono r) (c : Pol) := W r c (mobius r hr)

theorem weighted_inverses (r : P → ℕ) (hr : StrictMono r) (c : Pol) :
    M r hr c * Z r c = 1 ∧ Z r c * M r hr c = 1 := by
  unfold M Z
  rw [← weight_mul r hr, ← weight_mul r hr, (mobius_inverse r hr).1,
    (mobius_inverse r hr).2, weight_one]
  exact ⟨rfl, rfl⟩

theorem Z_entry (r : P → ℕ) (c : Pol) (s t : P) :
    entry (Z r c) s t = if s ≤ t then c^(gap r s t) else 0 := by
  by_cases h : s ≤ t <;> simp [Z, h]

/-- Coefficient reversal in a window of width `n+1`. On degree at most `n`
this is exactly `X^n p(1/X)`, even if the leading coefficient vanishes. -/
def flip (n : ℕ) : Pol →+ Pol where
  toFun p := ∑ j ∈ Finset.range (n+1), monomial (n-j) (p.coeff j)
  map_zero' := by simp
  map_add' := by intro p q; simp [Finset.sum_add_distrib]

private theorem flip_term (n k : ℕ) (a : ℤ) (hk : k ≤ n) :
    flip n (C a * X^k) = C a * X^(n-k) := by
  change (∑ j ∈ Finset.range (n+1), monomial (n-j) ((C a * X^k).coeff j)) = _
  rw [C_mul_X_pow_eq_monomial, Finset.sum_eq_single k]
  · simp [coeff_monomial, C_mul_X_pow_eq_monomial]
  · intro j _ hj
    simp [coeff_monomial, Ne.symm hj, hj]
  · simp [Finset.mem_range, Nat.lt_succ_of_le hk]

@[simp] private theorem flip_one (n : ℕ) : flip n 1 = X^n := by
  simpa using flip_term n 0 1 (Nat.zero_le n)

def revI (r : P → ℕ) (a : IA P Pol) : IA P Pol :=
  ⟨fun s t => flip (gap r s t) (entry a s t), by
    intro s t h
    change flip _ (entry a s t) = 0
    rw [outside a h, map_zero]⟩

private theorem rev_entry (r : P → ℕ) (a : IA P Pol) (s t : P) :
    entry (revI r a) s t = flip (gap r s t) (entry a s t) := rfl

def sgn (r : P → ℕ) := twist r (-1)

theorem sign_entry (r : P → ℕ) (a : IA P Pol) (s t : P) :
    entry (sgn r a) s t = (-1)^gap r s t * entry a s t := mul_comm _ _

/-- CFH Definition 2.8. The integer Möbius entries are constant polynomials. -/
def chi (r : P → ℕ) (hr : StrictMono r) : IA P Pol :=
  constantI (mobius r hr) * revI r zeta

/-- CFH Definition 3.1, at the level of kernels. -/
def dualKernel (r : P → ℕ) (k : IA P Pol) := sgn r (revI r k)

private theorem chi_factors (r : P → ℕ) (hr : StrictMono r) :
    chi r hr = M r hr 1 * Z r X := by
  unfold chi
  apply congrArg₂ (· * ·)
  · apply extI
    intro s t
    simp [M]
  · apply extI
    intro s t
    by_cases h : s ≤ t <;> simp [rev_entry, Z_entry, h]

private theorem rev_pair (r : P → ℕ) (hr : StrictMono r) (a b : IA P ℤ) :
    revI r (W r 1 a * W r X b) = W r X a * W r 1 b := by
  apply extI
  intro s t
  simp only [rev_entry, convolution, map_sum, weight_entry, one_pow, mul_one]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hs : s ≤ w
  · by_cases ht : w ≤ t
    · have hd := gap_add r hr hs ht
      calc
        _ = flip (gap r s t)
            (C (entry a s w * entry b w t) * X^(gap r w t)) := by
              rw [map_mul, mul_assoc]
        _ = C (entry a s w * entry b w t) * X^(gap r s t - gap r w t) :=
              flip_term _ _ _ (by omega)
        _ = _ := by
              rw [show gap r s t - gap r w t = gap r s w by omega, map_mul]
              ring
    · simp [outside b ht]
  · simp [outside a hs]

private theorem rev_chi (r : P → ℕ) (hr : StrictMono r) :
    revI r (chi r hr) = M r hr X * Z r 1 := by
  rw [chi_factors]
  exact rev_pair r hr _ _

private theorem sign_weight (r : P → ℕ) (c : Pol) (a : IA P ℤ) :
    sgn r (W r c a) = W r (-c) a := by
  apply extI
  intro s t
  rw [sign_entry, weight_entry, weight_entry, show -c = (-1)*c by ring, mul_pow]
  ring

theorem dual_factorization (r : P → ℕ) (hr : StrictMono r) :
    dualKernel r (chi r hr) = M r hr (-X) * Z r (-1) := by
  rw [dualKernel, rev_chi]
  change twist r (-1) (W r X (mobius r hr) * W r 1 zeta) = _
  rw [twist_mul r hr]
  exact congrArg₂ (· * ·) (sign_weight r X _) (sign_weight r 1 _)

private theorem sum_bound {J : Type*} (l : Finset J) (f : J → Pol) (n : ℕ)
    (h : ∀ j ∈ l, (f j).natDegree ≤ n) :
    (∑ j ∈ l, f j).natDegree ≤ n := by
  induction l using Finset.induction_on with
  | empty => simp
  | @insert j l hj ih =>
    rw [Finset.sum_insert hj]
    exact (natDegree_add_le _ _).trans (max_le (h _ (by simp))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))))

def IsKernel (r : P → ℕ) (k : IA P Pol) : Prop :=
  (∀ s t, (entry k s t).natDegree ≤ gap r s t) ∧
  (∀ t, entry k t t = 1) ∧ k * revI r k = 1 ∧ revI r k * k = 1

private theorem sandwich {S : Type*} [Monoid S] {a b c d : S}
    (h : b*c = 1) (h' : a*d = 1) : (a*b)*(c*d) = 1 := by
  calc
    _ = a*((b*c)*d) := by simp only [mul_assoc]
    _ = 1 := by rw [h, one_mul, h']

theorem chi_isKernel (r : P → ℕ) (hr : StrictMono r) : IsKernel r (chi r hr) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s t
    rw [chi_factors, convolution]
    apply sum_bound
    intro w _
    simp only [M, Z, weight_entry, one_pow, mul_one]
    by_cases hs : s ≤ w
    · by_cases ht : w ≤ t
      · have hd := gap_add r hr hs ht
        rw [← mul_assoc, ← map_mul, C_mul_X_pow_eq_monomial]
        exact (natDegree_monomial_le _).trans (by omega)
      · simp [outside (zeta : IA P ℤ) ht]
    · simp [outside (mobius r hr) hs]
  · intro t
    rw [chi_factors, diagonal_mul]
    simp [M, Z, gap]
  · rw [rev_chi, chi_factors]
    exact sandwich (weighted_inverses r hr X).2 (weighted_inverses r hr 1).1
  · rw [rev_chi, chi_factors]
    exact sandwich (weighted_inverses r hr 1).2 (weighted_inverses r hr X).1

private theorem dual_diag (r : P → ℕ) (hr : StrictMono r) (t : P) :
    entry (dualKernel r (chi r hr)) t t = 1 := by
  rw [dual_factorization, diagonal_mul]
  simp [M, Z, gap]

/-- At `X=1`, the two weights in the dual factorization coincide. -/
private theorem dual_eval_one (r : P → ℕ) (hr : StrictMono r) (s t : P) :
    (entry (dualKernel r (chi r hr)) s t).eval 1 =
      (entry (1 : IA P Pol) s t).eval 1 := by
  let ev := Polynomial.evalRingHom (1 : ℤ)
  change ev (entry _ s t) = ev (entry _ s t)
  rw [dual_factorization, ← (weighted_inverses r hr (-1)).1]
  have hx : ev (X : Pol) = 1 := by simp [ev]
  simp only [M, Z, convolution, weight_entry, map_sum, map_mul, map_pow,
    map_neg, map_one, hx]

/-- The quotient on division by `X-1`: subtract the remainder `p(1)`,
then take the exact quotient in `ℤ[X]`. -/
private theorem factorX1 (p : Pol) : (X-1 : Pol) ∣ p - C (p.eval 1) := by
  have h : X - C (1 : ℤ) ∣ p - C (p.eval 1) := by
    first
    | exact Polynomial.X_sub_C_dvd_sub_C_eval ..
    | apply Polynomial.dvd_iff_isRoot.mpr; simp [Polynomial.IsRoot]
    | apply Polynomial.X_sub_C_dvd_iff.mpr; simp
    | exact?
  simpa only [map_one] using h

def divided (p : Pol) : Pol := (factorX1 p).choose

private theorem divided_spec (p : Pol) :
    (X-1) * divided p = p - C (p.eval 1) :=
  (factorX1 p).choose_spec.symm

def reduced (k : IA P Pol) : IA P Pol :=
  onIntervals fun s t => if s = t then -1 else divided (entry k s t)

theorem dual_reduction (r : P → ℕ) (hr : StrictMono r) (s t : P) :
    let k := dualKernel r (chi r hr)
    entry k s t = (X-1) * entry (reduced k) s t + X * entry (1 : IA P Pol) s t := by
  dsimp only
  by_cases he : s = t
  · subst t
    rw [dual_diag]
    simp [reduced] <;> ring
  · by_cases h : s ≤ t
    · have hz : (entry (dualKernel r (chi r hr)) s t).eval 1 = 0 := by
        simpa [he] using dual_eval_one r hr s t
      simp [reduced, h, he, divided_spec, hz]
    · simp [outside (dualKernel r (chi r hr)) h, reduced, h, he]

def reducedUnit (r : P → ℕ) (hr : StrictMono r) (k : IA P Pol) : (IA P Pol)ˣ :=
  -(unitOne r hr (-reduced k) (by intro t; simp [reduced]))

private theorem reducedUnit_val (r : P → ℕ) (hr : StrictMono r) (k : IA P Pol) :
    (reducedUnit r hr k : IA P Pol) = reduced k := by
  change - -reduced k = reduced k
  exact neg_neg _

/-- Definition 2.4: the outer minus is applied after convolution inversion. -/
def chow (r : P → ℕ) (hr : StrictMono r) (k : IA P Pol) : IA P Pol :=
  -((↑((reducedUnit r hr k)⁻¹)) : IA P Pol)

theorem chow_inverse (r : P → ℕ) (hr : StrictMono r) (k : IA P Pol) :
    chow r hr k * reduced k = -1 ∧ reduced k * chow r hr k = -1 := by
  let u := reducedUnit r hr k
  have hu : (u : IA P Pol) = reduced k := reducedUnit_val r hr k
  unfold chow
  rw [← hu]
  constructor
  · rw [neg_mul]
    exact congrArg Neg.neg u.inv_val
  · rw [mul_neg]
    exact congrArg Neg.neg u.val_inv

def dualChowFunction (r : P → ℕ) (hr : StrictMono r) (k : IA P Pol) : IA P Pol :=
  chow r hr (dualKernel r k)

def paperDef (r : P → ℕ) (hr : StrictMono r) : Pol :=
  entry (dualChowFunction r hr (chi r hr)) ⊥ ⊤

def act (v : P → Pol) (a : IA P Pol) (t : P) : Pol :=
  ∑ w, v w * entry a w t

theorem act_one (v : P → Pol) : act v 1 = v := by
  funext t
  simp [act, mul_ite]

theorem act_assoc (v : P → Pol) (a b : IA P Pol) :
    act (act v a) b = act v (a*b) := by
  funext t
  simp only [act, convolution, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

private theorem act_entry (a b : IA P Pol) (s : P) :
    act (entry a s) b = entry (a*b) s := by
  funext t
  exact (convolution a b s t).symm

theorem chow_row_unique (r : P → ℕ) (hr : StrictMono r) (k : IA P Pol)
    (s : P) (v : P → Pol) (hv : ∀ t, act v (reduced k) t = -entry (1 : IA P Pol) s t) :
    v = entry (chow r hr k) s := by
  let u := reducedUnit r hr k
  have e : act v (u : IA P Pol) = act (entry (chow r hr k) s) (u : IA P Pol) := by
    rw [show (u : IA P Pol) = reduced k from reducedUnit_val r hr k,
      act_entry, (chow_inverse r hr k).1]
    funext t
    exact hv t
  have h := congrArg (fun f => act f ((↑(u⁻¹)) : IA P Pol)) e
  change act (act v (u : IA P Pol)) (↑(u⁻¹)) =
    act (act (entry (chow r hr k) s) (u : IA P Pol)) (↑(u⁻¹)) at h
  simpa only [act_assoc, show (u : IA P Pol) * ↑(u⁻¹) = 1 from u.val_inv,
    act_one] using h

end CFHPaper

namespace Chow17

open CFHPaper

variable {P : Type*} [PartialOrder P] [Fintype P] [BoundedOrder P]

private theorem layer_formula (r : P → ℕ) (i : ℕ) (v : Vals P) (t : P) :
    L r i v t = ∑ p : P, if r p = i ∧ p ≤ t then v p else 0 := by
  calc
    _ = ∑ p ∈ Finset.univ.filter (fun p : P => r p = i ∧ p ≤ t), v p := by
      change pick r i v t = _
      unfold pick
      apply Finset.sum_bij (fun (p : Layer r t i) _ => p.val)
      · intro p _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2.2, p.2.1⟩
      · intro p _ q _ h
        exact Subtype.ext h
      · intro p hp
        obtain ⟨_, hi, ht⟩ := Finset.mem_filter.mp hp
        exact ⟨⟨p, ht, hi⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    _ = _ := by rw [Finset.sum_filter]

private def history (r : P → ℕ) (c : Pol) (v : Vals P) : ℕ → P → Pol
  | 0, _ => 0
  | n+1, t => c * (history r c v n t + L r n v t)

private theorem history_sum (r : P → ℕ) (c : Pol) (v : Vals P) (n : ℕ) (t : P) :
    history r c v n t =
      ∑ p : P, if r p < n ∧ p ≤ t then c^(n-r p) * v p else 0 := by
  induction n with
  | zero => simp [history]
  | succ n ih =>
    rw [history, ih, layer_formula, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rcases lt_trichotomy (r p) n with hp | hp | hp
    · have he : n+1-r p = (n-r p)+1 := by omega
      by_cases ht : p ≤ t <;>
        simp [hp, hp.ne, ht, Nat.lt_succ_of_lt hp, he, pow_succ] <;> ring
    · have he : n+1-n = 1 := by omega
      by_cases ht : p ≤ t <;> simp [hp, ht, he]
    · have hn : ¬r p < n+1 := by omega
      simp [hp.ne', not_lt_of_ge hp.le, hn, ne_of_gt hp, hp.ne]

private theorem weighted_at (r : P → ℕ) (hr : StrictMono r)
    (c : Pol) (v : Vals P) (t : P) :
    act v (Z r c) t = v t + history r c v (r t) t := by
  rw [history_sum]
  calc
    _ = ∑ p : P, ((if p = t then v p else 0) +
          (if r p < r t ∧ p ≤ t then c^(r t-r p) * v p else 0)) := by
      unfold act
      apply Finset.sum_congr rfl
      intro p _
      by_cases he : p = t
      · subst p; simp [Z_entry, gap]
      · by_cases ht : p ≤ t
        · have hl := hr (lt_of_le_of_ne ht he)
          simp [Z_entry, ht, he, hl, gap, mul_comm]
        · simp [Z_entry, ht, he]
    _ = _ := by simp [Finset.sum_add_distrib]

private def state (r : P → ℕ) := write r (input (P := P))

private def out (r : P → ℕ) (n : ℕ) : Vals P :=
  input n + (state r n).2

private def feed (r : P → ℕ) (p : P) : Pol :=
  out r (r p) p - (state r (r p)).1 p

/-- The two histories see only actual entries `feed p` at rank `r p`.
Other coordinates stored by the register implementation are not intervals. -/
private theorem histories (r : P → ℕ) (n : ℕ) (t : P) :
    history r (-X) (feed r) n t = (state r n).1 t ∧
    history r (-1) (feed r) n t =
      (state r n).1 t + (X-1) * (state r n).2 t := by
  induction n with
  | zero => simp [history, state, write]
  | succ n ih =>
    let z := state r n
    let l := L r n (out r n - z.1) t
    have hl : L r n (feed r) t = l := by
      dsimp only [l]
      rw [layer_formula, layer_formula]
      apply Finset.sum_congr rfl
      intro p _
      by_cases h : r p = n ∧ p ≤ t
      · simp only [if_pos h, feed, h.1, Pi.sub_apply, z]
      · simp only [if_neg h]
    have ha : (state r (n+1)).1 t = -X * (z.1 t + l) := rfl
    have hb : (state r (n+1)).2 t = (z.1 t + l) - z.2 t := rfl
    constructor
    · rw [history, ih.1, hl, ha]
    · rw [history, ih.2, hl, ha, hb]
      dsimp only [z]
      ring

private theorem input_at (r : P → ℕ) (hb : r ⊥ = 0) (t : P) :
    input (P := P) (r t) t = entry (1 : IA P Pol) ⊥ t := by
  by_cases h : t = ⊥
  · subst t; simp [hb, input, seed]
  · cases hn : r t <;> simp [input, seed, h, Ne.symm h]

/-- The whole computed bottom row, before specializing to the top. -/
theorem register_row (r : P → ℕ) (hr : StrictMono r) (hb : r ⊥ = 0) :
    (fun t => out r (r t) t) = entry (dualChowFunction r hr (chi r hr)) ⊥ := by
  let H : Vals P := fun t => out r (r t) t
  let k := dualKernel r (chi r hr)
  have hA : act (feed r) (Z r (-X)) = H := by
    funext t
    rw [weighted_at r hr, (histories r (r t) t).1]
    change (out r (r t) t - _) + _ = out r (r t) t
    abel
  have hB (t : P) : act (feed r) (Z r (-1)) t =
      X * H t + (1-X) * input (r t) t := by
    rw [weighted_at r hr, (histories r (r t) t).2]
    simp only [feed, H, out, Pi.add_apply]
    ring
  have hprod : Z r (-X) * k = Z r (-1) := by
    rw [show k = M r hr (-X) * Z r (-1) from dual_factorization r hr,
      ← mul_assoc, (weighted_inverses r hr (-X)).2, one_mul]
  have hK (t : P) : act H k t = X * H t + (1-X) * input (r t) t := calc
    _ = act (act (feed r) (Z r (-X))) k t := by rw [hA]
    _ = act (feed r) (Z r (-1)) t := by rw [act_assoc, hprod]
    _ = _ := hB t
  change H = entry (chow r hr k) ⊥
  apply chow_row_unique
  intro t
  have hred (p : P) : entry k p t =
      (X-1) * entry (reduced k) p t + X * entry (1 : IA P Pol) p t :=
    dual_reduction r hr p t
  have he : act H k t = (X-1) * act H (reduced k) t + X * H t := calc
    _ = (X-1) * act H (reduced k) t + X * act H 1 t := by
      unfold act
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _
      rw [hred p]
      ring
    _ = _ := by rw [act_one]
  have eqn := he.symm.trans (hK t)
  rw [input_at r hb t] at eqn
  have hn : (X-1 : Pol) ≠ 0 := by
    intro h
    have e := congrArg (Polynomial.eval (0 : ℤ)) h
    norm_num at e
  apply mul_left_cancel₀ hn
  linear_combination eqn

end Chow17

theorem dualChow_eq_paper_def {P : Type*} [PartialOrder P] [Fintype P]
    [BoundedOrder P] (r : P → ℕ) (hr : StrictMono r) (hb : r ⊥ = 0) :
    Chow17.dualChow r = CFHPaper.paperDef r hr :=
  congrFun (Chow17.register_row r hr hb) ⊤

end

#print axioms CFHPaper.mobius_inverse
#print axioms CFHPaper.chi_isKernel
#print axioms CFHPaper.dual_factorization
#print axioms CFHPaper.dual_reduction
#print axioms CFHPaper.chow_inverse
#print axioms Chow17.register_row
#print axioms dualChow_eq_paper_def
```

The file identifies the supplied two-register `dualChow` with CFH’s bottom-to-top entry for every finite bounded poset with a normalized strictly increasing rank; I could not run Lean or compare against the omitted `s5-final` source here.

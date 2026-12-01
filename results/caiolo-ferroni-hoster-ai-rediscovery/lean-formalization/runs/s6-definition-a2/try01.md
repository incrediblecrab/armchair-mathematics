```lean
import Mathlib

noncomputable section

open scoped BigOperators Classical
open Polynomial

set_option maxHeartbeats 2000000

namespace PaperChow

abbrev Pol := Polynomial ℤ
local notation "X₀" => (Polynomial.X : Pol)

/-- Matrices supported on comparable pairs. Matrix multiplication restricts
to interval convolution: a nonzero summand must have `s ≤ w ≤ t`. -/
def incidence (P R : Type*) [PartialOrder P] [Fintype P] [CommRing R] :
    Subring (Matrix P P R) where
  carrier := {a | ∀ s t, ¬ s ≤ t → a s t = 0}
  zero_mem' := by intro s t _; rfl
  one_mem' := by
    intro s t h
    have hn : s ≠ t := fun e => h e.le
    change (1 : Matrix P P R) s t = 0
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
    change (∑ w : P, a s w * b w t) = 0
    apply Finset.sum_eq_zero
    intro w _
    by_cases hs : s ≤ w
    · rw [hb w t (fun ht => h (hs.trans ht)), mul_zero]
    · rw [ha s w hs, zero_mul]

abbrev I (P R : Type*) [PartialOrder P] [Fintype P] [CommRing R] :=
  ↥(incidence P R)

variable {P : Type*} [PartialOrder P] [Fintype P]
variable {R S : Type*} [CommRing R] [CommRing S]

def entry (a : I P R) (s t : P) : R := a.val s t

theorem off (a : I P R) {s t : P} (h : ¬ s ≤ t) : entry a s t = 0 :=
  a.property s t h

private theorem extI {a b : I P R} (h : ∀ s t, entry a s t = entry b s t) :
    a = b := by
  apply Subtype.ext
  funext s t
  exact h s t

theorem entry_one (s t : P) :
    entry (1 : I P R) s t = if s = t then 1 else 0 := by
  change (1 : Matrix P P R) s t = _
  simp only [Matrix.one_apply]

theorem entry_mul (a b : I P R) (s t : P) :
    entry (a * b) s t = ∑ w : P, entry a s w * entry b w t := rfl

theorem entry_neg (a : I P R) (s t : P) :
    entry (-a) s t = -entry a s t := rfl

private theorem diag_mul (a b : I P R) (s : P) :
    entry (a * b) s s = entry a s s * entry b s s := by
  rw [entry_mul]
  apply Finset.sum_eq_single s
  · intro w _ hn
    by_cases h : s ≤ w
    · rw [off b (fun h' => hn (le_antisymm h' h)), mul_zero]
    · rw [off a h, zero_mul]
  · simp

def onIntervals (f : P → P → R) : I P R :=
  ⟨fun s t => if s ≤ t then f s t else 0, by
    intro s t h
    exact if_neg h⟩

theorem entry_on (f : P → P → R) (s t : P) :
    entry (onIntervals f) s t = if s ≤ t then f s t else 0 := rfl

def zeta : I P R := onIntervals fun _ _ => 1

private theorem zeta_diag (t : P) : entry (zeta : I P R) t t = 1 := by
  simp [zeta, entry_on]

def act (v : P → R) (a : I P R) (t : P) : R :=
  ∑ p : P, v p * entry a p t

theorem act_assoc (v : P → R) (a b : I P R) :
    act (act v a) b = act v (a * b) := by
  funext t
  simp only [act, entry_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

def tailSum (a : I P R) (v : P → R) (t : P) : R :=
  ∑ p : P, if p < t then v p * entry a p t else 0

theorem act_split (a : I P R) (ha : ∀ t, entry a t t = 1)
    (v : P → R) (t : P) :
    act v a t = v t + tailSum a v t := by
  calc
    _ = ∑ p : P, ((if p = t then v t else 0) +
          (if p < t then v p * entry a p t else 0)) := by
      apply Finset.sum_congr rfl
      intro p _
      by_cases e : p = t
      · subst p; simp [ha]
      · by_cases h : p < t
        · simp [h, e]
        · have hn : ¬ p ≤ t := fun hp => h (lt_of_le_of_ne hp e)
          simp [e, h, off a hn]
    _ = _ := by simp [Finset.sum_add_distrib, tailSum]

private def solve (r : P → ℕ) (hr : StrictMono r) (a : I P R)
    (b : P → R) (t : P) : R :=
  b t - ∑ p : P, if _h : p < t then solve r hr a b p * entry a p t else 0
termination_by r t
decreasing_by apply hr; assumption

private theorem solve_step (r : P → ℕ) (hr : StrictMono r) (a : I P R)
    (b : P → R) (t : P) :
    solve r hr a b t = b t - tailSum a (solve r hr a b) t := by
  conv_lhs => rw [solve]
  all_goals first | rfl | simp [tailSum]

private theorem solve_supported (r : P → ℕ) (hr : StrictMono r) (a : I P R)
    (s : P) (b : P → R) (hb : ∀ t, ¬ s ≤ t → b t = 0) :
    ∀ t, ¬ s ≤ t → solve r hr a b t = 0 := by
  suffices H : ∀ n t, r t = n → ¬ s ≤ t → solve r hr a b t = 0 from
    fun t => H _ t rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t ht hst
    have hz : tailSum a (solve r hr a b) t = 0 := by
      apply Finset.sum_eq_zero
      intro p _
      by_cases hp : p < t
      · have e := ih (r p) ((hr hp).trans_eq ht) p rfl
          (fun hsp => hst (hsp.trans hp.le))
        simp [hp, e]
      · simp [hp]
    rw [solve_step, hb t hst, hz, sub_self]

/-- Inversion on the unit-diagonal part of the incidence algebra. The
recursion is on the rank of the upper endpoint, separately for each row. -/
def invOne (r : P → ℕ) (hr : StrictMono r) (a : I P R) : I P R :=
  ⟨fun s t => solve r hr a (entry (1 : I P R) s) t,
   fun s => solve_supported r hr a s _ (fun _ hn => off (1 : I P R) hn)⟩

theorem act_injective (r : P → ℕ) (hr : StrictMono r) (a : I P R)
    (ha : ∀ t, entry a t t = 1) : Function.Injective (fun v => act v a) := by
  intro v w he
  suffices H : ∀ n t, r t = n → v t = w t from funext fun t => H _ t rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t ht
    have hs : tailSum a v t = tailSum a w t := by
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : p < t
      · simp [hp, ih (r p) ((hr hp).trans_eq ht) p rfl]
      · simp [hp]
    have e := congrFun he t
    change act v a t = act w a t at e
    rw [act_split a ha v, act_split a ha w, hs] at e
    exact add_right_cancel e

theorem invOne_mul (r : P → ℕ) (hr : StrictMono r) (a : I P R)
    (ha : ∀ t, entry a t t = 1) : invOne r hr a * a = 1 := by
  apply extI
  intro s t
  change act (solve r hr a (entry (1 : I P R) s)) a t = _
  rw [act_split a ha, solve_step]
  exact sub_add_cancel _ _

theorem mul_invOne (r : P → ℕ) (hr : StrictMono r) (a : I P R)
    (ha : ∀ t, entry a t t = 1) : a * invOne r hr a = 1 := by
  have h : (a * invOne r hr a) * a = (1 : I P R) * a := by
    rw [mul_assoc, invOne_mul r hr a ha, mul_one, one_mul]
  apply extI
  intro s t
  have e : act (entry (a * invOne r hr a) s) a = act (entry (1 : I P R) s) a :=
    congrArg (fun m : I P R => entry m s) h
  exact congrFun (act_injective r hr a ha e) t

def muZ (r : P → ℕ) (hr : StrictMono r) : I P ℤ := invOne r hr zeta

theorem mobius_inverse (r : P → ℕ) (hr : StrictMono r) :
    muZ r hr * zeta = 1 ∧ zeta * muZ r hr = 1 :=
  ⟨invOne_mul r hr _ zeta_diag, mul_invOne r hr _ zeta_diag⟩

private theorem mu_diag (r : P → ℕ) (hr : StrictMono r) (t : P) :
    entry (muZ r hr) t t = 1 := by
  have h := congrArg (fun m : I P ℤ => entry m t t) (mobius_inverse r hr).1
  simpa only [diag_mul, zeta_diag, mul_one, entry_one, if_pos rfl] using h

/-- Change coefficients, and weight the interval by `c` to its rank. -/
def wt (φ : R →+* S) (r : P → ℕ) (c : S) (a : I P R) : I P S :=
  ⟨fun s t => φ (entry a s t) * c ^ (r t - r s), by
    intro s t h
    change φ (entry a s t) * _ = 0
    rw [off a h, map_zero, zero_mul]⟩

private theorem entry_wt (φ : R →+* S) (r : P → ℕ) (c : S) (a : I P R) (s t : P) :
    entry (wt φ r c a) s t = φ (entry a s t) * c ^ (r t - r s) := rfl

private theorem wt_one (φ : R →+* S) (r : P → ℕ) (c : S) :
    wt φ r c (1 : I P R) = 1 := by
  apply extI
  intro s t
  by_cases e : s = t <;> simp [entry_wt, entry_one, e]

private theorem wt_mul (φ : R →+* S) (r : P → ℕ) (hr : StrictMono r)
    (c : S) (a b : I P R) : wt φ r c (a * b) = wt φ r c a * wt φ r c b := by
  apply extI
  intro s t
  simp only [entry_mul, entry_wt, map_sum, map_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hs : s ≤ w
  · by_cases ht : w ≤ t
    · have h₁ := hr.monotone hs
      have h₂ := hr.monotone ht
      rw [show r t - r s = (r w - r s) + (r t - r w) by omega, pow_add]
      ring
    · simp [off b ht]
  · simp [off a hs]

def W (r : P → ℕ) (c : Pol) : I P Pol := wt C r c (zeta : I P ℤ)

def mobius (r : P → ℕ) (hr : StrictMono r) : I P Pol := wt C r 1 (muZ r hr)

private theorem weighted_inverse (r : P → ℕ) (hr : StrictMono r) (c : Pol) :
    wt C r c (muZ r hr) * W r c = 1 ∧ W r c * wt C r c (muZ r hr) = 1 := by
  obtain ⟨h₁, h₂⟩ := mobius_inverse r hr
  constructor <;> simp only [W, ← wt_mul C r hr, h₁, h₂, wt_one]

/-- Coefficient reversal about the *interval rank*, not the actual degree
of the polynomial. On polynomials of degree at most `d`, this is
`X^d p(1/X)`. -/
def revAt (d : ℕ) : Pol →+ Pol where
  toFun p := ∑ i ∈ Finset.range (d + 1), monomial (d - i) (p.coeff i)
  map_zero' := by simp
  map_add' := by intro p q; simp [Finset.sum_add_distrib]

private theorem rev_term (d k : ℕ) (hk : k ≤ d) (a : ℤ) :
    revAt d (C a * X₀ ^ k) = C a * X₀ ^ (d - k) := by
  simp only [C_mul_X_pow_eq_monomial]
  change (∑ i ∈ Finset.range (d + 1),
    monomial (d - i) ((monomial k a).coeff i)) = _
  rw [Finset.sum_eq_single k]
  · simp [coeff_monomial]
  · intro i _ hn
    simp [coeff_monomial, hn, Ne.symm hn]
  · intro h
    exact (h (Finset.mem_range.mpr (by omega))).elim

def rev (r : P → ℕ) (a : I P Pol) : I P Pol :=
  ⟨fun s t => revAt (r t - r s) (entry a s t), by
    intro s t h
    change revAt _ (entry a s t) = 0
    rw [off a h, map_zero]⟩

private theorem entry_rev (r : P → ℕ) (a : I P Pol) (s t : P) :
    entry (rev r a) s t = revAt (r t - r s) (entry a s t) := rfl

def sgn (r : P → ℕ) (a : I P Pol) : I P Pol := wt (RingHom.id Pol) r (-1) a

def dualKernel (r : P → ℕ) (k : I P Pol) : I P Pol := sgn r (rev r k)

/-- CFH Definition 2.8. -/
def chi (r : P → ℕ) (hr : StrictMono r) : I P Pol := mobius r hr * rev r zeta

private theorem rev_zeta (r : P → ℕ) : rev r zeta = W r X₀ := by
  apply extI
  intro s t
  by_cases h : s ≤ t
  · simpa [entry_rev, W, entry_wt, zeta, entry_on, h] using
      (show revAt (r t - r s) (1 : Pol) = X₀ ^ (r t - r s) by
        simpa using rev_term (r t - r s) 0 (Nat.zero_le _) 1)
  · exact (off _ h).trans (off _ h).symm

private theorem rev_mixed (r : P → ℕ) (hr : StrictMono r) (a b : I P ℤ) :
    rev r (wt C r (1 : Pol) a * wt C r X₀ b) =
      wt C r X₀ a * wt C r (1 : Pol) b := by
  apply extI
  intro s t
  simp only [entry_rev, entry_mul, map_sum, entry_wt, one_pow, mul_one]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hs : s ≤ w
  · by_cases ht : w ≤ t
    · have h₁ := hr.monotone hs
      have h₂ := hr.monotone ht
      calc
        _ = revAt (r t - r s)
              (C (entry a s w * entry b w t) * X₀ ^ (r t - r w)) := by
          apply congrArg (revAt _)
          rw [map_mul, mul_assoc]
        _ = _ := by
          rw [rev_term _ _ (by omega), map_mul,
            show r t - r s - (r t - r w) = r w - r s by omega]
          ring
    · simp [off b ht]
  · simp [off a hs]

private theorem rev_chi (r : P → ℕ) (hr : StrictMono r) :
    rev r (chi r hr) = wt C r X₀ (muZ r hr) * W r 1 := by
  rw [chi, rev_zeta]
  exact rev_mixed r hr _ _

private theorem sgn_wt (r : P → ℕ) (c : Pol) (a : I P ℤ) :
    sgn r (wt C r c a) = wt C r (-c) a := by
  apply extI
  intro s t
  simp only [sgn, entry_wt, RingHom.id_apply]
  rw [show -c = c * (-1) by ring, mul_pow, mul_assoc]

theorem dual_factor (r : P → ℕ) (hr : StrictMono r) :
    dualKernel r (chi r hr) = wt C r (-X₀) (muZ r hr) * W r (-1) := by
  rw [dualKernel, rev_chi]
  change wt (RingHom.id Pol) r (-1) (_ * _) = _
  rw [wt_mul _ r hr]
  exact congrArg₂ (· * ·) (sgn_wt r X₀ _) (sgn_wt r 1 _)

private theorem sandwich {T : Type*} [Monoid T] {a b c d : T}
    (h : b * c = 1) (k : a * d = 1) : (a * b) * (c * d) = 1 := by
  calc
    _ = (a * (b * c)) * d := by simp only [mul_assoc]
    _ = 1 := by rw [h, mul_one, k]

theorem chi_inverse_is_rev (r : P → ℕ) (hr : StrictMono r) :
    chi r hr * rev r (chi r hr) = 1 ∧ rev r (chi r hr) * chi r hr = 1 := by
  rw [rev_chi, chi, rev_zeta]
  exact ⟨sandwich (weighted_inverse r hr X₀).2 (weighted_inverse r hr 1).1,
    sandwich (weighted_inverse r hr 1).2 (weighted_inverse r hr X₀).1⟩

private def coefficient (i : ℕ) : Pol →+ ℤ where
  toFun p := p.coeff i
  map_zero' := by simp
  map_add' := by simp

theorem chi_rank_bound (r : P → ℕ) (hr : StrictMono r) (s t : P) :
    (entry (chi r hr) s t).natDegree ≤ r t - r s := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  change coefficient n (entry (chi r hr) s t) = 0
  rw [chi, rev_zeta, entry_mul, map_sum]
  apply Finset.sum_eq_zero
  intro w _
  change (entry (mobius r hr) s w * entry (W r X₀) w t).coeff n = 0
  by_cases hs : s ≤ w
  · have hsw := hr.monotone hs
    have ne : r t - r w ≠ n := by omega
    simp only [mobius, W, entry_wt, one_pow, mul_one, ← mul_assoc, ← map_mul,
      C_mul_X_pow_eq_monomial, coeff_monomial, if_neg ne, if_neg (Ne.symm ne)]
  · simp [off (mobius r hr) hs]

theorem chi_diagonal (r : P → ℕ) (hr : StrictMono r) (t : P) :
    entry (chi r hr) t t = 1 := by
  rw [chi, rev_zeta, diag_mul]
  simp [W, mobius, entry_wt, mu_diag, zeta_diag]

/-- Division on the image of multiplication by `X - 1`. The factorization
below proves that every strict entry to which we apply it is in that image. -/
def divideXm1 : Pol → Pol := Function.invFun (fun q : Pol => (X₀ - 1) * q)

private theorem divide_exact (q : Pol) : divideXm1 ((X₀ - 1) * q) = q := by
  have hn : X₀ - 1 ≠ 0 := by
    intro h
    have e := congrArg (fun p : Pol => p.eval 0) h
    norm_num at e
  exact Function.leftInverse_invFun
    (show Function.Injective (fun p : Pol => (X₀ - 1) * p) from
      fun _ _ h => mul_left_cancel₀ hn h) q

def reduced (k : I P Pol) : I P Pol :=
  onIntervals fun s t => if s = t then -1 else divideXm1 (entry k s t)

theorem neg_reduced_diag (k : I P Pol) (t : P) : entry (-reduced k) t t = 1 := by
  simp [entry_neg, reduced, entry_on]

/-- Definition 2.4: inverting `-bar k` is negative inversion of `bar k`. -/
def chow (r : P → ℕ) (hr : StrictMono r) (k : I P Pol) : I P Pol :=
  invOne r hr (-reduced k)

theorem chow_inverse (r : P → ℕ) (hr : StrictMono r) (k : I P Pol) :
    chow r hr k * reduced k = -1 ∧ reduced k * chow r hr k = -1 := by
  have h := invOne_mul r hr (-reduced k) (neg_reduced_diag k)
  have h' := mul_invOne r hr (-reduced k) (neg_reduced_diag k)
  change chow r hr k * (-reduced k) = 1 at h
  change (-reduced k) * chow r hr k = 1 at h'
  exact ⟨by simpa using congrArg Neg.neg h, by simpa using congrArg Neg.neg h'⟩

/-- Definition 3.1, first as an incidence function, then at the endpoints. -/
def dualChowFunction (r : P → ℕ) (hr : StrictMono r) (k : I P Pol) : I P Pol :=
  chow r hr (dualKernel r k)

def paperDualChow [BoundedOrder P] (r : P → ℕ) (hr : StrictMono r) : Pol :=
  entry (dualChowFunction r hr (chi r hr)) ⊥ ⊤

def byGap (r : P → ℕ) (w : ℕ → Pol) : I P Pol :=
  onIntervals fun s t => w (r t - r s)

theorem W_byGap (r : P → ℕ) (c : Pol) : W r c = byGap r (fun d => c ^ d) := by
  apply extI
  intro s t
  by_cases h : s ≤ t <;> simp [W, entry_wt, byGap, zeta, entry_on, h]

/-- `(-1)^d (1 + X + ... + X^d)`. -/
def geom : ℕ → Pol
  | 0 => 1
  | d + 1 => (-X₀) ^ (d + 1) - geom d

private theorem geom_reduce (d : ℕ) :
    (1 - X₀) * geom d = (-1 : Pol)^d - X₀ * (-X₀)^d := by
  induction d with
  | zero => simp [geom]
  | succ d ih =>
    change (1 - X₀) * ((-X₀)^(d+1) - geom d) = _
    rw [mul_sub, ih]
    simp only [pow_succ]
    ring

private theorem gap_reduce (r : P → ℕ) (s t : P) :
    (1 - X₀) * entry (byGap r geom) s t =
      entry (W r (-1)) s t - X₀ * entry (W r (-X₀)) s t := by
  by_cases h : s ≤ t <;> simp [W_byGap, byGap, entry_on, h, geom_reduce]

private def candidate (r : P → ℕ) (hr : StrictMono r) : I P Pol :=
  wt C r (-X₀) (muZ r hr) * byGap r geom

private theorem scaled_candidate (r : P → ℕ) (hr : StrictMono r) (s t : P) :
    (1 - X₀) * entry (candidate r hr) s t =
      entry (dualKernel r (chi r hr)) s t - X₀ * entry (1 : I P Pol) s t := by
  rw [dual_factor, ← (weighted_inverse r hr (-X₀)).1]
  simp only [candidate, entry_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro w _
  linear_combination (entry (wt C r (-X₀) (muZ r hr)) s w) * (gap_reduce r w t)

theorem strict_reduction_exact (r : P → ℕ) (hr : StrictMono r) {s t : P} (h : s < t) :
    entry (dualKernel r (chi r hr)) s t =
      (X₀ - 1) * (-entry (candidate r hr) s t) := by
  have e := scaled_candidate r hr s t
  simp only [entry_one, if_neg h.ne, mul_zero, sub_zero] at e
  linear_combination -e

private theorem neg_reduced_eq (r : P → ℕ) (hr : StrictMono r) :
    -reduced (dualKernel r (chi r hr)) = candidate r hr := by
  apply extI
  intro s t
  by_cases h : s ≤ t
  · rcases lt_or_eq_of_le h with hl | rfl
    · simp only [entry_neg, reduced, entry_on, if_pos h, if_neg hl.ne,
        strict_reduction_exact r hr hl, divide_exact, neg_neg]
    · rw [neg_reduced_diag]
      simp [candidate, diag_mul, entry_wt, mu_diag, byGap, entry_on, geom]
  · exact (off _ h).trans (off _ h).symm

theorem weighted_reduction (r : P → ℕ) (hr : StrictMono r) :
    W r (-X₀) * (-reduced (dualKernel r (chi r hr))) = byGap r geom := by
  rw [neg_reduced_eq, candidate, ← mul_assoc, (weighted_inverse r hr (-X₀)).2, one_mul]

end PaperChow

namespace Chow17

/- The two-register definition from the supplied end-to-end file. In
particular, `dualChow` does not refer to any incidence-algebra definitions. -/

abbrev Layer {P : Type*} [Preorder P] (r : P → ℕ) (z : P) (i : ℕ) :=
  {p : P // p ≤ z ∧ r p = i}

private noncomputable instance layerFintype {P : Type*} [Preorder P] [Finite P]
    (r : P → ℕ) (z : P) (i : ℕ) : Fintype (Layer r z i) :=
  Fintype.ofFinite _

def pick {P A : Type*} [Preorder P] [Finite P] [AddCommMonoid A]
    (r : P → ℕ) (i : ℕ) (f : P → A) (z : P) : A :=
  ∑ p : Layer r z i, f p.val

abbrev Pol := Polynomial ℤ
abbrev Vals (P : Type*) := P → Pol
local notation "X₀" => (Polynomial.X : Pol)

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
  ((-X₀) • v, v - s.2)

private def write (r : P → ℕ) (b : ℕ → Vals P) : ℕ → Vals P × Vals P
  | 0 => (0, 0)
  | i + 1 =>
    let s := write r b i
    advance r i s (b i + s.2)

def dualChow (r : P → ℕ) : Pol :=
  input (P := P) (r ⊤) ⊤ + (write r (input (P := P)) (r ⊤)).2 ⊤

end Registers

open PaperChow

variable {P : Type*} [PartialOrder P] [Fintype P] [BoundedOrder P]

private theorem pick_sum (r : P → ℕ) (n : ℕ) (f : P → Pol) (t : P) :
    pick r n f t = ∑ p : P, if p ≤ t ∧ r p = n then f p else 0 := by
  calc
    _ = ∑ p ∈ Finset.univ.filter (fun p : P => p ≤ t ∧ r p = n), f p := by
      unfold pick
      apply Finset.sum_bij (fun (p : Layer r t n) _ => p.val)
      · intro p _; simp [p.property]
      · intro a _ b _ hab; exact Subtype.ext hab
      · intro p hp
        exact ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩
      · intros; rfl
    _ = _ := by rw [Finset.sum_filter]

private def past (r : P → ℕ) (w : ℕ → Pol) (f : P → Pol) (n : ℕ) (t : P) : Pol :=
  ∑ p : P, if p ≤ t ∧ r p < n then f p * w (n - r p) else 0

private theorem act_gap (r : P → ℕ) (hr : StrictMono r)
    (w : ℕ → Pol) (hw : w 0 = 1) (f : P → Pol) (t : P) :
    act f (byGap r w) t = f t + past r w f (r t) t := by
  rw [act_split _ (fun j => by simp [byGap, entry_on, hw])]
  apply congrArg (fun q : Pol => f t + q)
  unfold tailSum past
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : p < t
  · simp [h, h.le, hr h, byGap, entry_on]
  · by_cases hle : p ≤ t
    · have e := (lt_or_eq_of_le hle).resolve_left h
      subst p
      simp
    · simp [h, hle]

private def D (d : ℕ) : Pol := (-X₀)^d

private theorem past_steps (r : P → ℕ) (f : P → Pol) (n : ℕ) (t : P) :
    past r D f (n+1) t = -X₀ * (past r D f n t + pick r n f t) ∧
    past r geom f (n+1) t =
      past r D f (n+1) t - (past r geom f n t + pick r n f t) := by
  constructor <;> rw [pick_sum] <;>
    simp only [past, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib] <;>
    apply Finset.sum_congr rfl <;> intro p _
  all_goals
    by_cases hp : p ≤ t
    · rcases lt_trichotomy (r p) n with h | h | h
      · have h' : r p < n+1 := by omega
        have e : n+1-r p = (n-r p)+1 := by omega
        simp [hp, h, h', h.ne, e, D, geom, pow_succ] <;> ring
      · simp [hp, h, show n+1-n = 1 by omega, D, geom] <;> ring
      · simp [hp, h.ne', show ¬r p < n by omega, show ¬r p < n+1 by omega]
    · simp [hp]

private def Hrow (r : P → ℕ) (t : P) : Pol :=
  input (r t) t + (write r input (r t)).2 t

private def Frow (r : P → ℕ) (t : P) : Pol :=
  Hrow r t - (write r input (r t)).1 t

private theorem read_layer (r : P → ℕ) (n : ℕ) (t : P) :
    L r n (input n + (write r input n).2 - (write r input n).1) t =
      pick r n (Frow r) t := by
  apply Finset.sum_congr rfl
  intro p _
  simp only [Frow, Hrow, p.property.2, Pi.sub_apply, Pi.add_apply]

/-- At time `n` the first register is the strict `(-X)^d` convolution.
The difference of registers is the strict signed geometric convolution. -/
private theorem histories (r : P → ℕ) (n : ℕ) (t : P) :
    (write r input n).1 t = past r D (Frow r) n t ∧
    (write r input n).1 t - (write r input n).2 t = past r geom (Frow r) n t := by
  induction n with
  | zero => simp [write, past]
  | succ n ih =>
    let s := write r input n
    let l := L r n (input n + s.2 - s.1) t
    have hl : l = pick r n (Frow r) t := read_layer r n t
    obtain ⟨hd, hg⟩ := past_steps r (Frow r) n t
    change s.1 t = _ ∧ s.1 t - s.2 t = _ at ih
    change -X₀ * (s.1 t + l) = _ ∧
      -X₀ * (s.1 t + l) - (s.1 t + l - s.2 t) = _
    constructor
    · rw [hl, hd, ← ih.1]
    · rw [hl, hg, hd, ← ih.1, ← ih.2]
      ring

theorem register_bottom_row (r : P → ℕ) (hb : r ⊥ = 0) (hr : StrictMono r) :
    Hrow r = entry (dualChowFunction r hr (chi r hr)) ⊥ := by
  let k := dualKernel r (chi r hr)
  have hZ : act (Frow r) (W r (-X₀)) = Hrow r := by
    funext t
    rw [W_byGap, act_gap r hr _ (pow_zero _)]
    change Frow r t + past r D (Frow r) (r t) t = _
    rw [← (histories r (r t) t).1]
    exact sub_add_cancel _ _
  have hG : act (Frow r) (byGap r geom) = entry (1 : I P Pol) ⊥ := by
    funext t
    rw [act_gap r hr geom rfl, ← (histories r (r t) t).2]
    calc
      _ = input (r t) t := by unfold Frow Hrow; ring
      _ = _ := by
        by_cases e : t = ⊥
        · subst t; simp [hb, input, seed, entry_one]
        · cases h : r t <;> simp [input, seed, e, Ne.symm e, entry_one]
  have hsolve : act (Hrow r) (-reduced k) = entry (1 : I P Pol) ⊥ := by
    rw [← hZ, act_assoc]
    change act (Frow r) (W r (-X₀) * (-reduced (dualKernel r (chi r hr)))) = _
    rw [weighted_reduction]
    exact hG
  have hpaper : act (entry (chow r hr k) ⊥) (-reduced k) = entry (1 : I P Pol) ⊥ :=
    congrArg (fun a : I P Pol => entry a ⊥)
      (invOne_mul r hr (-reduced k) (neg_reduced_diag k))
  exact act_injective r hr (-reduced k) (neg_reduced_diag k) (hsolve.trans hpaper.symm)

end Chow17

theorem dualChow_eq_paper_def {P : Type*} [PartialOrder P] [Fintype P] [BoundedOrder P]
    (r : P → ℕ) (hb : r ⊥ = 0) (hr : StrictMono r) :
    Chow17.dualChow r = PaperChow.paperDualChow r hr :=
  congrFun (Chow17.register_bottom_row r hb hr) ⊤

end

#print axioms PaperChow.mobius_inverse
#print axioms PaperChow.chi_rank_bound
#print axioms PaperChow.chi_diagonal
#print axioms PaperChow.chi_inverse_is_rev
#print axioms PaperChow.dual_factor
#print axioms PaperChow.strict_reduction_exact
#print axioms PaperChow.chow_inverse
#print axioms PaperChow.weighted_reduction
#print axioms Chow17.register_bottom_row
#print axioms dualChow_eq_paper_def
```

The file identifies the supplied two-register `dualChow` with CFH’s bottom-to-top entry for any finite bounded poset with a normalized strictly increasing rank; compilation and the match to the unprovided s5-final source remain unverified.

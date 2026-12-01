```lean
import Mathlib

noncomputable section

open scoped BigOperators Classical
open Polynomial

namespace Q17

abbrev Poly := Polynomial ℤ
abbrev Vals (P : Type*) := P → Poly

abbrev Layer {P : Type*} [Preorder P] (r : P → ℕ) (t : P) (i : ℕ) :=
  {p : P // p ≤ t ∧ r p = i}

variable {P : Type*} [PartialOrder P] [Fintype P]

def pick (r : P → ℕ) (i : ℕ) : Vals P →ₗ[Poly] Vals P where
  toFun f t := ∑ y : Layer r t i, f y.val
  map_add' f g := by funext t; simp [Finset.sum_add_distrib]
  map_smul' a f := by funext t; simp [Finset.mul_sum, smul_eq_mul, Pi.smul_apply]

variable [BoundedOrder P]

def seed : ℕ → Vals P
  | 0 => fun t => if t = ⊥ then 1 else 0
  | _ + 1 => 0

/-- The two-register computation, independent of the incidence algebra below. -/
def writeState (r : P → ℕ) : ℕ → Vals P × Vals P
  | 0 => (0, 0)
  | n + 1 =>
    let z := writeState r n
    let a := z.1 + pick r n (seed n + z.2 - z.1)
    ((-X : Poly) • a, a - z.2)

def dualChow (r : P → ℕ) : Poly :=
  seed (P := P) (r ⊤) ⊤ + (writeState r (r ⊤)).2 ⊤

end Q17

namespace PaperChow

abbrev Pol := Polynomial ℤ

/-- Interval functions, extended by zero to all pairs. Matrix multiplication
is convolution because only intermediate vertices in the interval contribute. -/
def incidenceRing (P R : Type*) [PartialOrder P] [Fintype P] [CommRing R] :
    Subring (Matrix P P R) where
  carrier := {A | ∀ s t, ¬ s ≤ t → A s t = 0}
  zero_mem' := by intro s t _; rfl
  one_mem' := by
    intro s t h
    have hn : s ≠ t := fun e => h e.le
    simp [hn]
  add_mem' := by
    intro A B hA hB s t h
    change A s t + B s t = 0
    rw [hA s t h, hB s t h, add_zero]
  neg_mem' := by
    intro A hA s t h
    change -A s t = 0
    rw [hA s t h, neg_zero]
  mul_mem' := by
    intro A B hA hB s t h
    change (∑ w, A s w * B w t) = 0
    apply Finset.sum_eq_zero
    intro w _
    by_cases hs : s ≤ w
    · simp [hB w t (fun ht => h (hs.trans ht))]
    · simp [hA s w hs]

abbrev IA (P R : Type*) [PartialOrder P] [Fintype P] [CommRing R] :=
  ↥(incidenceRing P R)

variable {P R S : Type*} [PartialOrder P] [Fintype P] [CommRing R] [CommRing S]

def en (A : IA P R) (s t : P) : R := A.val s t

theorem off (A : IA P R) {s t : P} (h : ¬ s ≤ t) : en A s t = 0 :=
  A.property s t h

private theorem iext {A B : IA P R} (h : ∀ s t, en A s t = en B s t) : A = B :=
  Subtype.ext (funext fun s => funext (h s))

theorem convolution (A B : IA P R) (s t : P) :
    en (A * B) s t = ∑ w, en A s w * en B w t := rfl

theorem delta_entry (s t : P) :
    en (1 : IA P R) s t = if s = t then 1 else 0 := by
  change (1 : Matrix P P R) s t = _
  rw [Matrix.one_apply]

private theorem neg_entry (A : IA P R) (s t : P) : en (-A) s t = -en A s t := rfl

private theorem diag_mul (A B : IA P R) (s : P) :
    en (A * B) s s = en A s s * en B s s := by
  rw [convolution]
  apply Finset.sum_eq_single s
  · intro w _ hw
    by_cases h : s ≤ w
    · simp [off B (show ¬ w ≤ s from fun h' => hw (le_antisymm h' h))]
    · simp [off A h]
  · simp

def onIntervals (f : P → P → R) : IA P R :=
  ⟨fun s t => if s ≤ t then f s t else 0, by
    intro s t h
    simp [h]⟩

private theorem on_entry (f : P → P → R) (s t : P) :
    en (onIntervals f) s t = if s ≤ t then f s t else 0 := rfl

def zeta (P R : Type*) [PartialOrder P] [Fintype P] [CommRing R] : IA P R :=
  onIntervals fun _ _ => 1

private theorem zdiag (s : P) : en (zeta P R) s s = 1 := by
  simp [zeta, on_entry]

def act (v : P → R) (A : IA P R) (t : P) : R :=
  ∑ w, v w * en A w t

private theorem act_assoc (v : P → R) (A B : IA P R) :
    act (act v A) B = act v (A * B) := by
  funext t
  simp only [act, convolution, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private theorem act_one (v : P → R) : act v (1 : IA P R) = v := by
  funext t
  simp [act, delta_entry, mul_ite]

private def tailSum (v : P → R) (A : IA P R) (t : P) : R :=
  ∑ w : P, if w < t then v w * en A w t else 0

private theorem act_split (v : P → R) (A : IA P R)
    (hd : ∀ t, en A t t = 1) (t : P) :
    act v A t = v t + tailSum v A t := by
  calc
    _ = ∑ w : P, ((if w = t then v t else 0) +
          (if w < t then v w * en A w t else 0)) := by
      apply Finset.sum_congr rfl
      intro w _
      by_cases he : w = t
      · subst w; simp [hd]
      · by_cases hl : w ≤ t
        · simp [he, lt_of_le_of_ne hl he]
        · simp [he, show ¬ w < t from fun h => hl h.le, off A hl]
    _ = _ := by simp [Finset.sum_add_distrib, tailSum]

/-- Solve one row of a unit-diagonal convolution equation by increasing rank. -/
private def back (r : P → ℕ) (hr : StrictMono r) (A : IA P R)
    (b : P → R) (t : P) : R :=
  b t - ∑ w : P, if _h : w < t then back r hr A b w * en A w t else 0
termination_by r t
decreasing_by apply hr; assumption

private theorem back_eq (r : P → ℕ) (hr : StrictMono r) (A : IA P R)
    (b : P → R) (t : P) :
    back r hr A b t = b t - tailSum (back r hr A b) A t := by
  conv_lhs => rw [back]
  all_goals
    unfold tailSum
    apply congrArg (fun x : R => b t - x)
    apply Finset.sum_congr rfl
    intro w _
    by_cases h : w < t <;> simp [h]

private theorem back_off (r : P → ℕ) (hr : StrictMono r) (A : IA P R)
    (s t : P) (hn : ¬ s ≤ t) : back r hr A (en 1 s) t = 0 := by
  have hz : tailSum (back r hr A (en 1 s)) A t = 0 := by
    apply Finset.sum_eq_zero
    intro w _
    by_cases h : w < t
    · have e := back_off r hr A s w (fun hsw => hn (hsw.trans h.le))
      simp [h, e]
    · simp [h]
  rw [back_eq, hz, sub_zero, delta_entry, if_neg (show s ≠ t from fun e => hn e.le)]
termination_by r t
decreasing_by apply hr; assumption

def invOne (r : P → ℕ) (hr : StrictMono r) (A : IA P R) : IA P R :=
  ⟨fun s => back r hr A (en 1 s), back_off r hr A⟩

private theorem row_cancel (r : P → ℕ) (hr : StrictMono r) (A : IA P R)
    (hd : ∀ t, en A t t = 1) {u v : P → R} (h : act u A = act v A)
    (t : P) : u t = v t := by
  have he : tailSum u A t = tailSum v A t := by
    apply Finset.sum_congr rfl
    intro w _
    by_cases hw : w < t
    · have e := row_cancel r hr A hd h w
      simp [hw, e]
    · simp [hw]
  have e := congrFun h t
  rw [act_split u A hd, act_split v A hd, he] at e
  exact add_right_cancel e
termination_by r t
decreasing_by apply hr; assumption

theorem invOne_spec (r : P → ℕ) (hr : StrictMono r) (A : IA P R)
    (hd : ∀ t, en A t t = 1) :
    A * invOne r hr A = 1 ∧ invOne r hr A * A = 1 := by
  have h : invOne r hr A * A = 1 := by
    apply iext
    intro s t
    change act (back r hr A (en 1 s)) A t = en 1 s t
    rw [act_split _ A hd, back_eq]
    abel
  refine ⟨?_, h⟩
  have e : (A * invOne r hr A) * A = 1 * A := by
    rw [mul_assoc, h, one_mul, mul_one]
  apply iext
  intro s t
  exact row_cancel r hr A hd (u := en (A * invOne r hr A) s) (v := en 1 s)
    (congrArg (fun T : IA P R => en T s) e) t

def muZ (r : P → ℕ) (hr : StrictMono r) : IA P ℤ := invOne r hr (zeta P ℤ)

theorem mobius_inverse (r : P → ℕ) (hr : StrictMono r) :
    zeta P ℤ * muZ r hr = 1 ∧ muZ r hr * zeta P ℤ = 1 :=
  invOne_spec r hr _ zdiag

/-- Apply a coefficient homomorphism, then weight by a power of the rank gap. -/
def paint (r : P → ℕ) (c : S) (φ : R →+* S) (A : IA P R) : IA P S :=
  ⟨fun s t => φ (en A s t) * c ^ (r t - r s), by
    intro s t h
    simp [off A h]⟩

private theorem paint_entry (r : P → ℕ) (c : S) (φ : R →+* S)
    (A : IA P R) (s t : P) :
    en (paint r c φ A) s t = φ (en A s t) * c ^ (r t - r s) := rfl

private theorem paint_one (r : P → ℕ) (c : S) (φ : R →+* S) :
    paint r c φ (1 : IA P R) = 1 := by
  apply iext
  intro s t
  by_cases h : s = t
  · subst t; simp [paint_entry, delta_entry]
  · simp [paint_entry, delta_entry, h]

private theorem paint_mul (r : P → ℕ) (hr : StrictMono r) (c : S) (φ : R →+* S)
    (A B : IA P R) : paint r c φ (A * B) = paint r c φ A * paint r c φ B := by
  apply iext
  intro s t
  simp only [convolution, paint_entry, map_sum, Finset.sum_mul, map_mul]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hs : s ≤ w
  · by_cases ht : w ≤ t
    · have h₁ := hr.monotone hs
      have h₂ := hr.monotone ht
      rw [show r t - r s = (r w - r s) + (r t - r w) by omega, pow_add]
      ring
    · simp [off B ht]
  · simp [off A hs]

def W (r : P → ℕ) (c : Pol) (A : IA P ℤ) : IA P Pol :=
  paint r c Polynomial.C A

def mobius (r : P → ℕ) (hr : StrictMono r) : IA P Pol := W r 1 (muZ r hr)

private theorem zeta_lift (r : P → ℕ) :
    W r 1 (zeta P ℤ) = zeta P Pol := by
  apply iext
  intro s t
  by_cases h : s ≤ t <;> simp [W, paint_entry, zeta, on_entry, h]

private theorem weighted_inverse (r : P → ℕ) (hr : StrictMono r) (c : Pol) :
    W r c (zeta P ℤ) * W r c (muZ r hr) = 1 ∧
    W r c (muZ r hr) * W r c (zeta P ℤ) = 1 := by
  obtain ⟨h, k⟩ := mobius_inverse r hr
  constructor
  · unfold W
    rw [← paint_mul r hr, h, paint_one]
  · unfold W
    rw [← paint_mul r hr, k, paint_one]

theorem polynomial_mobius_inverse (r : P → ℕ) (hr : StrictMono r) :
    zeta P Pol * mobius r hr = 1 ∧ mobius r hr * zeta P Pol = 1 := by
  simpa only [mobius, zeta_lift] using weighted_inverse r hr (1 : Pol)

/-- On polynomials of degree at most `d`, this is `X^d p(X⁻¹)`.
The reversal length is the interval rank, not the degree of `p`. -/
def flip (d : ℕ) : Pol →+ Pol where
  toFun p := ∑ k ∈ Finset.range (d + 1), monomial (d - k) (p.coeff k)
  map_zero' := by simp
  map_add' p q := by simp [Finset.sum_add_distrib]

private theorem flip_CX (d j : ℕ) (a : ℤ) (h : j ≤ d) :
    flip d (C a * X ^ j) = C a * X ^ (d - j) := by
  simp only [C_mul_X_pow_eq_monomial]
  change (∑ k ∈ Finset.range (d + 1),
    monomial (d-k) ((monomial j a).coeff k)) = _
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    simp [coeff_monomial, Ne.symm hkj]
  · simp [Finset.mem_range, show j < d + 1 by omega]

def rev (r : P → ℕ) (A : IA P Pol) : IA P Pol :=
  ⟨fun s t => flip (r t - r s) (en A s t), by
    intro s t h
    simp [off A h]⟩

def sgn (r : P → ℕ) (A : IA P Pol) : IA P Pol :=
  paint r (-1) (RingHom.id _) A

def dualKernel (r : P → ℕ) (κ : IA P Pol) : IA P Pol := sgn r (rev r κ)

/-- CFH Definition 2.8. -/
def chi (r : P → ℕ) (hr : StrictMono r) : IA P Pol :=
  mobius r hr * rev r (zeta P Pol)

private theorem rev_const (r : P → ℕ) (A : IA P ℤ) :
    rev r (W r 1 A) = W r X A := by
  apply iext
  intro s t
  change flip _ (C (en A s t) * 1 ^ (r t-r s)) = _
  simpa [W, paint_entry] using
    flip_CX (r t-r s) 0 (en A s t) (Nat.zero_le _)

private theorem chi_factors (r : P → ℕ) (hr : StrictMono r) :
    chi r hr = W r 1 (muZ r hr) * W r X (zeta P ℤ) := by
  unfold chi mobius
  rw [← zeta_lift r, rev_const]

private def base : Bool → Pol
  | false => 1
  | true => X

private theorem flip_term (b : Bool) (d i j : ℕ) (hd : d = i + j) (a z : ℤ) :
    flip d ((C a * base b ^ i) * (C z * base (!b) ^ j)) =
      (C a * base (!b) ^ i) * (C z * base b ^ j) := by
  cases b with
  | false =>
    have h : (C a * (1 : Pol)^i) * (C z * X^j) = C (a*z) * X^j := by
      simp [map_mul]
      ring
    change flip d ((C a * 1^i) * (C z * X^j)) = (C a * X^i) * (C z * 1^j)
    rw [h, flip_CX d j _ (by omega), show d-j=i by omega]
    simp [map_mul]
    ring
  | true =>
    have h : (C a * X^i) * (C z * (1 : Pol)^j) = C (a*z) * X^i := by
      simp [map_mul]
      ring
    change flip d ((C a * X^i) * (C z * 1^j)) = (C a * 1^i) * (C z * X^j)
    rw [h, flip_CX d i _ (by omega), show d-i=j by omega]
    simp [map_mul]
    ring

private theorem rev_mixed (r : P → ℕ) (hr : StrictMono r) (b : Bool)
    (A B : IA P ℤ) :
    rev r (W r (base b) A * W r (base (!b)) B) =
      W r (base (!b)) A * W r (base b) B := by
  apply iext
  intro s t
  change flip _ (en (_ * _) s t) = _
  simp only [convolution, map_sum, W, paint_entry]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h₁ : s ≤ w
  · by_cases h₂ : w ≤ t
    · have hs := hr.monotone h₁
      have ht := hr.monotone h₂
      exact flip_term b _ _ _ (by omega) _ _
    · simp [off B h₂]
  · simp [off A h₁]

private theorem rev_chi (r : P → ℕ) (hr : StrictMono r) :
    rev r (chi r hr) = W r X (muZ r hr) * W r 1 (zeta P ℤ) := by
  rw [chi_factors]
  exact rev_mixed r hr false _ _

private theorem rev_rev_chi (r : P → ℕ) (hr : StrictMono r) :
    rev r (rev r (chi r hr)) = chi r hr := by
  rw [rev_chi, chi_factors]
  exact rev_mixed r hr true _ _

private theorem sign_weight (r : P → ℕ) (c : Pol) (A : IA P ℤ) :
    sgn r (W r c A) = W r (-c) A := by
  apply iext
  intro s t
  change (C (en A s t) * c ^ (r t-r s)) * (-1)^ (r t-r s) =
    C (en A s t) * (-c)^ (r t-r s)
  rw [show -c = c * (-1) by ring, mul_pow, mul_assoc]

theorem dual_factorization (r : P → ℕ) (hr : StrictMono r) :
    dualKernel r (chi r hr) = W r (-X) (muZ r hr) * W r (-1) (zeta P ℤ) := by
  have hs (A B : IA P Pol) : sgn r (A*B) = sgn r A * sgn r B :=
    paint_mul r hr _ _ A B
  simp only [dualKernel, rev_chi, hs, sign_weight]

private def coefficient (i : ℕ) : Pol →+ ℤ where
  toFun p := p.coeff i
  map_zero' := by simp
  map_add' := by simp

def RankBound (r : P → ℕ) (A : IA P Pol) : Prop :=
  ∀ s t, s ≤ t → (en A s t).natDegree ≤ r t - r s

private theorem rev_bound (r : P → ℕ) (A : IA P Pol) : RankBound r (rev r A) := by
  intro s t _
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  change coefficient n (∑ k ∈ Finset.range (r t-r s+1),
      monomial (r t-r s-k) ((en A s t).coeff k)) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro k _
  change (monomial _ _).coeff n = 0
  simp [coeff_monomial, show r t-r s-k ≠ n by omega]

def IsKernel (r : P → ℕ) (κ : IA P Pol) : Prop :=
  RankBound r κ ∧ (∀ s, en κ s s = 1) ∧ κ * rev r κ = 1 ∧ rev r κ * κ = 1

private theorem sandwich {M : Type*} [Monoid M] (a b c d : M)
    (h : b*c=1) (k : a*d=1) : (a*b)*(c*d)=1 := by
  calc
    _ = a*((b*c)*d) := by simp only [mul_assoc]
    _ = 1 := by rw [h, one_mul, k]

private theorem mu_diag (r : P → ℕ) (hr : StrictMono r) (s : P) :
    en (muZ r hr) s s = 1 := by
  calc
    en (muZ r hr) s s = en (muZ r hr * zeta P ℤ) s s := by
      rw [diag_mul, zdiag, mul_one]
    _ = en (1 : IA P ℤ) s s :=
      congrArg (fun A : IA P ℤ => en A s s) (mobius_inverse r hr).2
    _ = 1 := by rw [delta_entry, if_pos rfl]

theorem chi_kernel (r : P → ℕ) (hr : StrictMono r) : IsKernel r (chi r hr) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← rev_rev_chi r hr]
    apply rev_bound
  · intro s
    simp [chi_factors, diag_mul, W, paint_entry, mu_diag, zdiag]
  · rw [rev_chi, chi_factors]
    exact sandwich _ _ _ _ (weighted_inverse r hr X).1 (weighted_inverse r hr 1).2
  · rw [rev_chi, chi_factors]
    exact sandwich _ _ _ _ (weighted_inverse r hr 1).1 (weighted_inverse r hr X).2

private theorem rev_sign (r : P → ℕ) (A : IA P Pol) :
    rev r (sgn r A) = sgn r (rev r A) := by
  apply iext
  intro s t
  let d := r t-r s
  let p := en A s t
  have h (n : ℕ) : flip d (p * (-1)^n) = flip d p * (-1)^n := by
    induction n with
    | zero => simp
    | succ n ih => simp [pow_succ, ih]
  exact h d

theorem dual_chi_kernel (r : P → ℕ) (hr : StrictMono r) :
    IsKernel r (dualKernel r (chi r hr)) := by
  obtain ⟨_, _, h₁, h₂⟩ := chi_kernel r hr
  have hs (A B : IA P Pol) : sgn r (A*B) = sgn r A * sgn r B :=
    paint_mul r hr _ _ A B
  have hunit : sgn r (1 : IA P Pol) = 1 := paint_one r _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold dualKernel
    rw [← rev_sign]
    apply rev_bound
  · intro s
    simp [dual_factorization, diag_mul, W, paint_entry, mu_diag, zdiag]
  · rw [dualKernel, rev_sign, rev_rev_chi, ← hs, h₂, hunit]
  · rw [dualKernel, rev_sign, rev_rev_chi, ← hs, h₁, hunit]

private def quotient (p : Pol) : Pol :=
  Function.invFun (fun q : Pol => (X-1)*q) p

private theorem X_sub_one_ne : (X-1 : Pol) ≠ 0 := by
  intro h
  have e := congrArg (fun p : Pol => p.eval 0) h
  norm_num at e

private theorem quotient_spec (p : Pol) (h : X-1 ∣ p) : (X-1)*quotient p = p := by
  obtain ⟨q, rfl⟩ := h
  have hi : Function.Injective (fun y : Pol => (X-1)*y) :=
    fun _ _ e => mul_left_cancel₀ X_sub_one_ne e
  exact congrArg (fun y : Pol => (X-1)*y) (Function.leftInverse_invFun hi q)

/-- CFH's reduced kernel: diagonal `-1`, strict entries divided by `X-1`. -/
def reduced (κ : IA P Pol) : IA P Pol :=
  onIntervals fun s t => if s = t then -1 else quotient (en κ s t)

private theorem reduced_diag (κ : IA P Pol) (s : P) : en (reduced κ) s s = -1 := by
  simp [reduced, on_entry]

def reducedUnit (r : P → ℕ) (hr : StrictMono r) (κ : IA P Pol) : (IA P Pol)ˣ :=
  let B := reduced κ
  let h := invOne_spec r hr (-B) (by intro s; simp [B, neg_entry, reduced_diag])
  { val := B
    inv := -invOne r hr (-B)
    val_inv := by simpa only [neg_mul, mul_neg] using h.1
    inv_val := by simpa only [neg_mul, mul_neg] using h.2 }

/-- CFH Definition 2.4: negate the convolution inverse of the reduced kernel. -/
def chow (r : P → ℕ) (hr : StrictMono r) (κ : IA P Pol) : IA P Pol :=
  -(↑((reducedUnit r hr κ)⁻¹) : IA P Pol)

/-- CFH Definition 3.1, before taking the bottom-to-top entry. -/
def dualChowFunction (r : P → ℕ) (hr : StrictMono r) (κ : IA P Pol) : IA P Pol :=
  chow r hr (dualKernel r κ)

def paperPolynomial [BoundedOrder P] (r : P → ℕ) (hr : StrictMono r) : Pol :=
  en (dualChowFunction r hr (chi r hr)) ⊥ ⊤

theorem chow_inverse (r : P → ℕ) (hr : StrictMono r) (κ : IA P Pol) :
    (-reduced κ) * chow r hr κ = 1 ∧ chow r hr κ * (-reduced κ) = 1 := by
  unfold chow
  simp only [neg_mul_neg]
  exact ⟨(reducedUnit r hr κ).val_inv, (reducedUnit r hr κ).inv_val⟩

private theorem eval_dual (r : P → ℕ) (hr : StrictMono r) (s t : P) :
    (en (dualKernel r (chi r hr)) s t).eval 1 = if s = t then 1 else 0 := by
  let φ : Pol →+* ℤ := Polynomial.evalRingHom 1
  have hx : φ X = 1 := by simp [φ]
  have e : φ (en (dualKernel r (chi r hr)) s t) =
      φ (en (W r (-1) (muZ r hr) * W r (-1) (zeta P ℤ)) s t) := by
    simp only [dual_factorization, convolution, W, paint_entry, map_sum,
      map_mul, map_pow, map_neg, map_one, hx]
  rw [(weighted_inverse r hr (-1)).2, delta_entry] at e
  by_cases h : s = t <;> simpa [φ, h] using e

theorem dual_reduction_exact (r : P → ℕ) (hr : StrictMono r) {s t : P} (h : s < t) :
    (X-1) * en (reduced (dualKernel r (chi r hr))) s t =
      en (dualKernel r (chi r hr)) s t := by
  rw [reduced, on_entry, if_pos h.le, if_neg h.ne]
  apply quotient_spec
  have e : Polynomial.IsRoot (en (dualKernel r (chi r hr)) s t) (1 : ℤ) := by
    simpa [Polynomial.IsRoot, h.ne] using eval_dual r hr s t
  simpa using (Polynomial.dvd_iff_isRoot.mpr e)

private theorem cleared_entry (r : P → ℕ) (hr : StrictMono r) (s t : P) :
    (1-X) * en (-reduced (dualKernel r (chi r hr))) s t =
      en (dualKernel r (chi r hr)) s t - X * en (1 : IA P Pol) s t := by
  by_cases he : s = t
  · subst t
    simp [neg_entry, reduced_diag, (dual_chi_kernel r hr).2.1, delta_entry]
  · by_cases hl : s ≤ t
    · rw [neg_entry, delta_entry, if_neg he, mul_zero, sub_zero]
      linear_combination dual_reduction_exact r hr (lt_of_le_of_ne hl he)
    · simp [off _ hl]

private theorem cleared_action (r : P → ℕ) (hr : StrictMono r) (v : P → Pol) (t : P) :
    (1-X) * act v (-reduced (dualKernel r (chi r hr))) t =
      act v (dualKernel r (chi r hr)) t - X * v t := by
  let K := dualKernel r (chi r hr)
  calc
    _ = ∑ w, v w * ((1-X) * en (-reduced K) w t) := by
      rw [act, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      ring
    _ = act v K t - X * act v 1 t := by
      simp only [K, cleared_entry r hr, act, mul_sub, Finset.sum_sub_distrib,
        Finset.mul_sum]
      apply congrArg (fun a : Pol => (∑ w, v w * en (dualKernel r (chi r hr)) w t) - a)
      apply Finset.sum_congr rfl
      intro w _
      ring
    _ = _ := by rw [act_one]

open Q17

private theorem pick_sum (r : P → ℕ) (n : ℕ) (f : Vals P) (t : P) :
    pick r n f t = ∑ w : P, if w ≤ t ∧ r w = n then f w else 0 := by
  let S := Finset.univ.filter (fun w : P => w ≤ t ∧ r w = n)
  have hm (w : P) : w ∈ S ↔ w ≤ t ∧ r w = n := by simp [S]
  calc
    _ = ∑ w ∈ S, f w := by
      change (∑ w : Layer r t n, f w.val) = ∑ w ∈ S, f w
      apply Finset.sum_bij (fun (w : Layer r t n) _ => w.val)
      · intro w _
        exact (hm _).2 w.property
      · intro u _ v _ h
        exact Subtype.ext h
      · intro w hw
        exact ⟨⟨w, (hm _).1 hw⟩, Finset.mem_univ _, rfl⟩
      · intro w _
        rfl
    _ = _ := by simp only [S, Finset.sum_filter]

private def sample (r : P → ℕ) (f : ℕ → Vals P) (t : P) := f (r t) t

/-- Contributions already available before processing rank `n`. -/
private def past (r : P → ℕ) (c : Pol) (f : ℕ → Vals P) (n : ℕ) (t : P) : Pol :=
  ∑ w : P, if w ≤ t ∧ r w < n then c^(n-r w) * f (r w) w else 0

private theorem past_succ (r : P → ℕ) (c : Pol) (f : ℕ → Vals P) (n : ℕ) (t : P) :
    past r c f (n+1) t = c * (past r c f n t + pick r n (f n) t) := by
  simp only [past, pick_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : w ≤ t
  · rcases lt_trichotomy (r w) n with h | h | h
    · have hs : n+1-r w = (n-r w)+1 := by omega
      simp [hw, h, h.ne, show r w < n+1 by omega, hs, pow_succ]
      ring
    · simp [hw, h]
    · simp [hw, h.ne', show ¬ r w < n by omega, show ¬ r w < n+1 by omega]
  · simp [hw]

private theorem zeta_action (r : P → ℕ) (hr : StrictMono r) (c : Pol)
    (f : ℕ → Vals P) (t : P) :
    act (sample r f) (W r c (zeta P ℤ)) t =
      sample r f t + past r c f (r t) t := by
  calc
    _ = ∑ w : P, ((if w = t then sample r f t else 0) +
        (if w ≤ t ∧ r w < r t then c^(r t-r w) * f (r w) w else 0)) := by
      apply Finset.sum_congr rfl
      intro w _
      by_cases he : w = t
      · subst w; simp [W, paint_entry, zdiag]
      · by_cases hl : w ≤ t
        · have h := hr (lt_of_le_of_ne hl he)
          simp [W, paint_entry, zeta, on_entry, he, hl, h, sample, mul_comm]
        · simp [W, paint_entry, off (zeta P ℤ) hl, he, hl]
    _ = _ := by simp [Finset.sum_add_distrib, past]

variable [BoundedOrder P]

private def outputRow (r : P → ℕ) (n : ℕ) : Vals P := seed n + (writeState r n).2

private def forceRow (r : P → ℕ) (n : ℕ) : Vals P := outputRow r n - (writeState r n).1

private theorem histories (r : P → ℕ) (n : ℕ) (t : P) :
    past r (-X) (forceRow r) n t = (writeState r n).1 t ∧
    past r (-1) (forceRow r) n t =
      (writeState r n).1 t + (X-1) * (writeState r n).2 t := by
  induction n with
  | zero => simp [past, writeState]
  | succ n ih =>
    rw [past_succ r (-X), past_succ r (-1), ih.1, ih.2]
    constructor
    · rfl
    · let a := (writeState r n).1 t
      let u := (writeState r n).2 t
      let z := pick r n (forceRow r n) t
      change (-1 : Pol)*((a+(X-1)*u)+z) = (-X)*(a+z)+(X-1)*((a+z)-u)
      ring

private theorem seed_sample (r : P → ℕ) (hb : r ⊥ = 0) (t : P) :
    seed (P := P) (r t) t = en (1 : IA P Pol) ⊥ t := by
  by_cases h : t = ⊥
  · subst t; simp [hb, seed, delta_entry]
  · cases e : r t <;> simp [seed, h, Ne.symm h, delta_entry]

/-- The sampled register output agrees with the entire bottom row of H*. -/
theorem bottom_row (r : P → ℕ) (hr : StrictMono r) (hb : r ⊥ = 0) :
    sample r (outputRow r) = en (dualChowFunction r hr (chi r hr)) ⊥ := by
  let u := sample r (forceRow r)
  let v := sample r (outputRow r)
  let K := dualKernel r (chi r hr)
  let D := W r (-X) (zeta P ℤ)
  let Z := W r (-1) (zeta P ℤ)
  have hD : act u D = v := by
    funext t
    change act (sample r (forceRow r)) (W r (-X) (zeta P ℤ)) t = _
    rw [zeta_action r hr, (histories r (r t) t).1]
    change (outputRow r (r t) t - (writeState r (r t)).1 t) + _ = outputRow r (r t) t
    abel
  have hZ (t : P) : act u Z t = X*v t + (1-X)*en (1 : IA P Pol) ⊥ t := by
    change act (sample r (forceRow r)) (W r (-1) (zeta P ℤ)) t = _
    rw [zeta_action r hr, (histories r (r t) t).2, ← seed_sample r hb]
    let a := (writeState r (r t)).1 t
    let b := (writeState r (r t)).2 t
    let e := seed (P := P) (r t) t
    change (e+b-a)+(a+(X-1)*b) = X*(e+b)+(1-X)*e
    ring
  have hDK : D * K = Z := by
    change W r (-X) (zeta P ℤ) * dualKernel r (chi r hr) = _
    rw [dual_factorization, ← mul_assoc, (weighted_inverse r hr (-X)).1, one_mul]
  have hv : act v K = act u Z := by rw [← hD, act_assoc, hDK]
  have hsol : act v (-reduced K) = en (1 : IA P Pol) ⊥ := by
    funext t
    have hn : (1-X : Pol) ≠ 0 := sub_ne_zero.mpr
      (Ne.symm (sub_ne_zero.mp X_sub_one_ne))
    apply mul_left_cancel₀ hn
    change (1-X) * act v (-reduced (dualKernel r (chi r hr))) t = _
    rw [cleared_action r hr]
    change act v K t - X*v t = _
    rw [hv, hZ]
    ring
  calc
    v = act (act v (-reduced K)) (chow r hr K) := by
      rw [act_assoc, (chow_inverse r hr K).1, act_one]
    _ = en (dualChowFunction r hr (chi r hr)) ⊥ := by
      rw [hsol]
      exact congrArg (fun A : IA P Pol => en A ⊥) (one_mul (chow r hr K))

end PaperChow

theorem dualChow_eq_paper_def {P : Type*} [PartialOrder P] [Fintype P] [BoundedOrder P]
    (r : P → ℕ) (hr : StrictMono r) (hb : r ⊥ = 0) :
    Q17.dualChow r = PaperChow.paperPolynomial r hr :=
  congrFun (PaperChow.bottom_row r hr hb) ⊤

end

#print axioms PaperChow.mobius_inverse
#print axioms PaperChow.polynomial_mobius_inverse
#print axioms PaperChow.chi_kernel
#print axioms PaperChow.dual_factorization
#print axioms PaperChow.dual_chi_kernel
#print axioms PaperChow.dual_reduction_exact
#print axioms PaperChow.chow_inverse
#print axioms PaperChow.bottom_row
#print axioms dualChow_eq_paper_def
```

`dualChow_eq_paper_def` identifies the two-register polynomial with CFH’s \(H^*_{\bot,\top}\) for every finite bounded poset with a normalized strictly increasing rank, including rank zero; the revised file was not compiler-checked here.

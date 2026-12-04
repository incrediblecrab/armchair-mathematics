```lean
namespace TranslationDescent
open Polynomial
variable {A : Type} [CommRing A] [Algebra ℂ A]

def Bound (D : Derivation ℂ A[X] A[X]) (d : ℕ) : Prop :=
  (∀ a : A, (D (Polynomial.C a)).natDegree ≤ d) ∧ (D Polynomial.X).natDegree ≤ d + 1

theorem scalar_zero (D : Derivation ℂ A[X] A[X]) (c : ℂ) :
    D (Polynomial.C (algebraMap ℂ A c)) = 0 :=
  Derivation.map_algebraMap D c

theorem exists_bound [Algebra.FiniteType ℂ A] (D : Derivation ℂ A[X] A[X]) :
    ∃ d, Bound D d := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := ℂ) (A := A)
  let d := max (s.sup fun a => (D (Polynomial.C a)).natDegree) (D Polynomial.X).natDegree
  refine ⟨d, ?_, (le_max_right _ _).trans (Nat.le_succ d)⟩
  intro a
  have ha : a ∈ Algebra.adjoin ℂ (s : Set A) := by rw [hs]; trivial
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact (Finset.le_sup (f := fun a => (D (Polynomial.C a)).natDegree) hx).trans (le_max_left _ _)
  | algebraMap c => simp [scalar_zero]
  | add x y _ _ hx hy =>
    simpa only [map_add] using (natDegree_add_le (D (Polynomial.C x)) (D (Polynomial.C y))).trans (max_le hx hy)
  | mul x y _ _ hx hy =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul]
    exact (natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by simpa using hy))
      (natDegree_mul_le.trans (by simpa using hx)))

noncomputable def base (D : Derivation ℂ A[X] A[X]) (d : ℕ) : Derivation ℂ A A :=
  Derivation.mk'
    { toFun := fun a => (D (Polynomial.C a)).coeff d
      map_add' := by intro a b; simp
      map_smul' := by
        intro c a
        change (D (Polynomial.C (c • a))).coeff d = c • (D (Polynomial.C a)).coeff d
        simp only [Algebra.smul_def, map_mul]
        simp only [Derivation.leibniz, smul_eq_mul, scalar_zero, mul_zero, add_zero,
          Polynomial.coeff_C_mul] }
    (by intro a b; simp [Derivation.leibniz, smul_eq_mul])

theorem base_apply (D : Derivation ℂ A[X] A[X]) (d : ℕ) (a : A) :
    base D d a = (D (Polynomial.C a)).coeff d := rfl

variable [IsDomain A]

theorem top_monomial (D : Derivation ℂ A[X] A[X]) {d : ℕ} (h : Bound D d)
    (a : A) (k : ℕ) :
    (D (Polynomial.C a * Polynomial.X ^ k)).natDegree ≤ k + d ∧
    (D (Polynomial.C a * Polynomial.X ^ k)).coeff (k+d) =
      base D d a + (k:A) * a * (D Polynomial.X).coeff (d+1) := by
  induction k with
  | zero => simpa [base_apply] using h.1 a
  | succ k ih =>
    let m : A[X] := Polynomial.C a * Polynomial.X^k
    have hm : m.natDegree ≤ k := natDegree_mul_le.trans (by simp)
    have hmc : m.coeff k = a := by simp [m]
    have he : D (Polynomial.C a * Polynomial.X^(k+1)) = Polynomial.X * D m + m * D Polynomial.X := by
      rw [pow_succ, ← mul_assoc, Derivation.leibniz]
      exact add_comm _ _
    have hx : (Polynomial.X : A[X]).natDegree ≤ 1 := natDegree_X_le
    obtain ⟨hb, hc⟩ := ih
    change (D m).natDegree ≤ k+d at hb
    change (D m).coeff (k+d) = _ at hc
    have hw := h.2
    rw [he]
    constructor
    · exact (natDegree_add_le _ _).trans (max_le
        (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
    · have h₁ := coeff_mul_add_eq_of_natDegree_le hx hb
      have h₂ := coeff_mul_add_eq_of_natDegree_le hm hw
      rw [coeff_add, show k+1+d = 1+(k+d) by omega, h₁,
        show 1+(k+d) = k+(d+1) by omega, h₂, hmc, coeff_X_one, one_mul, hc, Nat.cast_succ]
      ring

theorem top_step (D : Derivation ℂ A[X] A[X]) {d : ℕ} (h : Bound D d)
    (k : ℕ) (p : A[X]) (hp : p.natDegree ≤ k) :
    (D p).natDegree ≤ k+d ∧ (D p).coeff (k+d) =
      base D d (p.coeff k) + (k:A) * p.coeff k * (D Polynomial.X).coeff (d+1) := by
  refine induction_with_natDegree_le (fun q => (D q).natDegree ≤ k+d ∧
    (D q).coeff (k+d) = base D d (q.coeff k) + (k:A) * q.coeff k * (D Polynomial.X).coeff (d+1))
    k ?_ ?_ ?_ p hp
  · simp
  · intro j a ha hj
    obtain ⟨hb, hc⟩ := top_monomial D h a j
    rcases hj.eq_or_lt with rfl | hj
    · simpa using And.intro hb hc
    · have hm : (Polynomial.C a * Polynomial.X^j).natDegree ≤ j := natDegree_mul_le.trans (by simp)
      refine ⟨by omega, ?_⟩
      rw [coeff_eq_zero_of_natDegree_lt (p := Polynomial.C a * Polynomial.X^j) (hm.trans_lt hj),
        coeff_eq_zero_of_natDegree_lt (p := D (Polynomial.C a * Polynomial.X^j)) (by omega)]
      simp
  · intro f g _ _ hf hg
    obtain ⟨bf, cf⟩ := hf
    obtain ⟨bg, cg⟩ := hg
    simp only [map_add, coeff_add, cf, cg, map_add]
    exact ⟨(natDegree_add_le _ _).trans (max_le bf bg), by ring⟩

def step (E : Derivation ℂ A A) (b : A) (k : ℕ) (a : A) : A := E a + (k:A)*a*b

def jet (E : Derivation ℂ A A) (b : A) (d k : ℕ) (a : A) : ℕ → A
  | 0 => a
  | r+1 => step E b (k+r*d) (jet E b d k a r)

theorem jet_coeff (D : Derivation ℂ A[X] A[X]) {d : ℕ} (h : Bound D d)
    (k : ℕ) (p : A[X]) (hp : p.natDegree ≤ k) (r : ℕ) :
    (D^[r] p).natDegree ≤ k+r*d ∧ (D^[r] p).coeff (k+r*d) =
      jet (base D d) ((D Polynomial.X).coeff (d+1)) d k (p.coeff k) r := by
  induction r with
  | zero => simpa [jet] using hp
  | succ r ih =>
    have H := top_step D h (k+r*d) (D^[r] p) ih.1
    rw [ih.2] at H
    simpa only [Function.iterate_succ_apply', Nat.succ_mul, ← Nat.add_assoc, jet, step] using H

theorem jet_nil (D : Derivation ℂ A[X] A[X]) {d : ℕ} (h : Bound D d)
    (hn : ∀ p : A[X], ∃ r : ℕ, D^[r] p = 0) (k : ℕ) (a : A) :
    ∃ r, jet (base D d) ((D Polynomial.X).coeff (d+1)) d k a r = 0 := by
  let p := Polynomial.C a * Polynomial.X ^ k
  obtain ⟨r, hr⟩ := hn p
  have H := (jet_coeff D h k p (natDegree_mul_le.trans (by simp)) r).2.symm
  rw [hr] at H
  exact ⟨r, by simpa [p] using H⟩

section Jets
variable (E : Derivation ℂ A A) (b : A) (d : ℕ)

theorem jet_tail (k : ℕ) (a : A) (r : ℕ) :
    jet E b d (k+d) (step E b k a) r = jet E b d k a (r+1) := by
  induction r with
  | zero => simp [jet]
  | succ r ih =>
    change step E b (k+d+r*d) _ = step E b (k+(r+1)*d) _
    rw [ih, Nat.succ_mul, show k+d+r*d = k+(r*d+d) by omega]

theorem jet_add (k : ℕ) (a c : A) (r : ℕ) :
    jet E b d k (a+c) r = jet E b d k a r + jet E b d k c r := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [jet, ih, step, map_add]; ring

theorem jet_zero (k r : ℕ) : jet E b d k 0 r = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => simp [jet, step, ih]

theorem jet_mul_next (k l : ℕ) (x y : A) (r : ℕ) :
    jet E b d (k+l) (x*y) (r+1) =
      jet E b d (k+d+l) (step E b k x * y) r +
      jet E b d (k+(l+d)) (x * step E b l y) r := by
  have hs : step E b (k+l) (x*y) = step E b k x * y + x * step E b l y := by
    simp only [step, Derivation.leibniz, smul_eq_mul, Nat.cast_add]
    ring
  rw [← jet_tail, hs, jet_add, show k+d+l = k+l+d by omega, Nat.add_assoc]

theorem fixed_left (k l : ℕ) (x y : A) (hx : step E b k x = 0) (r : ℕ) :
    jet E b d (k+l) (x*y) r = x * jet E b d l y r := by
  induction r generalizing l y with
  | zero => rfl
  | succ r ih =>
    rw [jet_mul_next, hx, zero_mul, jet_zero, zero_add, ih, jet_tail]

theorem endpoint (k l : ℕ) (x y : A) (m n : ℕ)
    (hx : jet E b d k x (m+1) = 0) (hy : jet E b d l y (n+1) = 0) :
    jet E b d (k+l) (x*y) (m+n) =
      ((m+n).choose m : A) * jet E b d k x m * jet E b d l y n := by
  cases m with
  | zero =>
    have h := fixed_left E b d k l x y (by simpa [jet] using hx) n
    simpa [jet] using h
  | succ m =>
    cases n with
    | zero =>
      have h := fixed_left E b d l k y x (by simpa [jet] using hy) (m+1)
      rw [Nat.add_comm l k, mul_comm y x] at h
      simpa [jet, mul_comm] using h
    | succ n =>
      have h₁ := endpoint (k+d) l (step E b k x) y m (n+1) (by rwa [jet_tail]) hy
      have h₂ := endpoint k (l+d) x (step E b l y) (m+1) n hx (by rwa [jet_tail])
      rw [jet_tail, show m+(n+1) = m+1+n by omega] at h₁
      rw [jet_tail] at h₂
      rw [show m+1+(n+1) = (m+1+n)+1 by omega, jet_mul_next, h₁, h₂,
        Nat.choose_succ_succ, Nat.cast_add]
      ring
termination_by m+n
decreasing_by all_goals omega

theorem last_jet (k : ℕ) (x : A) (hx : x ≠ 0) (hn : ∃ r, jet E b d k x r = 0) :
    ∃ m, jet E b d k x m ≠ 0 ∧ jet E b d k x (m+1) = 0 := by
  classical
  have H := Nat.find_spec hn
  cases he : Nat.find hn with
  | zero => rw [he] at H; exact (hx H).elim
  | succ m =>
    exact ⟨m, Nat.find_min hn (by omega), by rwa [← he]⟩

theorem zero_later (k : ℕ) (x : A) {m : ℕ} (hm : jet E b d k x m = 0)
    (r : ℕ) (hr : m ≤ r) : jet E b d k x r = 0 := by
  induction r, hr using Nat.le_induction with
  | base => exact hm
  | succ i hi ih => simp [jet, ih, step]

theorem vertical_zero [CharZero A] (hn : ∀ k x, ∃ r, jet E b d k x r = 0) : b = 0 := by
  by_contra hb
  obtain ⟨m, hm, hm'⟩ := last_jet E b d 1 1 one_ne_zero (hn 1 1)
  obtain ⟨n, hn₀, hn'⟩ := last_jet E b d d b hb (hn d b)
  have he := endpoint E b d 1 d 1 b m n hm' hn'
  have hc : ((m+n).choose m : A) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : m ≤ m+n)).ne'
  have hne := he.trans_ne (mul_ne_zero (mul_ne_zero hc hm) hn₀)
  rw [one_mul] at hne
  have ht := jet_tail E b d 1 (1:A) (m+n)
  have hs : step E b 1 (1:A) = b := by simp [step]
  rw [hs] at ht
  exact hne (ht.trans (zero_later E b d 1 1 hm' _ (by omega)))

end Jets

theorem jet_horizontal (E : Derivation ℂ A A) (d k : ℕ) (a : A) (r : ℕ) :
    jet E 0 d k a r = E^[r] a := by
  induction r with
  | zero => rfl
  | succ r ih => simp [jet, step, ih, Function.iterate_succ_apply']

theorem descend [Algebra.FiniteType ℂ A] [CharZero A] (D : Derivation ℂ A[X] A[X])
    (hn : ∀ p : A[X], ∃ r : ℕ, D^[r] p = 0)
    (hm : ∃ a : A, D (Polynomial.C a) ≠ 0) :
    ∃ d, Bound D d ∧ (D Polynomial.X).coeff (d+1) = 0 ∧
      (∃ a : A, base D d a ≠ 0) ∧ (∀ a : A, ∃ r : ℕ, (base D d)^[r] a = 0) := by
  classical
  let d := Nat.find (exists_bound D)
  have hd : Bound D d := Nat.find_spec (exists_bound D)
  have hj := jet_nil D hd hn
  have hv := vertical_zero _ _ d hj
  refine ⟨d, hd, hv, ?_, ?_⟩
  · by_contra! hz
    by_cases h0 : d = 0
    · obtain ⟨a, ha⟩ := hm
      apply ha
      ext i
      by_cases hi : i = d
      · subst i; simpa only [Polynomial.coeff_zero, base_apply] using hz a
      · simpa only [Polynomial.coeff_zero] using coeff_eq_zero_of_natDegree_lt
          (p := D (Polynomial.C a)) ((hd.1 a).trans_lt (by omega))
    · have hx := (D Polynomial.X).natDegree_le_pred hd.2 hv
      have hl : Bound D (d-1) := ⟨fun a => (D (Polynomial.C a)).natDegree_le_pred (hd.1 a) (hz a),
        by omega⟩
      have hmin : d ≤ d-1 := Nat.find_min' (exists_bound D) hl
      omega
  · intro a
    obtain ⟨r, hr⟩ := hj 0 a
    rw [hv, jet_horizontal] at hr
    exact ⟨r, hr⟩

theorem commute_base (D F : Derivation ℂ A[X] A[X]) {d f : ℕ}
    (hd : Bound D d) (hf : Bound F f)
    (vd : (D Polynomial.X).coeff (d+1) = 0) (vf : (F Polynomial.X).coeff (f+1) = 0)
    (hc : Function.Commute D F) : Function.Commute (base D d) (base F f) := by
  intro a
  have h₁ := (top_step D hd f (F (Polynomial.C a)) (hf.1 a)).2
  have h₂ := (top_step F hf d (D (Polynomial.C a)) (hd.1 a)).2
  rw [vd, mul_zero, add_zero, hc, Nat.add_comm f d] at h₁
  rw [vf, mul_zero, add_zero] at h₂
  exact h₁.symm.trans h₂

omit [IsDomain A] in
theorem preslice (E : Derivation ℂ A A)
    (hn : ∀ a : A, ∃ r : ℕ, E^[r] a = 0) (hm : ∃ a : A, E a ≠ 0) :
    ∃ b : A, E b ≠ 0 ∧ E (E b) = 0 := by
  classical
  obtain ⟨x, hx⟩ := hm
  have he (r : ℕ) : E (E^[r] x) = E^[r] (E x) :=
    (Function.iterate_succ_apply' (E : A → A) r x).symm.trans
      (Function.iterate_succ_apply (E : A → A) r x)
  have h := hn (E x)
  have hh := Nat.find_spec h
  cases eq : Nat.find h with
  | zero => rw [eq] at hh; exact (hx hh).elim
  | succ m =>
    have h₀ : E^[m] (E x) ≠ 0 := Nat.find_min h (by omega)
    rw [eq, Function.iterate_succ_apply'] at hh
    exact ⟨E^[m] x, (he m).trans_ne h₀, by rw [he m]; exact hh⟩

omit [IsDomain A] in
theorem slice_of_scalar_kernel (E : Derivation ℂ A A)
    (hn : ∀ a : A, ∃ r : ℕ, E^[r] a = 0) (hm : ∃ a : A, E a ≠ 0)
    (hk : ∀ a : A, E a = 0 → ∃ c : ℂ, algebraMap ℂ A c = a) :
    ∃ t : A, E t = 1 := by
  obtain ⟨b, hb, hb'⟩ := preslice E hn hm
  obtain ⟨c, hc⟩ := hk (E b) hb'
  have hc' : c ≠ 0 := by
    intro he
    apply hb
    rw [← hc, he, map_zero]
  refine ⟨c⁻¹ • b, ?_⟩
  change E.toLinearMap (c⁻¹ • b) = 1
  rw [map_smul]
  change c⁻¹ • E b = 1
  rw [Algebra.smul_def, ← hc, ← map_mul, inv_mul_cancel₀ hc', map_one]

end TranslationDescent
```

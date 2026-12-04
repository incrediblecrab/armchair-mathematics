import Mathlib

open MvPolynomial

namespace Problem

def Computes {R : Type} {V : Type} [CommSemiring R] (f : MvPolynomial V R) (s : ℕ) : Prop :=
  ∃ l : ℕ → MvPolynomial V R,
    (∀ k < s, (∃ v : V, l k = X v) ∨ (∃ a : R, l k = C a) ∨
      (∃ i < k, ∃ j < k, l k = l i + l j) ∨ (∃ i < k, ∃ j < k, l k = l i * l j)) ∧
    ∃ k < s, l k = f

structure Family (F : Type) [CommSemiring F] where
  vars : ℕ → Type
  [fin : ∀ n, Fintype (vars n)]
  poly : ∀ n, MvPolynomial (vars n) F

attribute [instance] Family.fin

def VP (F : Type) [CommSemiring F] : Set (Family F) :=
  {f | ∃ a : ℕ, ∀ n, Fintype.card (f.vars n) ≤ n ^ a + a ∧ (f.poly n).totalDegree ≤ n ^ a + a ∧
    Computes (f.poly n) (n ^ a + a)}

def VNP (F : Type) [CommSemiring F] : Set (Family F) :=
  {f | ∃ (r : ℕ → ℕ) (g : ∀ n, MvPolynomial (f.vars n ⊕ Fin (r n)) F),
    ({ vars := fun n => f.vars n ⊕ Fin (r n), poly := g } : Family F) ∈ VP F ∧
      ∀ n, f.poly n = ∑ e : Fin (r n) → Bool, aeval (Sum.elim X fun i => if e i then 1 else 0) (g n)}

def P : Prop := ∀ (F : Type) [Field F], VP F ⊂ VNP F


-- from e01/library/l00
theorem computes_rename {R V W : Type} [CommSemiring R] (h : V → W)
    {p : MvPolynomial V R} {s : ℕ} (hp : Computes p s) : Computes (rename h p) s := by
  obtain ⟨l, hl, k, hk, hout⟩ := hp
  refine ⟨fun i => rename h (l i), ?_, k, hk, congrArg (rename h) hout⟩
  intro t ht
  rcases hl t ht with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨i, hi, j, hj, hadd⟩ | ⟨i, hi, j, hj, hmul⟩
  · exact Or.inl ⟨h v, by simp [hv]⟩
  · exact Or.inr (Or.inl ⟨c, by simp [hc]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simp [hadd]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simp [hmul]⟩))

-- from e01/library/l01
theorem eval_rename_inl_zero {R V : Type} [CommSemiring R]
    (p : MvPolynomial V R) (e : Fin 0 → Bool) :
    aeval (Sum.elim (X : V → MvPolynomial V R) (fun i => if e i then 1 else 0))
      (rename (Sum.inl : V → V ⊕ Fin 0) p) = p := by
  induction p using MvPolynomial.induction_on <;> simp_all

-- from e01/library/l02
theorem eval_zero_as_rename {R V : Type} [CommSemiring R]
    (q : MvPolynomial (V ⊕ Fin 0) R) (e : Fin 0 → Bool) :
    aeval (Sum.elim (X : V → MvPolynomial V R) (fun i => if e i then 1 else 0)) q =
      rename (Sum.elim id Fin.elim0 : V ⊕ Fin 0 → V) q := by
  induction q using MvPolynomial.induction_on <;> simp_all
  case mul_X p v ih =>
    cases v with
    | inl j => rfl
    | inr i => exact Fin.elim0 i

-- from e01/library/l03
theorem vp_iff_zero_witness {F : Type} [CommSemiring F] (f : Family F) :
    f ∈ VP F ↔ ∃ g : ∀ n, MvPolynomial (f.vars n ⊕ Fin 0) F,
      ({ vars := fun n => f.vars n ⊕ Fin 0, poly := g } : Family F) ∈ VP F ∧
        ∀ n, f.poly n = ∑ e : Fin 0 → Bool,
          aeval (Sum.elim X fun i => if e i then 1 else 0) (g n) := by
  classical
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun n => rename (Sum.inl : f.vars n → f.vars n ⊕ Fin 0) (f.poly n), ?_, ?_⟩
    · refine ⟨a, fun n => ?_⟩
      obtain ⟨hv, hd, hs⟩ := ha n
      refine ⟨?_, ?_, computes_rename _ hs⟩
      · simpa using hv
      · exact le_trans (MvPolynomial.totalDegree_rename_le _ _) hd
    · intro n
      simp only [eval_rename_inl_zero, Fintype.sum_unique]
  · rintro ⟨g, ⟨a, ha⟩, he⟩
    refine ⟨a, fun n => ?_⟩
    obtain ⟨hv, hd, hs⟩ := ha n
    have hn := he n
    simp only [eval_zero_as_rename, Fintype.sum_unique] at hn
    rw [hn]
    refine ⟨?_, ?_, computes_rename _ hs⟩
    · simpa using hv
    · exact le_trans (MvPolynomial.totalDegree_rename_le _ _) hd

-- from e01/library/l04
theorem vp_subset_vnp (F : Type) [CommSemiring F] : VP F ⊆ VNP F := by
  intro f hf
  obtain ⟨g, hg, he⟩ := (vp_iff_zero_witness f).mp hf
  exact ⟨fun _ => 0, g, hg, he⟩

-- from e01/library/l05
theorem notP_iff_field_eq : ¬ P ↔ ∃ (F : Type) (_ : Field F), VP F = VNP F := by
  classical
  simp only [P, Classical.not_forall]
  constructor
  · rintro ⟨F, inst, hn⟩
    let : Field F := inst
    refine ⟨F, inst, Set.Subset.antisymm (vp_subset_vnp F) ?_⟩
    by_contra h
    exact hn ⟨vp_subset_vnp F, h⟩
  · rintro ⟨F, inst, he⟩
    let : Field F := inst
    refine ⟨F, inst, ?_⟩
    rw [he]
    exact fun h => h.2 (fun _ hx => hx)

-- from e01/library/l06
noncomputable def plugBits {V : Type} {r : ℕ} (e : Fin r → Bool) :
    MvPolynomial (V ⊕ Fin r) (ZMod 2) →ₐ[ZMod 2] MvPolynomial V (ZMod 2) :=
  aeval (Sum.elim X fun i => if e i then 1 else 0)

-- from e01/library/l07
theorem plugBits_monomial_falseAt {V : Type} {r : ℕ}
    (d : (V ⊕ Fin r) →₀ ℕ) (c : ZMod 2) (e : Fin r → Bool)
    (i : Fin r) (hi : d (.inr i) ≠ 0) (he : e i = false) :
    plugBits e (monomial d c) = 0 := by
  classical
  unfold plugBits
  rw [aeval_monomial]
  apply mul_eq_zero_of_right
  apply Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi)
  simp [he, hi]

-- from e01/library/l08
theorem sum_plugBits_monomial {V : Type} {r : ℕ}
    (d : (V ⊕ Fin r) →₀ ℕ) (c : ZMod 2) :
    (∑ e : Fin r → Bool, plugBits e (monomial d c)) =
      if ∀ i, d (.inr i) ≠ 0 then plugBits (fun _ => true) (monomial d c) else 0 := by
  classical
  by_cases hd : ∀ i, d (.inr i) ≠ 0
  · rw [if_pos hd]
    apply Finset.sum_eq_single (fun _ => true)
    · intro e _ he
      by_cases h : ∀ i, e i = true
      · exact (he (funext h)).elim
      · push Not at h
        obtain ⟨i, hi⟩ := h
        exact plugBits_monomial_falseAt d c e i (hd i) (by cases h' : e i <;> simp_all)
    · simp
  · rw [if_neg hd]
    push Not at hd
    obtain ⟨i, hi⟩ := hd
    let flip (e : Fin r → Bool) := Function.update e i (!e i)
    apply Finset.sum_ninvolution flip
    · intro e
      have hsame : plugBits (flip e) (monomial d c) = plugBits e (monomial d c) := by
        unfold plugBits
        rw [aeval_monomial, aeval_monomial]
        congr 1
        apply Finset.prod_congr rfl
        rintro (v | j) hj
        · rfl
        · have hji : j ≠ i := by
            intro h
            subst j
            exact Finsupp.mem_support_iff.mp hj hi
          simp [flip, Function.update_of_ne hji]
      rw [hsame, CharTwo.add_self_eq_zero]
    · intro e _ h
      have hh := congrFun h i
      cases hb : e i <;> simp [flip, hb] at hh
    · simp
    · intro e
      funext j
      by_cases h : j = i
      · subst j
        simp [flip]
      · simp [flip, Function.update_of_ne h]

-- from e01/library/l09
theorem sum_plugBits_eq_support_sum {V : Type} {r : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) (ZMod 2)) :
    (∑ e : Fin r → Bool, plugBits e p) =
      ∑ d ∈ p.support, if ∀ i, d (.inr i) ≠ 0 then
        plugBits (fun _ => true) (monomial d (coeff d p)) else 0 := by
  classical
  calc
    _ = ∑ e : Fin r → Bool, ∑ d ∈ p.support, plugBits e (monomial d (coeff d p)) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [← map_sum]
      exact congrArg (plugBits e) p.as_sum
    _ = ∑ d ∈ p.support, ∑ e : Fin r → Bool, plugBits e (monomial d (coeff d p)) :=
      Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun d _ => sum_plugBits_monomial d (coeff d p)

-- from e01/library/l10
theorem arity_le_exponent_sum {V : Type} {r : ℕ} (d : (V ⊕ Fin r) →₀ ℕ)
    (hd : ∀ i, d (.inr i) ≠ 0) : r ≤ d.sum (fun _ n => n) := by
  classical
  let t := Finset.univ.image (Sum.inr : Fin r → V ⊕ Fin r)
  have hc : t.card = r := by
    simp [t, Finset.card_image_of_injective _ Sum.inr_injective]
  have hs : t ⊆ d.support := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact Finsupp.mem_support_iff.mpr (hd i)
  calc
    r = t.card := hc.symm
    _ ≤ d.support.card := Finset.card_le_card hs
    _ = ∑ _v ∈ d.support, 1 := by simp
    _ ≤ ∑ v ∈ d.support, d v := Finset.sum_le_sum fun v hv =>
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
    _ = d.sum (fun _ n => n) := rfl

-- from e01/library/l11
theorem sum_plugBits_zero_of_degree_lt {V : Type} {r : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) (ZMod 2)) (hp : p.totalDegree < r) :
    (∑ e : Fin r → Bool, plugBits e p) = 0 := by
  classical
  rw [sum_plugBits_eq_support_sum]
  apply Finset.sum_eq_zero
  intro d hd
  apply if_neg
  intro hall
  exact (Nat.not_le_of_lt hp) ((arity_le_exponent_sum d hall).trans (le_totalDegree hd))

noncomputable section Packing

def pcCode {B r : ℕ} (d : Fin r → Fin B) : ℕ :=
  ∑ i, (d i).val * B ^ i.val

private theorem pcCode_succ {B r : ℕ} (d : Fin (r + 1) → Fin B) :
    pcCode d = (d 0).val + pcCode (fun i : Fin r => d i.succ) * B := by
  unfold pcCode
  rw [Fin.sum_univ_succ]
  simp [pow_succ, ← mul_assoc, Finset.sum_mul]

theorem pcCode_inj {B r : ℕ} : Function.Injective (@pcCode B r) := by
  induction r with
  | zero =>
    intro d e _
    funext i
    exact Fin.elim0 i
  | succ r ih =>
    intro d e h
    rw [pcCode_succ d, pcCode_succ e] at h
    have hmod := congrArg (fun t : ℕ => t % B) h
    have hz : (d 0).val = (e 0).val := by
      simpa [Nat.add_mod, Nat.mod_eq_of_lt (d 0).isLt, Nat.mod_eq_of_lt (e 0).isLt]
        using hmod
    have hB : B ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt (d 0).isLt)
    rw [hz] at h
    have ht : (fun i : Fin r => d i.succ) = (fun i : Fin r => e i.succ) :=
      ih (mul_right_cancel₀ hB (Nat.add_left_cancel h))
    funext i
    exact Fin.cases (Fin.ext hz) (fun j => congrFun ht j) i

theorem pcCode_compl {B r : ℕ} (d : Fin r → Fin B) :
    pcCode d + pcCode (fun i => (d i).rev) + 1 = B ^ r := by
  induction r with
  | zero => simp [pcCode]
  | succ r ih =>
    rw [pcCode_succ d, pcCode_succ (fun i => (d i).rev), pow_succ]
    have ht := congrArg (fun t : ℕ => t * B) (ih (fun i => d i.succ))
    have h0 : (d 0).val + (d 0).rev.val + 1 = B := by
      have h := (d 0).isLt
      simp only [Fin.rev]
      omega
    simp only [Nat.add_mul, Nat.one_mul] at ht
    omega

def pcWeight (A : Type) [CommSemiring A] {B r : ℕ} (z : Fin r → Fin B) : A :=
  ∏ i, if (z i).val + 1 = B then 2 else 1

def pcMask (A : Type) [CommSemiring A] (B r : ℕ) : Polynomial A :=
  ∑ z : Fin r → Fin B, Polynomial.monomial (pcCode z) (pcWeight A z)

private theorem pcSumCoeff {A I : Type} [CommSemiring A] (s : Finset I)
    (p : I → Polynomial A) (n : ℕ) :
    (∑ i ∈ s, p i).coeff n = ∑ i ∈ s, (p i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih, Polynomial.coeff_add]

theorem pcCoeff {A : Type} [CommSemiring A] {B r : ℕ} (d : Fin r → Fin B) (a : A) :
    (Polynomial.monomial (pcCode d) a * pcMask A B r).coeff (B ^ r - 1) =
      a * pcWeight A (fun i => (d i).rev) := by
  classical
  have hc := pcCode_compl d
  simp only [pcMask, Finset.mul_sum, pcSumCoeff, Polynomial.monomial_mul_monomial,
    Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single (fun i => (d i).rev)]
  · have h : pcCode d + pcCode (fun i => (d i).rev) = B ^ r - 1 := by omega
    simp [h]
  · intro z _ hne
    have hz : pcCode z ≠ pcCode (fun i => (d i).rev) := fun he => hne (pcCode_inj he)
    have h : pcCode d + pcCode z ≠ B ^ r - 1 := by omega
    simp [Ne.symm h]
  · simp

theorem pcBoolWeight {A : Type} [CommSemiring A] {B r : ℕ} (d : Fin r → Fin B) :
    (∑ e : Fin r → Bool, ∏ i, (if e i then (1 : A) else 0) ^ (d i).val) =
      pcWeight A (fun i => (d i).rev) := by
  classical
  let f (i : Fin r) (v : Bool) : A := (if v then (1 : A) else 0) ^ (d i).val
  change (∑ e : Fin r → Bool, ∏ i, f i (e i)) = _
  rw [← Fintype.prod_sum f]
  unfold pcWeight
  apply Finset.prod_congr rfl
  intro i _
  change (∑ v : Bool, f i v) = (if (d i).rev.val + 1 = B then 2 else 1)
  have hh : (d i).rev.val + 1 = B ↔ (d i).val = 0 := by
    have := (d i).isLt
    simp only [Fin.rev]
    omega
  by_cases h : (d i).val = 0
  · rw [if_pos (hh.mpr h)]
    simp [f, h, one_add_one_eq_two]
  · rw [if_neg (fun h' => h (hh.mp h'))]
    simp [f, h]

private theorem pcMonoProd {A I : Type} [CommSemiring A] (s : Finset I)
    (k : I → ℕ) (a : I → A) :
    (∏ i ∈ s, Polynomial.monomial (k i) (a i)) =
      Polynomial.monomial (∑ i ∈ s, k i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih, Polynomial.monomial_mul_monomial]

theorem pcMask_factor (A : Type) [CommSemiring A] (B r : ℕ) :
    pcMask A B r = ∏ i : Fin r, ∑ v : Fin B,
      Polynomial.monomial (v.val * B ^ i.val) (if v.val + 1 = B then (2 : A) else 1) := by
  classical
  rw [Fintype.prod_sum (fun (i : Fin r) (v : Fin B) =>
    Polynomial.monomial (v.val * B ^ i.val) (if v.val + 1 = B then (2 : A) else 1))]
  unfold pcMask
  exact Finset.sum_congr rfl fun z _ => (pcMonoProd _ _ _).symm

variable {A R V : Type} [CommSemiring A] [CommSemiring R] [Fintype V] {r : ℕ}

theorem pcDyadic (z : A) (b : ℕ) :
    (∏ j ∈ Finset.range b, (1 + z ^ (2 ^ j))) =
      ∑ k ∈ Finset.range (2 ^ b), z ^ k := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.prod_range_succ, ih, pow_succ (2 : ℕ) b, Nat.mul_two, Finset.sum_range_add]
    simp [mul_add, Finset.sum_mul, pow_add, mul_comm]

private theorem pcLastWeight (z : A) (N : ℕ) :
    (∑ k ∈ Finset.range (N+1), (if k+1=N+1 then (2:A) else 1)*z^k) =
      (∑ k ∈ Finset.range (N+1), z^k) + z^N := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have h : (∑ k ∈ Finset.range N, (if k+1=N+1 then (2:A) else 1)*z^k) =
      ∑ k ∈ Finset.range N, z^k := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    simp [Nat.ne_of_lt hk']
  rw [h]
  simp [two_mul, add_assoc]

theorem pcFastFactor (z : A) (b : ℕ) :
    (∑ v : Fin (2^b), (if v.val+1=2^b then (2:A) else 1)*z^v.val) =
      (∏ j ∈ Finset.range b, (1+z^(2^j))) + z^(2^b-1) := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (if k+1=2^b then (2:A) else 1)*z^k), pcDyadic]
  have hp : 0 < 2 ^ b := pow_pos (by decide) _
  generalize he : 2 ^ b = m at *
  cases m with
  | zero => omega
  | succ m => simpa using pcLastWeight z m

def pcS (z : A) (b : ℕ) : A :=
  (∏ j ∈ Finset.range b, (1+z^(2^j))) + z^(2^b-1)

theorem pcMask_fast (b r : ℕ) : pcMask A (2 ^ b) r =
    ∏ i : Fin r, pcS ((Polynomial.X : Polynomial A) ^ ((2 ^ b) ^ i.val)) b := by
  classical
  rw [pcMask_factor]
  apply Finset.prod_congr rfl
  intro i _
  unfold pcS
  rw [← pcFastFactor]
  apply Finset.sum_congr rfl
  intro v _
  rw [← Polynomial.C_mul_X_pow_eq_monomial, ← pow_mul,
    Nat.mul_comm v.val ((2 ^ b) ^ i.val)]
  split <;> simp

def pcFreePart (g : MvPolynomial (V ⊕ Fin r) R) (d : (V ⊕ Fin r) →₀ ℕ) :
    MvPolynomial V R := C (g.coeff d) * ∏ v, X v ^ d (.inl v)

theorem pcExpand (φ : MvPolynomial V R →+* A) (y : Fin r → A)
    (g : MvPolynomial (V ⊕ Fin r) R) :
    eval₂ (φ.comp C) (Sum.elim (fun v => φ (X v)) y) g =
      ∑ d ∈ g.support, φ (pcFreePart g d) * ∏ i, (y i) ^ d (.inr i) := by
  classical
  rw [MvPolynomial.eval₂_eq]
  apply Finset.sum_congr rfl
  intro d _
  let w := Sum.elim (fun v : V => φ (X v)) y
  change φ (C (g.coeff d)) * d.prod (fun i t => w i ^ t) = _
  rw [Finsupp.prod_fintype _ _ (by simp), Fintype.prod_sum_type]
  simp [w, pcFreePart, mul_assoc]

def pcPacked (B : ℕ) (g : MvPolynomial (V ⊕ Fin r) R) : Polynomial (MvPolynomial V R) :=
  eval₂ (Polynomial.C.comp C) (Sum.elim (fun v => Polynomial.C (X v))
    (fun i : Fin r => Polynomial.X ^ (B ^ i.val))) g

private theorem pcPowers {I : Type} (s : Finset I) (z : A) (u v : I → ℕ) :
    (∏ i ∈ s, (z ^ u i) ^ v i) = z ^ (∑ i ∈ s, v i * u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp [hi, ih, pow_add, Nat.mul_comm (v i) (u i), pow_mul]

theorem pcPacked_expand (B : ℕ) (g : MvPolynomial (V ⊕ Fin r) R) :
    pcPacked B g = ∑ d ∈ g.support,
      Polynomial.monomial (∑ i : Fin r, d (.inr i) * B ^ i.val) (pcFreePart g d) := by
  unfold pcPacked
  rw [pcExpand]
  apply Finset.sum_congr rfl
  intro d _
  rw [pcPowers Finset.univ Polynomial.X (fun i : Fin r => B ^ i.val) (fun i => d (.inr i))]
  exact Polynomial.C_mul_X_pow_eq_monomial

theorem pcBits_expand (g : MvPolynomial (V ⊕ Fin r) R) (e : Fin r → Bool) :
    aeval (Sum.elim X fun i => if e i then 1 else 0) g =
      ∑ d ∈ g.support, pcFreePart g d *
        ∏ i, (if e i then (1 : MvPolynomial V R) else 0) ^ d (.inr i) := by
  exact pcExpand (RingHom.id _) (fun i => if e i then 1 else 0) g

def pcH (B : ℕ) (g : MvPolynomial (V ⊕ Fin r) R) : Polynomial (MvPolynomial V R) :=
  pcPacked B g * pcMask _ B r

theorem pcH_coeff {B : ℕ} (g : MvPolynomial (V ⊕ Fin r) R)
    (hd : ∀ d ∈ g.support, ∀ i : Fin r, d (.inr i) < B) :
    (pcH B g).coeff (B^r-1) =
      ∑ e : Fin r → Bool, aeval (Sum.elim X fun i => if e i then 1 else 0) g := by
  classical
  unfold pcH
  rw [pcPacked_expand, Finset.sum_mul, pcSumCoeff]
  simp_rw [pcBits_expand]
  rw [Finset.sum_comm (s := Finset.univ) (t := g.support)]
  apply Finset.sum_congr rfl
  intro d h
  let v (i : Fin r) : Fin B := ⟨d (.inr i), hd d h i⟩
  rw [← Finset.mul_sum]
  exact (pcCoeff v (pcFreePart g d)).trans
    (congrArg (fun w => pcFreePart g d * w) (pcBoolWeight v).symm)

private theorem pcDegreeSum {I : Type} (s : Finset I) (p : I → Polynomial A) (D : ℕ)
    (hp : ∀ i ∈ s, (p i).natDegree ≤ D) : (∑ i ∈ s, p i).natDegree ≤ D := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [pcSumCoeff]
  exact Finset.sum_eq_zero fun i hi => Polynomial.natDegree_le_iff_coeff_eq_zero.mp (hp i hi) n hn

theorem pcH_degree {B : ℕ} (g : MvPolynomial (V ⊕ Fin r) R)
    (hd : ∀ d ∈ g.support, ∀ i : Fin r, d (.inr i) < B) :
    (pcH B g).natDegree ≤ 2*(B^r-1) := by
  classical
  rw [two_mul]
  apply Polynomial.natDegree_mul_le.trans
  apply Nat.add_le_add
  · rw [pcPacked_expand]
    apply pcDegreeSum
    intro d h
    let v (i : Fin r) : Fin B := ⟨d (.inr i), hd d h i⟩
    apply Polynomial.natDegree_monomial_le.trans
    change pcCode v ≤ _
    have := pcCode_compl v
    omega
  · unfold pcMask
    apply pcDegreeSum
    intro z _
    apply Polynomial.natDegree_monomial_le.trans
    have := pcCode_compl z
    omega

def pcOddIter (p : Polynomial A) : ℕ → Polynomial A
  | 0 => p
  | k+1 => Polynomial.contract 2 (pcOddIter p k).divX

theorem pcOddIter_coeff (p : Polynomial A) (k n : ℕ) :
    (pcOddIter p k).coeff n = p.coeff ((n+1)*2^k-1) := by
  induction k generalizing n with
  | zero => simp [pcOddIter]
  | succ k ih =>
    rw [pcOddIter, Polynomial.coeff_contract (by decide : (2:ℕ) ≠ 0),
      Polynomial.coeff_divX, ih, pow_succ]
    rw [show (n*2+1+1)*2^k = (n+1)*(2^k*2) by ring]

theorem pcOddIter_constant (p : Polynomial A) (k : ℕ) (hp : p.natDegree ≤ 2*(2^k-1)) :
    pcOddIter p k = Polynomial.C (p.coeff (2^k-1)) := by
  ext n
  cases n with
  | zero => simp [pcOddIter_coeff]
  | succ n =>
    rw [pcOddIter_coeff, Polynomial.coeff_C_succ]
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mp hp
    have hpos : 0 < 2^k := pow_pos (by decide) _
    have hm := Nat.mul_le_mul_right (2^k) (show 2 ≤ n.succ+1 by omega)
    omega

theorem pcExtract (b : ℕ) (g : MvPolynomial (V ⊕ Fin r) R) (hg : g.totalDegree < 2^b) :
    pcOddIter (pcH (2^b) g) (b*r) =
      Polynomial.C (∑ e : Fin r → Bool, aeval (Sum.elim X fun i => if e i then 1 else 0) g) := by
  have hd : ∀ d ∈ g.support, ∀ i : Fin r, d (.inr i) < 2^b :=
    fun d h i => lt_of_le_of_lt ((le_degreeOf_of_mem_support _ h).trans (degreeOf_le_totalDegree _ _)) hg
  rw [pcOddIter_constant, pow_mul, pcH_coeff g hd]
  simpa only [pow_mul] using pcH_degree g hd

end Packing



end Problem

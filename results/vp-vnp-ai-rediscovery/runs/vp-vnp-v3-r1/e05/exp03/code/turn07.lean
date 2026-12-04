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

private def packedS4 {A : Type} [CommSemiring A] (k : ℕ) : Polynomial A :=
  (Polynomial.monomial 0 1 + Polynomial.monomial k 1) *
    (Polynomial.monomial 0 1 + Polynomial.monomial (2 * k) 1) +
    Polynomial.monomial (3 * k) 1

theorem packed_four_example {A : Type} [CommSemiring A] (x : A) :
    ((Polynomial.monomial 6 x + Polynomial.monomial 1 1) *
      packedS4 1 * packedS4 4).coeff 15 = x + 2 := by
  simp only [packedS4, add_mul, mul_add, Polynomial.monomial_mul_monomial,
    Polynomial.coeff_add, Polynomial.coeff_monomial]
  norm_num <;> ring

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
    simp [Nat.ne_of_lt (Finset.mem_range.mp hk)]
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
  rw [← Polynomial.C_mul_X_pow_eq_monomial,
    ← pow_mul (Polynomial.X : Polynomial A) ((2 ^ b) ^ i.val) v.val,
    Nat.mul_comm v.val ((2 ^ b) ^ i.val)]
  by_cases h : v.val + 1 = 2 ^ b <;> simp [h]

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
  unfold pcH
  rw [two_mul]
  refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add ?_ ?_)
  · rw [pcPacked_expand]
    apply pcDegreeSum
    intro d h
    let v (i : Fin r) : Fin B := ⟨d (.inr i), hd d h i⟩
    refine (Polynomial.natDegree_monomial_le _).trans ?_
    change pcCode v ≤ _
    have := pcCode_compl v
    omega
  · unfold pcMask
    apply pcDegreeSum
    intro z _
    refine (Polynomial.natDegree_monomial_le _).trans ?_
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
    change 2*(2^k-1) < (n+1+1)*2^k-1
    have hpos : 0 < 2^k := pow_pos (by decide) _
    have hm : 2 * 2^k ≤ (n+1+1)*2^k :=
      Nat.mul_le_mul_right (2^k) (by omega)
    omega

theorem pcExtract (b : ℕ) (g : MvPolynomial (V ⊕ Fin r) R) (hg : g.totalDegree < 2^b) :
    pcOddIter (pcH (2^b) g) (b*r) =
      Polynomial.C (∑ e : Fin r → Bool, aeval (Sum.elim X fun i => if e i then 1 else 0) g) := by
  have hd : ∀ d ∈ g.support, ∀ i : Fin r, d (.inr i) < 2^b :=
    fun d h i => lt_of_le_of_lt ((le_degreeOf_of_mem_support _ h).trans (degreeOf_le_totalDegree _ _)) hg
  rw [pcOddIter_constant, pow_mul, pcH_coeff g hd]
  simpa only [pow_mul] using pcH_degree g hd

variable {W : Type}

private inductive pgLegal (S : Set (MvPolynomial W R)) : MvPolynomial W R → Prop
  | var (w : W) : pgLegal S (X w)
  | scalar (a : R) : pgLegal S (C a)
  | add {x y} : x ∈ S → y ∈ S → pgLegal S (x + y)
  | mul {x y} : x ∈ S → y ∈ S → pgLegal S (x * y)

private theorem pgMono {S T : Set (MvPolynomial W R)} {x} (hst : S ⊆ T)
    (hx : pgLegal S x) : pgLegal T x := by
  cases hx with
  | var w => exact .var w
  | scalar a => exact .scalar a
  | add h k => exact .add (hst h) (hst k)
  | mul h k => exact .mul (hst h) (hst k)

private inductive pgBuilt : ℕ → Set (MvPolynomial W R) → Prop
  | start : pgBuilt 0 ∅
  | step {n S x} : pgBuilt n S → pgLegal S x → pgBuilt (n+1) (insert x S)

private def pgPred (l : ℕ → MvPolynomial W R) (n : ℕ) : Set (MvPolynomial W R) :=
  {x | ∃ i < n, l i = x}

private theorem pgTrace {n} {S : Set (MvPolynomial W R)} (hb : pgBuilt n S) :
    ∃ l : ℕ → MvPolynomial W R, (∀ i < n, pgLegal (pgPred l i) (l i)) ∧ S ⊆ pgPred l n := by
  induction hb with
  | start => exact ⟨fun _ => 0, by simp, by simp⟩
  | @step n S x _ hx ih =>
    obtain ⟨l, hl, hs⟩ := ih
    let m (i : ℕ) := if i = n then x else l i
    have same {i} (hi : i < n) : m i = l i := if_neg (Nat.ne_of_lt hi)
    have sub {i j} (hi : i ≤ n) (hj : i ≤ j) : pgPred l i ⊆ pgPred m j := by
      rintro q ⟨k, hk, hq⟩
      exact ⟨k, lt_of_lt_of_le hk hj, (same (lt_of_lt_of_le hk hi)).trans hq⟩
    refine ⟨m, ?_, ?_⟩
    · intro i hi
      by_cases h : i = n
      · subst i
        simp only [m, if_pos rfl]
        exact pgMono (hs.trans (sub le_rfl le_rfl)) hx
      · have hlt : i < n := by omega
        rw [same hlt]
        exact pgMono (sub hlt.le le_rfl) (hl i hlt)
    · intro q hq
      rcases Set.mem_insert_iff.mp hq with rfl | hq
      · exact ⟨n, by omega, by simp [m]⟩
      · exact sub le_rfl (by omega : n ≤ n+1) (hs hq)

private theorem pgComputes {n} {S : Set (MvPolynomial W R)} (hb : pgBuilt n S)
    {x} (hx : x ∈ S) : Computes x n := by
  obtain ⟨l, hl, hs⟩ := pgTrace hb
  refine ⟨l, ?_, hs hx⟩
  intro k hk
  generalize he : l k = p
  have hp := hl k hk
  rw [he] at hp
  cases hp with
  | var w => exact Or.inl ⟨w, rfl⟩
  | scalar a => exact Or.inr (Or.inl ⟨a, rfl⟩)
  | add hi hj =>
    obtain ⟨i, hi, rfl⟩ := hi
    obtain ⟨j, hj, rfl⟩ := hj
    exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, rfl⟩))
  | mul hi hj =>
    obtain ⟨i, hi, rfl⟩ := hi
    obtain ⟨j, hj, rfl⟩ := hj
    exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, rfl⟩))

private def pgGeo (z : A) (b : ℕ) := ∏ j ∈ Finset.range b, (1 + z^(2^j))

private theorem pgInner {n} {S : Set (MvPolynomial W R)} (hb : pgBuilt n S)
    (h1 : 1 ∈ S) {z} (hz : z ∈ S) (b : ℕ) :
    ∃ T, pgBuilt (n+4*b) T ∧ S ⊆ T ∧ z^(2^b) ∈ T ∧
      pgGeo z b ∈ T ∧ z^(2^b-1) ∈ T := by
  induction b with
  | zero => exact ⟨S, by simpa using hb, Set.Subset.rfl, by simpa using hz,
      by simpa [pgGeo] using h1, by simpa using h1⟩
  | succ b ih =>
    obtain ⟨T, ht, hs, hq, hu, hv⟩ := ih
    have h₁ := pgBuilt.step ht (pgLegal.add (hs h1) hq)
    have h₂ := pgBuilt.step h₁ (pgLegal.mul (Set.mem_insert_of_mem _ hu) (Set.mem_insert _ _))
    have h₃ := pgBuilt.step h₂ (pgLegal.mul
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hv))
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hq)))
    have h₄ := pgBuilt.step h₃ (pgLegal.mul
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hq)))
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hq))))
    rw [show n+4*b+1+1+1+1 = n+4*(b+1) by omega] at h₄
    refine ⟨_, h₄, ?_, ?_, ?_, ?_⟩
    · intro p hp
      simp [hs hp]
    · have he : z^(2^(b+1)) = z^(2^b)*z^(2^b) := by
        rw [pow_succ (2:ℕ) b, pow_mul, pow_two]
      simp only [he, Set.mem_insert_iff, true_or, eq_self]
    · simp [pgGeo, Finset.prod_range_succ]
    · have hpos : 0 < 2 ^ b := pow_pos (by decide) _
      rw [show 2^(b+1)-1 = (2^b-1)+2^b by rw [pow_succ]; omega, pow_add]
      simp

private def pgY (t : A) (b i : ℕ) := t ^ ((2^b)^i)

private def pgMask (t : A) (b r : ℕ) :=
  ∏ i ∈ Finset.range r, (pgGeo (pgY t b i) b + (pgY t b i)^(2^b-1))

private theorem pgOuter {n} {S : Set (MvPolynomial W R)} (hb : pgBuilt n S)
    (h1 : 1 ∈ S) {t} (ht : t ∈ S) (b r : ℕ) :
    ∃ T, pgBuilt (n+(4*b+2)*r) T ∧ S ⊆ T ∧
      (∀ i ≤ r, pgY t b i ∈ T) ∧ pgMask t b r ∈ T := by
  induction r with
  | zero =>
    refine ⟨S, by simpa using hb, Set.Subset.rfl, ?_, by simpa [pgMask] using h1⟩
    intro i hi
    obtain rfl : i = 0 := by omega
    simpa [pgY] using ht
  | succ r ih =>
    obtain ⟨T, hT, hs, hY, hM⟩ := ih
    obtain ⟨U, hU, htu, hq, hu, hv⟩ := pgInner hT (hs h1) (hY r le_rfl) b
    have h₂ := pgBuilt.step (pgBuilt.step hU (pgLegal.add hu hv))
      (pgLegal.mul (Set.mem_insert_of_mem _ (htu hM)) (Set.mem_insert _ _))
    rw [show n+(4*b+2)*r+4*b+1+1 = n+(4*b+2)*(r+1) by rw [Nat.mul_succ]; omega] at h₂
    refine ⟨_, h₂, ?_, ?_, ?_⟩
    · intro p hp
      simp [htu (hs hp)]
    · intro i hi
      by_cases h : i ≤ r
      · simp [htu (hY i h)]
      · obtain rfl : i = r+1 := by omega
        have hnext : pgY t b (r+1) = pgY t b r ^ (2^b) := by
          simp only [pgY, pow_succ ((2:ℕ)^b), pow_mul]
        rw [hnext]
        simp [hq]
    · simp [pgMask, Finset.prod_range_succ]

private theorem pgSim {n s r} {S : Set (MvPolynomial W R)} (hb : pgBuilt n S)
    (h1 : 1 ∈ S) (x : V → W) (y : Fin r → MvPolynomial W R) (hy : ∀ i, y i ∈ S)
    (g : MvPolynomial (V ⊕ Fin r) R) (hg : Computes g s) :
    ∃ T, pgBuilt (n+s) T ∧ S ⊆ T ∧ eval₂ C (Sum.elim (fun v => X (x v)) y) g ∈ T := by
  classical
  let φ := eval₂Hom (C : R →+* MvPolynomial W R) (Sum.elim (fun v => X (x v)) y)
  obtain ⟨l, hl, k, hk, hout⟩ := hg
  have run (j : ℕ) (hj : j ≤ s) : ∃ T, pgBuilt (n+j) T ∧ S ⊆ T ∧ ∀ i < j, φ (l i) ∈ T := by
    induction j with
    | zero => exact ⟨S, by simpa using hb, Set.Subset.rfl, by simp⟩
    | succ j ih =>
      obtain ⟨T,hT,hs,hh⟩ := ih (by omega)
      have hgate : pgLegal T (φ (l j)) := by
        rcases hl j (by omega) with ⟨v,h⟩ | ⟨a,h⟩ | ⟨i,hi,k,hk,h⟩ | ⟨i,hi,k,hk,h⟩
        · rcases v with v | v
          · simpa [φ,h] using (pgLegal.var (S := T) (x v))
          · simpa [φ,h] using (pgLegal.mul (hs (hy v)) (hs h1))
        · simpa [φ,h] using (pgLegal.scalar (S := T) a)
        · rw [h,map_add]
          exact .add (hh i hi) (hh k hk)
        · rw [h,map_mul]
          exact .mul (hh i hi) (hh k hk)
      refine ⟨_, pgBuilt.step hT hgate, fun p hp => Set.mem_insert_of_mem _ (hs hp), ?_⟩
      intro i hi
      by_cases he : i = j
      · subst i
        exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (hh i (by omega))
  obtain ⟨T,hT,hs,hh⟩ := run s le_rfl
  exact ⟨T, hT, hs, hout ▸ hh k hk⟩

theorem packed_gate_bound {s r} (b : ℕ) (x : V → W) (t : W)
    (g : MvPolynomial (V ⊕ Fin r) R) (hg : Computes g s) :
    Computes ((eval₂ C (Sum.elim (fun v => X (x v)) (fun i : Fin r => pgY (X t) b i.val)) g) *
      pgMask (X t) b r) (s + (4*b+2)*r + 3) := by
  have h₀ := pgBuilt.step (pgBuilt.step (pgBuilt.start (W := W) (R := R)) (pgLegal.scalar 1))
    (pgLegal.var t)
  obtain ⟨T,hT,hs,hy,hm⟩ := pgOuter h₀ (by simp) (t := X t) (by simp) b r
  obtain ⟨U,hU,htu,hg'⟩ := pgSim hT (hs (by simp)) x (fun i : Fin r => pgY (X t) b i.val)
    (fun i => hy i.val i.isLt.le) g hg
  have hf := pgBuilt.step hU (pgLegal.mul hg' (htu hm))
  convert pgComputes hf (Set.mem_insert _ _) using 1 <;> omega

def pcRead : MvPolynomial (V ⊕ Unit) R →+* Polynomial (MvPolynomial V R) :=
  eval₂Hom (Polynomial.C.comp C)
    (Sum.elim (fun v => Polynomial.C (X v)) (fun _ => Polynomial.X))

theorem packed_boolean_sum {s b : ℕ} (g : MvPolynomial (V ⊕ Fin r) R)
    (hs : Computes g s) (hd : g.totalDegree < 2^b) :
    ∃ h : MvPolynomial (V ⊕ Unit) R,
      Computes h (s + (4*b+2)*r + 3) ∧
      (pcRead h).natDegree ≤ 2*((2^b)^r-1) ∧
      (pcRead h).coeff ((2^b)^r-1) =
        ∑ e : Fin r → Bool, aeval (Sum.elim X fun i => if e i then 1 else 0) g ∧
      pcOddIter (pcRead h) (b*r) =
        Polynomial.C (∑ e : Fin r → Bool, aeval (Sum.elim X fun i => if e i then 1 else 0) g) := by
  let x : V → V ⊕ Unit := Sum.inl
  let t : V ⊕ Unit := .inr ()
  let T : MvPolynomial (V ⊕ Unit) R := X t
  let φ : MvPolynomial (V ⊕ Fin r) R →+* MvPolynomial (V ⊕ Unit) R :=
    eval₂Hom C (Sum.elim (fun v => X (x v)) (fun i => pgY T b i.val))
  let ψ : MvPolynomial (V ⊕ Fin r) R →+* Polynomial (MvPolynomial V R) :=
    eval₂Hom (Polynomial.C.comp C) (Sum.elim (fun v => Polynomial.C (X v))
      (fun i => Polynomial.X ^ ((2^b)^i.val)))
  have ht : pcRead T = (Polynomial.X : Polynomial (MvPolynomial V R)) := by
    simp [pcRead, T, t]
  have hφ (p : MvPolynomial (V ⊕ Fin r) R) : pcRead (φ p) = ψ p := by
    induction p using MvPolynomial.induction_on with
    | C a => simp [φ, ψ, pcRead]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, hp]
      cases i with
      | inl v => simp [φ, ψ, pcRead, x]
      | inr j => simp [φ, ψ, pcRead, pgY, T, t]
  have hm : pcRead (pgMask T b r) = pcMask _ (2^b) r := by
    rw [pcMask_fast, Fin.prod_univ_eq_prod_range
      (fun j => pcS ((Polynomial.X : Polynomial (MvPolynomial V R))^((2^b)^j)) b)]
    simp only [pgMask, pgGeo, pgY, pcS, map_prod, map_pow, map_add, map_one, ht]
  have hh : pcRead (φ g * pgMask T b r) = pcH (2^b) g := by
    calc
      _ = ψ g * pcMask _ (2^b) r := by rw [map_mul, hφ, hm]
      _ = _ := rfl
  have hbound : ∀ d ∈ g.support, ∀ i : Fin r, d (.inr i) < 2^b :=
    fun d h i => lt_of_le_of_lt ((le_degreeOf_of_mem_support _ h).trans (degreeOf_le_totalDegree _ _)) hd
  refine ⟨φ g * pgMask T b r, packed_gate_bound b x t g hs, ?_⟩
  rw [hh]
  exact ⟨pcH_degree g hbound, pcH_coeff g hbound, pcExtract b g hd⟩

end Packing



end Problem

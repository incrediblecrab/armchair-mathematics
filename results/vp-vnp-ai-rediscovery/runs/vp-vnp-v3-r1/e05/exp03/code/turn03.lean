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

noncomputable section PackedCoefficient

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

theorem pcCode_succ {B r : ℕ} (d : Fin (r + 1) → Fin B) :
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
    simp [h, Ne.symm h]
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
  have hi := (d i).isLt
  have hh : (d i).rev.val + 1 = B ↔ (d i).val = 0 := by
    simp only [Fin.rev]
    omega
  by_cases h : (d i).val = 0 <;> simp [f, Fintype.sum_bool, hh, h, one_add_one_eq_two]

theorem pcTable {A I : Type} [CommSemiring A] {B r : ℕ} (s : Finset I)
    (d : I → Fin r → Fin B) (a : I → A) :
    ((∑ j ∈ s, Polynomial.monomial (pcCode (d j)) (a j)) * pcMask A B r).coeff
        (B ^ r - 1) =
      ∑ e : Fin r → Bool, ∑ j ∈ s, a j * ∏ i, (if e i then (1 : A) else 0) ^ (d j i).val := by
  classical
  rw [Finset.sum_mul, pcSumCoeff, Finset.sum_comm (s := Finset.univ) (t := s)]
  apply Finset.sum_congr rfl
  intro j _
  rw [pcCoeff, ← pcBoolWeight, Finset.mul_sum]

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

#check Polynomial.natDegree_sum_le
#check Polynomial.natDegree_mul_le
#check Polynomial.natDegree_monomial_le
#check MvPolynomial.eval₂_monomial
#check MvPolynomial.eval₂_eq
#check Finsupp.prod_fintype
#check Finset.sum_range_add
#check Fin.sum_univ_eq_sum_range
#check Polynomial.monomial_eq_C_mul_X
#check Polynomial.divX
#check Polynomial.contract

end PackedCoefficient



end Problem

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

noncomputable section PackingBridges

private def pcWeight (A : Type) [CommSemiring A] {B r : ℕ} (z : Fin r → Fin B) : A :=
  ∏ i, if (z i).val + 1 = B then 2 else 1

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
  rw [hh]
  by_cases h : (d i).val = 0 <;> simp [f, h, one_add_one_eq_two]

variable {R V A : Type} [CommSemiring R] [Fintype V] [CommSemiring A] {r : ℕ}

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
  exact Polynomial.C_mul_X_pow_eq_monomial _ _

theorem pcBits_expand (g : MvPolynomial (V ⊕ Fin r) R) (e : Fin r → Bool) :
    aeval (Sum.elim X fun i => if e i then 1 else 0) g =
      ∑ d ∈ g.support, pcFreePart g d *
        ∏ i, (if e i then (1 : MvPolynomial V R) else 0) ^ d (.inr i) := by
  exact pcExpand (RingHom.id _) (fun i => if e i then 1 else 0) g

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
    simp [show k+1 ≠ N+1 by omega]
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

#check Polynomial.coeff_contract
#check Polynomial.coeff_divX
#check Polynomial.natDegree_le_iff_coeff_eq_zero
#check Polynomial.eq_C_of_natDegree_eq_zero
#check Polynomial.C_mul_X_pow_eq_monomial
#check MvPolynomial.le_totalDegree
#check MvPolynomial.degreeOf_le_totalDegree
#check MvPolynomial.le_degreeOf_of_mem_support

end PackingBridges



end Problem

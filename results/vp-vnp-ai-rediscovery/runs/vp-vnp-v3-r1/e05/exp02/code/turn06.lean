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

namespace DiagonalCondition

variable {A I J K : Type} [CommRing A] [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

def wt (t : A) (b : Bool) : A := if b then t else 1 - t

noncomputable def expect (t : A) (f : (I → Bool) → A) : A :=
  ∑ e : I → Bool, (∏ i, wt t (e i)) * f e

theorem expect_const_mul (t c : A) (f : (I → Bool) → A) :
    expect t (fun e => c * f e) = c * expect t f := by
  unfold expect
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  change (∏ i, wt t (e i)) * (c * f e) = c * ((∏ i, wt t (e i)) * f e)
  ac_rfl

theorem expect_mul_const (t c : A) (f : (I → Bool) → A) :
    expect t (fun e => f e * c) = expect t f * c := by
  simpa only [mul_comm c] using expect_const_mul t c f

theorem expect_split (t : A) (f : ((I ⊕ J) → Bool) → A) :
    expect t f = expect t (fun a : I → Bool =>
      expect t (fun b : J → Bool => f (Sum.elim a b))) := by
  let E : ((I → Bool) × (J → Bool)) ≃ (I ⊕ J → Bool) :=
    { toFun := fun ab => Sum.elim ab.1 ab.2
      invFun := fun e => (fun i => e (.inl i), fun j => e (.inr j))
      left_inv := fun _ => rfl
      right_inv := by intro e; funext i; cases i <;> rfl }
  let g (e : I ⊕ J → Bool) := (∏ i, wt t (e i)) * f e
  change (∑ e, g e) = _
  rw [← E.sum_comp g, Fintype.sum_prod_type]
  unfold expect
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  dsimp [g, E]
  rw [Fintype.prod_sum_type]
  simp [mul_assoc]

theorem expect_disjoint (t : A) (f : (I → Bool) → A) (g : (J → Bool) → A) :
    expect t (fun e : I ⊕ J → Bool =>
      f (fun i => e (.inl i)) * g (fun j => e (.inr j))) =
        expect t f * expect t g := by
  rw [expect_split]
  change expect t (fun a => expect t (fun b => f a * g b)) = _
  simp only [expect_const_mul, expect_mul_const]

theorem expect_product_conditioned (t : A)
    (f : (I → Bool) → (J → Bool) → A) (g : (I → Bool) → (K → Bool) → A) :
    expect t (fun e : I ⊕ (J ⊕ K) → Bool =>
      f (fun i => e (.inl i)) (fun j => e (.inr (.inl j))) *
      g (fun i => e (.inl i)) (fun k => e (.inr (.inr k)))) =
    expect t (fun a : I → Bool => expect t (f a) * expect t (g a)) := by
  rw [expect_split]
  apply congrArg (expect t)
  funext a
  exact expect_disjoint t (f a) (g a)

theorem product_choices (h : I → Bool → A) :
    (∑ e : I → Bool, ∏ i, h i (e i)) = ∏ i, (h i false + h i true) := by
  calc
    _ = ∏ i, ∑ b : Bool, h i b := by
      symm
      first | apply Fintype.prod_sum | apply Finset.prod_univ_sum | exact?
    _ = _ := by simp [add_comm]

theorem expect_forced (t : A) (S : Finset I) :
    expect t (fun e => if ∀ i ∈ S, e i = true then (1 : A) else 0) = t ^ S.card := by
  let h (i : I) (b : Bool) := if i ∈ S ∧ b = false then (0 : A) else wt t b
  calc
    _ = ∑ e : I → Bool, ∏ i, h i (e i) := by
      unfold expect
      apply Finset.sum_congr rfl
      intro e _
      by_cases he : ∀ i ∈ S, e i = true
      · simp only [if_pos he, mul_one]
        apply Finset.prod_congr rfl
        intro i _
        by_cases hi : i ∈ S
        · simp [h, hi, he i hi]
        · simp [h, hi]
      · simp only [if_neg he, mul_zero]
        symm
        push Not at he
        obtain ⟨i, hi, hb⟩ := he
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        cases hv : e i <;> simp_all [h]
    _ = ∏ i, (if i ∈ S then t else 1) := by
      rw [product_choices]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ S <;> simp [h, hi, wt]
    _ = t ^ S.card := by rw [← Finset.prod_filter]; simp

end DiagonalCondition

namespace ConditioningStress

noncomputable def core (F : Type) [Field F] (r : ℕ) :
    MvPolynomial (Fin r ⊕ Fin r) F :=
  ∑ i : Fin r, X (.inl i) * X (.inr i)

noncomputable def residual (F : Type) [Field F] {r : ℕ} (e : Fin r → Bool) :
    MvPolynomial (Fin r) F :=
  ∑ i : Fin r, if e i then X i else 0

theorem condition_core (F : Type) [Field F] {r : ℕ} (e : Fin r → Bool) :
    aeval (Sum.elim (X : Fin r → MvPolynomial (Fin r) F)
      (fun i => if e i then 1 else 0)) (core F r) = residual F e := by
  rw [core, map_sum, residual]
  apply Finset.sum_congr rfl
  intro i _
  cases he : e i <;> simp [he]

theorem probe (F : Type) [Field F] {r : ℕ} (e : Fin r → Bool) (i : Fin r) :
    MvPolynomial.eval (fun j => if j = i then (1 : F) else 0) (residual F e) =
      if e i then 1 else 0 := by
  rw [residual, map_sum, Finset.sum_eq_single i]
  · cases he : e i <;> simp [he]
  · intro j _ hji
    cases he : e j <;> simp [he, hji]
  · simp

theorem residual_injective (F : Type) [Field F] (r : ℕ) :
    Function.Injective (residual F (r := r)) := by
  intro e f hef
  funext i
  have h := congrArg (MvPolynomial.eval (fun j => if j = i then (1 : F) else 0)) hef
  rw [probe, probe] at h
  cases he : e i <;> cases hf : f i <;> simp_all

noncomputable def states (F : Type) [Field F] (r : ℕ) : Finset (MvPolynomial (Fin r) F) := by
  classical
  exact Finset.univ.image (residual F (r := r))

theorem card_states (F : Type) [Field F] (r : ℕ) : (states F r).card = 2 ^ r := by
  classical
  rw [states, Finset.card_image_of_injective _ (residual_injective F r)]
  simp

end ConditioningStress



end Problem

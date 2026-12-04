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

theorem expect_finset_sum {L : Type} (t : A) (s : Finset L) (f : L → (I → Bool) → A) :
    expect t (fun e => ∑ j ∈ s, f j e) = ∑ j ∈ s, expect t (f j) := by
  unfold expect
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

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
  change (∏ i : I ⊕ J, wt t (Sum.elim a b i)) * f (Sum.elim a b) =
    (∏ i : I, wt t (a i)) * ((∏ j : J, wt t (b j)) * f (Sum.elim a b))
  rw [Fintype.prod_sum_type]
  exact mul_assoc _ _ _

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
    _ = ∏ i, ∑ b : Bool, h i b := by symm; apply Fintype.prod_sum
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

theorem expect_factors (t : A) (h : I → Bool → A) :
    expect t (fun e => ∏ i, h i (e i)) =
      ∏ i, ((1 - t) * h i false + t * h i true) := by
  calc
    _ = ∑ e : I → Bool, ∏ i, wt t (e i) * h i (e i) := by
      unfold expect
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.prod_mul_distrib]
    _ = _ := by
      simpa only [wt, Bool.false_eq_true, if_false, if_true] using
        product_choices (fun i b => wt t b * h i b)

theorem prod_at (i : I) (p : I → A) :
    (∏ j, p j) = p i * ∏ j ∈ Finset.univ.erase i, p j := by
  calc
    _ = ∏ j ∈ insert i (Finset.univ.erase i), p j := by
      rw [Finset.insert_erase (Finset.mem_univ i)]
    _ = _ := by rw [Finset.prod_insert (by simp)]

theorem expect_stress (t : A) (x : I → A) :
    expect t (fun e : I → Bool =>
      (∑ i, if e i then x i else 0) * ∏ i, if e i then 1 + x i else 1) =
    ∑ i, (t * x i * (1 + x i)) * ∏ j ∈ Finset.univ.erase i, (1 + t * x j) := by
  let a (i : I) (b : Bool) : A := if b then x i else 0
  let h (i : I) (b : Bool) : A := if b then 1 + x i else 1
  change expect t (fun e => (∑ i, a i (e i)) * ∏ j, h j (e j)) = _
  calc
    _ = ∑ i, expect t (fun e => a i (e i) * ∏ j, h j (e j)) := by
      simpa only [Finset.sum_mul] using
        (expect_finset_sum t Finset.univ
          (fun i (e : I → Bool) => a i (e i) * ∏ j, h j (e j)))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      let m (j : I) (b : Bool) := if j = i then a j b * h j b else h j b
      calc
        _ = expect t (fun e => ∏ j, m j (e j)) := by
          apply congrArg (expect t)
          funext e
          rw [prod_at i (fun j => h j (e j)), prod_at i (fun j => m j (e j))]
          have hh : (∏ j ∈ Finset.univ.erase i, m j (e j)) =
              ∏ j ∈ Finset.univ.erase i, h j (e j) := by
            apply Finset.prod_congr rfl
            intro j hj
            exact if_neg (Finset.mem_erase.mp hj).1
          simp [hh, m, mul_assoc]
        _ = ∏ j, ((1 - t) * m j false + t * m j true) := expect_factors t m
        _ = _ := by
          rw [prod_at i (fun j => (1 - t) * m j false + t * m j true)]
          congr 1
          · simp [m, a, h, mul_assoc]
          · apply Finset.prod_congr rfl
            intro j hj
            have hji := (Finset.mem_erase.mp hj).1
            simp [m, hji, h] <;> ring

end DiagonalCondition

namespace BoolDiagonal

open DiagonalCondition

variable {R V : Type} [CommRing R] {r : ℕ}

noncomputable def sample (e : Fin r → Bool) :
    MvPolynomial (V ⊕ Fin r) R →ₐ[R] MvPolynomial V R :=
  aeval (Sum.elim X fun i => if e i then 1 else 0)

noncomputable def bits (d : (V ⊕ Fin r) →₀ ℕ) : Finset (Fin r) := by
  classical
  exact Finset.univ.filter fun i => d (.inr i) ≠ 0

noncomputable def oneMon (d : (V ⊕ Fin r) →₀ ℕ) (a : R) : MvPolynomial V R :=
  sample (fun _ => true) (monomial d a)

theorem sample_monomial (d : (V ⊕ Fin r) →₀ ℕ) (a : R) (e : Fin r → Bool) :
    sample e (monomial d a) =
      if ∀ i ∈ bits d, e i = true then oneMon d a else 0 := by
  classical
  by_cases h : ∀ i ∈ bits d, e i = true
  · rw [if_pos h]
    unfold oneMon sample
    rw [aeval_monomial, aeval_monomial]
    congr 1
    apply Finset.prod_congr rfl
    rintro (v | i) hi
    · rfl
    · have he := h i (by simpa [bits] using Finsupp.mem_support_iff.mp hi)
      simp [he]
  · rw [if_neg h]
    push Not at h
    obtain ⟨i, hi, he⟩ := h
    have hn : d (.inr i) ≠ 0 := by simpa [bits] using hi
    unfold sample
    rw [aeval_monomial]
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hn)
    simp [he, hn]

noncomputable def diagonal (p : MvPolynomial (V ⊕ Fin r) R) :
    Polynomial (MvPolynomial V R) :=
  ∑ d ∈ p.support, Polynomial.monomial (bits d).card (oneMon d (p.coeff d))

theorem diagonal_eq_expect (p : MvPolynomial (V ⊕ Fin r) R) :
    diagonal p =
      expect Polynomial.X (fun e : Fin r → Bool => Polynomial.C (sample e p)) := by
  classical
  symm
  have hm (d : (V ⊕ Fin r) →₀ ℕ) (a : R) :
      expect Polynomial.X (fun e => Polynomial.C (sample e (monomial d a))) =
        Polynomial.monomial (bits d).card (oneMon d a) := by
    calc
      _ = expect Polynomial.X (fun e : Fin r → Bool =>
          (if ∀ i ∈ bits d, e i = true then (1 : Polynomial (MvPolynomial V R)) else 0) *
            Polynomial.C (oneMon d a)) := by
        apply congrArg (expect _)
        funext e
        rw [sample_monomial]
        by_cases he : ∀ i ∈ bits d, e i = true <;> simp [he]
      _ = _ := by
        rw [expect_mul_const, expect_forced, mul_comm, Polynomial.C_mul_X_pow_eq_monomial]
  have hp (e : Fin r → Bool) :
      Polynomial.C (sample e p) =
        ∑ d ∈ p.support, Polynomial.C (sample e (monomial d (p.coeff d))) := by
    rw [← map_sum, ← map_sum]
    exact congrArg Polynomial.C (congrArg (sample e) p.as_sum)
  calc
    _ = expect Polynomial.X (fun e =>
          ∑ d ∈ p.support, Polynomial.C (sample e (monomial d (p.coeff d)))) :=
      congrArg (expect _) (funext hp)
    _ = ∑ d ∈ p.support, expect Polynomial.X
          (fun e => Polynomial.C (sample e (monomial d (p.coeff d)))) :=
      expect_finset_sum _ _ _
    _ = _ := Finset.sum_congr rfl fun d _ => hm d _

end BoolDiagonal



end Problem

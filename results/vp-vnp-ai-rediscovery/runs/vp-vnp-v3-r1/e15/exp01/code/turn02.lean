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

namespace TagSAT
noncomputable section
open Classical

def mask {n : ℕ} (e : Fin n → Bool) : Fin n →₀ ℕ :=
  ∑ i, Finsupp.single i (if e i then 1 else 0)

theorem mask_apply {n : ℕ} (e : Fin n → Bool) (i : Fin n) :
    mask e i = if e i then 1 else 0 := by
  classical
  have aux (s : Finset (Fin n)) :
      (∑ j ∈ s, Finsupp.single j (if e j then 1 else 0 : ℕ)) i =
        if i ∈ s then (if e i then 1 else 0) else 0 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finsupp.add_apply, ih]
      by_cases h : j = i
      · subst j
        simp [hj]
      · simp [Finsupp.single_apply, h, Ne.symm h]
  simpa [mask] using aux Finset.univ

theorem mask_inj {n : ℕ} : Function.Injective (@mask n) := by
  intro e f h
  funext i
  have hi := congrArg (fun d : Fin n →₀ ℕ => d i) h
  simp only [mask_apply] at hi
  cases he : e i <;> cases hf : f i <;> simp_all

theorem tag_product {R : Type} [CommSemiring R] {n : ℕ} (e : Fin n → Bool) :
    (∏ i, (if e i then X i else 1 : MvPolynomial (Fin n) R)) =
      monomial (mask e) 1 := by
  classical
  unfold mask
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    change (1 : MvPolynomial (Fin n) R) = C 1
    simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih]
    cases he : e i with
    | false => simp
    | true =>
      simp only [if_true]
      change monomial (Finsupp.single i 1) (1 : R) * _ = _
      rw [monomial_mul_monomial, one_mul]

theorem tagged_coeff {R : Type} [CommSemiring R] {n : ℕ}
    (w : (Fin n → Bool) → R) (a : Fin n → Bool) :
    (∑ e : Fin n → Bool, monomial (mask e) (w e)).coeff (mask a) = w a := by
  classical
  simp [MvPolynomial.coeff_monomial, mask_inj.eq_iff]

def bit {A : Type} [Zero A] [One A] (b : Bool) : A := if b then 1 else 0

def Accepts {I : Type} {n : ℕ} (v : I → Fin 3 → Fin n) (pat : I → Fin 3 → Bool)
    (z : I → Bool) (e : Fin n → Bool) : Prop :=
  ∀ c, z c = true → ¬ ∀ j, e (v c j) = pat c j

def verifier {A I : Type} [CommRing A] [Fintype I] {n : ℕ}
    (v : I → Fin 3 → Fin n) (pat : I → Fin 3 → Bool)
    (z : I → A) (y x : Fin n → A) : A :=
  (∏ c, (1 - z c * ∏ j, (if pat c j then y (v c j) else 1 - y (v c j)))) *
    ∏ i, (1 - y i + y i * x i)

theorem prod_indicator {A I : Type} [CommMonoidWithZero A] [Fintype I]
    (p : I → Prop) [DecidablePred p] :
    (∏ i, (if p i then (1 : A) else 0)) = if ∀ i, p i then 1 else 0 := by
  classical
  by_cases h : ∀ i, p i
  · simp [h]
  · obtain ⟨i, hi⟩ := Classical.not_forall.mp h
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem verifier_at {F I : Type} [CommRing F] [Fintype I] {n : ℕ}
    (v : I → Fin 3 → Fin n) (pat : I → Fin 3 → Bool)
    (z : I → Bool) (e : Fin n → Bool) :
    verifier v pat (fun c => bit (z c)) (fun i => bit (e i))
        (X : Fin n → MvPolynomial (Fin n) F) =
      monomial (mask e) (if Accepts v pat z e then 1 else 0) := by
  classical
  let A := MvPolynomial (Fin n) F
  have hb (c : I) :
      (∏ j, (if pat c j then bit (e (v c j)) else 1 - bit (e (v c j)) : A)) =
        if ∀ j, e (v c j) = pat c j then 1 else 0 := by
    calc
      _ = ∏ j, (if e (v c j) = pat c j then (1 : A) else 0) := by
        apply Finset.prod_congr rfl
        intro j _
        cases he : e (v c j) <;> cases hp : pat c j <;> simp [bit]
      _ = _ := prod_indicator _
  have hc :
      (∏ c, (1 - (bit (z c) : A) *
        ∏ j, (if pat c j then bit (e (v c j)) else 1 - bit (e (v c j))))) =
        if Accepts v pat z e then 1 else 0 := by
    calc
      _ = ∏ c, (if z c = true → ¬ ∀ j, e (v c j) = pat c j then (1 : A) else 0) := by
        apply Finset.prod_congr rfl
        intro c _
        rw [hb]
        by_cases h : ∀ j, e (v c j) = pat c j <;> cases hz : z c <;> simp [bit, h]
      _ = _ := prod_indicator _
  have ht :
      (∏ i, (1 - (bit (e i) : A) + bit (e i) * X i)) = monomial (mask e) 1 := by
    rw [← tag_product]
    apply Finset.prod_congr rfl
    intro i _
    cases he : e i <;> simp [bit]
  unfold verifier
  rw [hc, ht]
  by_cases h : Accepts v pat z e <;> simp [h, A]

theorem verifier_coeff {F I : Type} [CommRing F] [Fintype I] {n : ℕ}
    (v : I → Fin 3 → Fin n) (pat : I → Fin 3 → Bool)
    (z : I → Bool) (a : Fin n → Bool) :
    (∑ e : Fin n → Bool, verifier v pat (fun c => bit (z c)) (fun i => bit (e i))
      (X : Fin n → MvPolynomial (Fin n) F)).coeff (mask a) =
      if Accepts v pat z a then 1 else 0 := by
  classical
  simp only [verifier_at]
  exact tagged_coeff _ _

end
end TagSAT



end Problem

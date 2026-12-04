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

def wickShift {I A : Type} [DecidableEq I] [CommRing A]
    (p : I → A) (i : I) : I → A :=
  fun k => p k + if i = k then 1 else 0

theorem wickShift_comm {I A : Type} [DecidableEq I] [CommRing A]
    (p : I → A) (i j : I) :
    wickShift (wickShift p i) j = wickShift (wickShift p j) i := by
  funext k
  exact add_right_comm _ _ _

theorem wickShift_twice {I A : Type} [DecidableEq I] [CommRing A] [CharP A 2]
    (p : I → A) (i : I) : wickShift (wickShift p i) i = p := by
  funext k
  by_cases h : i = k <;> simp [wickShift, h, add_assoc, CharTwo.add_self_eq_zero]

noncomputable def wickMoment {I A : Type} [Fintype I] [DecidableEq I] [CommRing A] :
    List (I → A) → (I → A) → A
  | [], p => by classical exact if p = 0 then 1 else 0
  | b :: l, p => ∑ j, b j * wickMoment l (wickShift p j)

def wickHoles {B : Type} : List B → List (B × List B)
  | [] => []
  | b :: l => (b, l) :: (wickHoles l).map (fun q => (q.1, b :: q.2))

theorem wickSwap {B I A : Type} [Fintype I] [AddCommMonoid A]
    (l : List B) (f : B → I → A) :
    (l.map (fun q => ∑ i, f q i)).sum = ∑ i, (l.map (fun q => f q i)).sum := by
  induction l with
  | nil => simp
  | cons q l ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

theorem wickListMul {B A : Type} [CommRing A] (l : List B) (a : A) (f : B → A) :
    (l.map (fun q => a * f q)).sum = a * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons q l ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]

noncomputable def wickHit {I A : Type} [Fintype I] [DecidableEq I] [CommRing A]
    (i : I) (l : List (I → A)) (p : I → A) : A :=
  ((wickHoles l).map (fun q => q.1 i * wickMoment q.2 p)).sum

theorem wickHit_cons {I A : Type} [Fintype I] [DecidableEq I] [CommRing A]
    (i : I) (b : I → A) (l : List (I → A)) (p : I → A) :
    wickHit i (b :: l) p =
      b i * wickMoment l p + ∑ j, b j * wickHit i l (wickShift p j) := by
  have aux (q : (I → A) × List (I → A)) :
      q.1 i * (∑ j, b j * wickMoment q.2 (wickShift p j)) =
        ∑ j, b j * (q.1 i * wickMoment q.2 (wickShift p j)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  simp only [wickHit, wickHoles, List.map_cons, List.map_map, List.sum_cons]
  apply congrArg (b i * wickMoment l p + ·)
  change ((wickHoles l).map (fun q =>
    q.1 i * (∑ j, b j * wickMoment q.2 (wickShift p j)))).sum = _
  simp only [aux]
  rw [wickSwap]
  exact Finset.sum_congr rfl fun j _ =>
    wickListMul (wickHoles l) (b j) (fun q => q.1 i * wickMoment q.2 (wickShift p j))

theorem wickHit_eq {I A : Type} [Fintype I] [DecidableEq I] [CommRing A] [CharP A 2]
    (i : I) (l : List (I → A)) (p : I → A) :
    wickHit i l p = (1 + p i) * wickMoment l (wickShift p i) := by
  classical
  induction l generalizing p with
  | nil =>
    change (0 : A) = (1 + p i) * (if wickShift p i = 0 then 1 else 0)
    split_ifs with h
    · have he : p i + 1 = 0 := by simpa [wickShift] using congrFun h i
      rw [add_comm 1 (p i), he, zero_mul]
    · rw [mul_zero]
  | cons b l ih =>
    have term (j : I) :
        b j * ((1 + wickShift p j i) * wickMoment l (wickShift (wickShift p j) i)) =
          (1 + p i) * (b j * wickMoment l (wickShift (wickShift p i) j)) +
            (if j = i then b i * wickMoment l p else 0) := by
      by_cases h : j = i
      · subst j
        simp only [wickShift_twice]
        simp only [wickShift, if_pos rfl]
        ring
      · rw [wickShift_comm p j i]
        have hc : wickShift p j i = p i := by simp [wickShift, h]
        rw [hc, if_neg h, add_zero]
        ring
    rw [wickHit_cons]
    simp only [ih]
    change b i * wickMoment l p +
      (∑ j, b j * ((1 + wickShift p j i) * wickMoment l (wickShift (wickShift p j) i))) =
      (1 + p i) * ∑ j, b j * wickMoment l (wickShift (wickShift p i) j)
    have hδ : (∑ j : I, if j = i then b i * wickMoment l p else 0) =
        b i * wickMoment l p := by simp
    simp only [term, Finset.sum_add_distrib, hδ, ← Finset.mul_sum]
    rw [add_left_comm, CharTwo.add_self_eq_zero, add_zero]

theorem wick_weighted_laplace {I A : Type} [Fintype I] [DecidableEq I]
    [CommRing A] [CharP A 2] (a : I → A) (l : List (I → A)) :
    wickMoment (a :: l) 0 = ((wickHoles l).map (fun q =>
      (∑ i, a i * q.1 i) * wickMoment q.2 0)).sum := by
  have hh (i : I) : wickHit i l 0 = wickMoment l (wickShift 0 i) := by
    simpa using wickHit_eq i l (0 : I → A)
  have th (q : (I → A) × List (I → A)) :
      (∑ i, a i * q.1 i) * wickMoment q.2 0 =
        ∑ i, a i * (q.1 i * wickMoment q.2 0) := by
    simp only [Finset.sum_mul, mul_assoc]
  symm
  simp only [th]
  rw [wickSwap]
  change (∑ i, ((wickHoles l).map
    (fun q => a i * (q.1 i * wickMoment q.2 0))).sum) =
      ∑ i, a i * wickMoment l (wickShift 0 i)
  apply Finset.sum_congr rfl
  intro i _
  rw [wickListMul]
  exact congrArg (a i * ·) (hh i)



end Problem

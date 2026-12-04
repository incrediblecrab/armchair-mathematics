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

namespace LowSpan

variable {F V : Type} [CommSemiring F]
local notation "A" => MvPolynomial V F

def Have (l : ℕ → A) (m : ℕ) : Set A := {p | ∃ i < m, l i = p}

inductive Ready (S : Set A) : A → Prop where
  | var (v : V) : Ready S (X v)
  | scalar (a : F) : Ready S (C a)
  | add {p q : A} : p ∈ S → q ∈ S → Ready S (p + q)
  | mul {p q : A} : p ∈ S → q ∈ S → Ready S (p * q)

def Good (l : ℕ → A) (m : ℕ) : Prop :=
  ∀ i < m, Ready (Have l i) (l i)

theorem ready_mono {S T : Set A} (h : S ⊆ T) {p : A}
    (hp : Ready S p) : Ready T p := by
  cases hp with
  | var v => exact .var v
  | scalar a => exact .scalar a
  | add h₁ h₂ => exact .add (h h₁) (h h₂)
  | mul h₁ h₂ => exact .mul (h h₁) (h h₂)

theorem ready_iff {l : ℕ → A} {k : ℕ} {p : A} :
    Ready (Have l k) p ↔
      (∃ v : V, p = X v) ∨ (∃ a : F, p = C a) ∨
      (∃ i < k, ∃ j < k, p = l i + l j) ∨
      (∃ i < k, ∃ j < k, p = l i * l j) := by
  constructor
  · intro h
    cases h with
    | var v => exact Or.inl ⟨v, rfl⟩
    | scalar a => exact Or.inr (Or.inl ⟨a, rfl⟩)
    | add hp hq =>
      obtain ⟨i, hi, ei⟩ := hp
      obtain ⟨j, hj, ej⟩ := hq
      exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, (congrArg₂ (· + ·) ei ej).symm⟩))
    | mul hp hq =>
      obtain ⟨i, hi, ei⟩ := hp
      obtain ⟨j, hj, ej⟩ := hq
      exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, (congrArg₂ (· * ·) ei ej).symm⟩))
  · rintro (⟨v, rfl⟩ | ⟨a, rfl⟩ | ⟨i, hi, j, hj, rfl⟩ | ⟨i, hi, j, hj, rfl⟩)
    · exact .var v
    · exact .scalar a
    · exact .add ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩
    · exact .mul ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩

def extend (l : ℕ → A) (m : ℕ) (p : A) (i : ℕ) : A :=
  if i < m then l i else p

theorem have_extend (l : ℕ → A) (m : ℕ) (p : A) {i : ℕ} (hi : i ≤ m) :
    Have l i ⊆ Have (extend l m p) i := by
  rintro q ⟨j, hj, ej⟩
  exact ⟨j, hj, by simpa only [extend, if_pos (hj.trans_le hi)] using ej⟩

/-- Add at most `b` gates to a prefix providing `S`, retaining the prefix's
available values and making every member of `T` available simultaneously. -/
def Make (S T : Set A) (b : ℕ) : Prop :=
  ∀ (l : ℕ → A) (m : ℕ), Good l m → S ⊆ Have l m →
    ∃ (L : ℕ → A) (M : ℕ), M ≤ m + b ∧ Good L M ∧
      Have l m ⊆ Have L M ∧ T ⊆ Have L M

theorem make_known {S T : Set A} (h : T ⊆ S) : Make S T 0 := by
  intro l m hl hs
  exact ⟨l, m, by omega, hl, fun _ hx => hx, h.trans hs⟩

theorem make_mono {S S' T T' : Set A} {b b' : ℕ} (h : Make S T b)
    (hs : S ⊆ S') (ht : T' ⊆ T) (hb : b ≤ b') : Make S' T' b' := by
  intro l m hl hS
  obtain ⟨L, M, hM, hL, hold, hnew⟩ := h l m hl (hs.trans hS)
  exact ⟨L, M, by omega, hL, hold, ht.trans hnew⟩

theorem make_then {S T U : Set A} {b c : ℕ}
    (h : Make S T b) (g : Make T U c) : Make S U (b + c) := by
  intro l m hl hs
  obtain ⟨L, M, hM, hL, h₁, ht⟩ := h l m hl hs
  obtain ⟨L', M', hM', hL', h₂, hu⟩ := g L M hL ht
  exact ⟨L', M', by omega, hL', h₁.trans h₂, hu⟩

theorem make_join {S T U : Set A} {b c : ℕ}
    (h : Make S T b) (g : Make S U c) : Make S (T ∪ U) (b + c) := by
  intro l m hl hs
  obtain ⟨L, M, hM, hL, h₁, ht⟩ := h l m hl hs
  obtain ⟨L', M', hM', hL', h₂, hu⟩ := g L M hL (hs.trans h₁)
  exact ⟨L', M', by omega, hL', h₁.trans h₂, Set.union_subset (ht.trans h₂) hu⟩

theorem make_gate {S : Set A} {p : A} (hp : Ready S p) : Make S {p} 1 := by
  intro l m hl hs
  let L := extend l m p
  have hm : L m = p := by simp [L, extend]
  have hkeep : Have l m ⊆ Have L m := have_extend l m p le_rfl
  refine ⟨L, m + 1, le_rfl, ?_, ?_, ?_⟩
  · intro i hi
    by_cases him : i < m
    · have he : L i = l i := if_pos him
      rw [he]
      exact ready_mono (have_extend l m p him.le) (hl i him)
    · obtain rfl : i = m := by omega
      rw [hm]
      exact ready_mono (hs.trans hkeep) hp
  · intro q hq
    obtain ⟨j, hj, ej⟩ := hkeep hq
    exact ⟨j, by omega, ej⟩
  · rintro q hq
    have eqp : q = p := Set.mem_singleton_iff.mp hq
    exact ⟨m, by omega, hm.trans eqp.symm⟩

theorem finish {p : A} {b : ℕ} (h : Make ∅ {p} b) : Computes p b := by
  obtain ⟨l, m, hmb, hl, _, hp⟩ :=
    h (fun _ => 0) 0 (by intro i hi; omega) (Set.empty_subset _)
  obtain ⟨i, hi, ei⟩ := hp (Set.mem_singleton p)
  let L := extend l m (C 0)
  refine ⟨L, ?_, i, by omega, ?_⟩
  · intro j _
    apply ready_iff.mp
    by_cases hj : j < m
    · have he : L j = l j := if_pos hj
      rw [he]
      exact ready_mono (have_extend l m (C 0) hj.le) (hl j hj)
    · have he : L j = C 0 := if_neg hj
      rw [he]
      exact .scalar 0
  · simpa only [L, extend, if_pos hi] using ei

end LowSpan



end Problem

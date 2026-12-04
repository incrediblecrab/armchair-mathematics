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

inductive TagExpr (F V : Type) where
  | lit (c : F)
  | atom (v : V)
  | plus (p q : TagExpr F V)
  | times (p q : TagExpr F V)

inductive TagTree (F V : Type) where
  | tip (w : F ⊕ V)
  | pick (right : Bool) (t : TagTree F V)
  | fork (t u : TagTree F V)

def tagConst {F V : Type} [CommSemiring F] : TagExpr F V → F
  | .lit c => c
  | .atom _ => 0
  | .plus p q => tagConst p + tagConst q
  | .times p q => tagConst p * tagConst q

def tagPairs {F V : Type} (l r : List (TagTree F V)) : List (TagTree F V) :=
  l.flatMap fun t => r.map (TagTree.fork t)

-- Zero-degree subtrees are single scalar occurrences, not expanded circuits.
-- Both addition choices survive even when the predecessors are identical.
def tagTrees {F V : Type} [CommSemiring F] :
    TagExpr F V → ℕ → List (TagTree F V)
  | .lit c, 0 => [.tip (.inl c)]
  | .lit _, _+1 => []
  | .atom _, 0 => [.tip (.inl 0)]
  | .atom v, 1 => [.tip (.inr v)]
  | .atom _, _+2 => []
  | .plus p q, 0 => [.tip (.inl (tagConst p + tagConst q))]
  | .plus p q, k+1 =>
      ((tagTrees p (k+1)).map (TagTree.pick false)) ++
      ((tagTrees q (k+1)).map (TagTree.pick true))
  | .times p q, 0 => [.tip (.inl (tagConst p * tagConst q))]
  | .times p q, k+1 =>
      (List.range (k+2)).flatMap fun i =>
        tagPairs (tagTrees p i) (tagTrees q (k+1-i))

def tagWeight {F V R : Type} [CommSemiring F] [CommSemiring R]
    (h : F →+* R) (x : V → R) : TagTree F V → R
  | .tip (.inl c) => h c
  | .tip (.inr v) => x v
  | .pick _ t => tagWeight h x t
  | .fork t u => tagWeight h x t * tagWeight h x u

def tagFold {A R : Type} [AddMonoid R] (w : A → R) : List A → R
  | [] => 0
  | a :: l => w a + tagFold w l

theorem tagFold_append {A R : Type} [AddMonoid R] (w : A → R) (l r : List A) :
    tagFold w (l ++ r) = tagFold w l + tagFold w r := by
  induction l with
  | nil => simp [tagFold]
  | cons a l ih => simp [tagFold, ih, add_assoc]

theorem tagFold_map {A B R : Type} [AddMonoid R] (w : B → R) (f : A → B) (l : List A) :
    tagFold w (l.map f) = tagFold (fun a => w (f a)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [tagFold, ih]

theorem tagFold_flatMap {A B R : Type} [AddMonoid R] (w : B → R)
    (f : A → List B) (l : List A) :
    tagFold w (l.flatMap f) = tagFold (fun a => tagFold w (f a)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [tagFold, tagFold_append, ih]

theorem tagFold_scaleL {A R : Type} [CommSemiring R] (c : R) (w : A → R) (l : List A) :
    tagFold (fun a => c * w a) l = c * tagFold w l := by
  induction l with
  | nil => simp [tagFold]
  | cons a l ih => simp [tagFold, ih, mul_add]

theorem tagFold_scaleR {A R : Type} [CommSemiring R] (c : R) (w : A → R) (l : List A) :
    tagFold (fun a => w a * c) l = tagFold w l * c := by
  induction l with
  | nil => simp [tagFold]
  | cons a l ih => simp [tagFold, ih, add_mul]

theorem tagFold_pairs {F V R : Type} [CommSemiring F] [CommSemiring R]
    (h : F →+* R) (x : V → R) (l r : List (TagTree F V)) :
    tagFold (tagWeight h x) (tagPairs l r) =
      tagFold (tagWeight h x) l * tagFold (tagWeight h x) r := by
  simp only [tagPairs, tagFold_flatMap, tagFold_map, tagWeight, tagFold_scaleL, tagFold_scaleR]

theorem tagFold_range {R : Type} [AddCommMonoid R] (w : ℕ → R) (n : ℕ) :
    tagFold w (List.range n) = ∑ i ∈ Finset.range n, w i := by
  induction n with
  | zero => simp [tagFold]
  | succ n ih =>
    rw [List.range_succ, tagFold_append, ih, Finset.sum_range_succ]
    simp [tagFold]

noncomputable def tagSeries {F V R : Type} [CommSemiring F] [CommSemiring R]
    (h : F →+* R) (x : V → R) : TagExpr F V → Polynomial R
  | .lit c => Polynomial.C (h c)
  | .atom v => Polynomial.C (x v) * Polynomial.X
  | .plus p q => tagSeries h x p + tagSeries h x q
  | .times p q => tagSeries h x p * tagSeries h x q

theorem tagSeries_zero {F V R : Type} [CommSemiring F] [CommSemiring R]
    (h : F →+* R) (x : V → R) (p : TagExpr F V) :
    (tagSeries h x p).coeff 0 = h (tagConst p) := by
  induction p with
  | lit c => simp [tagSeries, tagConst]
  | atom v => simp [tagSeries, tagConst]
  | plus p q hp hq => simp [tagSeries, tagConst, hp, hq]
  | times p q hp hq => simp [tagSeries, tagConst, Polynomial.coeff_mul, hp, hq]

theorem tagTrees_zero {F V : Type} [CommSemiring F] (p : TagExpr F V) :
    tagTrees p 0 = [.tip (.inl (tagConst p))] := by
  cases p <;> rfl

-- x may already specialize each Boolean witness to 0 or 1 in the target ring.
theorem tagTrees_weighted_coeff {F V R : Type} [CommSemiring F] [CommSemiring R]
    (h : F →+* R) (x : V → R) (p : TagExpr F V) (k : ℕ) :
    tagFold (tagWeight h x) (tagTrees p k) = (tagSeries h x p).coeff k := by
  induction p generalizing k with
  | lit c =>
    cases k <;> simp [tagTrees, tagFold, tagWeight, tagSeries, Polynomial.coeff_C]
  | atom v =>
    cases k with
    | zero => simp [tagTrees, tagFold, tagWeight, tagSeries]
    | succ k =>
      cases k <;> simp [tagTrees, tagFold, tagWeight, tagSeries, Polynomial.coeff_C_mul,
        Polynomial.coeff_X]
  | plus p q hp hq =>
    cases k with
    | zero => rw [tagTrees_zero, tagSeries_zero]; simp [tagFold, tagWeight]
    | succ k =>
      simp only [tagTrees, tagFold_append, tagFold_map, tagWeight, hp, hq, tagSeries,
        Polynomial.coeff_add]
  | times p q hp hq =>
    cases k with
    | zero => rw [tagTrees_zero, tagSeries_zero]; simp [tagFold, tagWeight]
    | succ k =>
      simp only [tagTrees, tagFold_flatMap, tagFold_pairs, tagFold_range, hp, hq, tagSeries,
        Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ]



end Problem

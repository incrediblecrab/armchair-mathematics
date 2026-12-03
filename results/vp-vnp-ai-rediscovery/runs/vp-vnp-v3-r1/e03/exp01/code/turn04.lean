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

noncomputable def boolSum {F V : Type} [CommSemiring F] {r : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) F) : MvPolynomial V F :=
  ∑ e : Fin r → Bool, aeval (Sum.elim X fun i => if e i then 1 else 0) p

structure BudgetVerifier (F : Type) [CommSemiring F] (m : ℕ) where
  vars : Type
  [fin : Fintype vars]
  bits : ℕ
  poly : MvPolynomial (vars ⊕ Fin bits) F
  card_le : Fintype.card (vars ⊕ Fin bits) ≤ m
  degree_le : poly.totalDegree ≤ m
  circuit : Computes poly m

attribute [instance] BudgetVerifier.fin

def B (F : Type) [CommSemiring F] (m s : ℕ) : Prop :=
  ∀ v : BudgetVerifier F m, Computes (boolSum v.poly) s

theorem boolSum_rename {R V W : Type} [CommSemiring R] {r : ℕ}
    (h : V → W) (p : MvPolynomial (V ⊕ Fin r) R) :
    boolSum (rename (Sum.map h id) p) = rename h (boolSum p) := by
  classical
  unfold boolSum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro e _
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p w hp =>
    cases w with
    | inl v => simp [hp]
    | inr i => cases hi : e i <;> simp [hi, hp]

theorem boolSum_map {R S V : Type} [CommSemiring R] [CommSemiring S] {r : ℕ}
    (φ : R →+* S) (p : MvPolynomial (V ⊕ Fin r) R) :
    boolSum (MvPolynomial.map φ p) = MvPolynomial.map φ (boolSum p) := by
  classical
  unfold boolSum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro e _
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p w hp =>
    cases w with
    | inl v => simp [hp]
    | inr i => cases hi : e i <;> simp [hi, hp]

def finiteBudget (F : Type) [CommSemiring F] (m s : ℕ) : Prop :=
  ∀ u r : Fin (m+1), u.val + r.val ≤ m →
    ∀ p : MvPolynomial (Fin u.val ⊕ Fin r.val) F,
      p.totalDegree ≤ m → Computes p m → Computes (boolSum p) s

theorem budget_iff_finite (F : Type) [CommSemiring F] (m s : ℕ) :
    B F m s ↔ finiteBudget F m s := by
  classical
  constructor
  · intro h u r hc p hd hp
    exact h { vars := Fin u.val, bits := r.val, poly := p,
              card_le := by simpa using hc, degree_le := hd, circuit := hp }
  · intro h w
    have hc : Fintype.card w.vars + w.bits ≤ m := by simpa using w.card_le
    let e := Fintype.equivFin w.vars
    let u : Fin (m+1) := ⟨Fintype.card w.vars, by omega⟩
    let r : Fin (m+1) := ⟨w.bits, by omega⟩
    let ι := Sum.map (⇑e) (id : Fin w.bits → Fin w.bits)
    have hout := h u r hc (rename ι w.poly)
      ((totalDegree_rename_le _ _).trans w.degree_le) (computes_rename _ w.circuit)
    change Computes (boolSum (rename (Sum.map (⇑e) id) w.poly)) s at hout
    rw [boolSum_rename] at hout
    have back (p : MvPolynomial w.vars F) : rename (⇑e.symm) (rename (⇑e) p) = p := by
      induction p using MvPolynomial.induction_on <;> simp_all
    simpa only [back] using computes_rename (⇑e.symm) hout

theorem mapped_degree_test {R S V : Type} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (p : MvPolynomial V R) (m : ℕ) :
    (MvPolynomial.map φ p).totalDegree ≤ m ↔
      ∀ d : {d // d ∈ p.support ∧ m < d.sum (fun _ n => n)}, φ (p.coeff d.val) = 0 := by
  classical
  constructor
  · intro h ⟨d, hd, hbig⟩
    by_contra hn
    have hmem : d ∈ (MvPolynomial.map φ p).support := mem_support_iff.mpr (by simpa using hn)
    exact (Nat.not_le_of_lt hbig) ((le_totalDegree hmem).trans h)
  · intro h
    apply Finset.sup_le
    intro d hd
    by_contra! hbig
    have hne := mem_support_iff.mp hd
    rw [coeff_map] at hne
    have hmem : d ∈ p.support := mem_support_iff.mpr (fun hz => hne (by simp [hz]))
    exact hne (h ⟨d,hmem,hbig⟩)

theorem mapped_eq_test {R S F V : Type} [CommSemiring R] [CommSemiring S] [CommSemiring F]
    (φ : R →+* F) (ψ : S →+* F) (p : MvPolynomial V R) (q : MvPolynomial V S) :
    MvPolynomial.map φ p = MvPolynomial.map ψ q ↔
      ∀ d : {d // d ∈ p.support ∨ d ∈ q.support}, φ (p.coeff d.val) = ψ (q.coeff d.val) := by
  classical
  constructor
  · intro h d
    simpa only [coeff_map] using congrArg (fun z : MvPolynomial V F => z.coeff d.val) h
  · intro h
    apply MvPolynomial.ext
    intro d
    rw [coeff_map, coeff_map]
    by_cases hd : d ∈ p.support ∨ d ∈ q.support
    · exact h ⟨d,hd⟩
    · have hp : p.coeff d = 0 := not_not.mp (fun hn => hd (Or.inl (mem_support_iff.mpr hn)))
      have hq : q.coeff d = 0 := not_not.mp (fun hn => hd (Or.inr (mem_support_iff.mpr hn)))
      simp [hp, hq]

open FirstOrder
#check Language.Formula.iAlls
#check Language.Formula.iExs
#check Language.Formula.realize_iAlls
#check Language.Formula.realize_iExs
#check Language.BoundedFormula.alls
#check Language.BoundedFormula.exs
#check Language.BoundedFormula.realize_iInf
#check Language.BoundedFormula.realize_iSup
#check Language.Formula.realize_iInf
#check Language.Formula.realize_iSup
#check Language.Formula.realize_relabel
#check Language.Sentence.Realize
#check Language.Term.realize_var
#check Language.Term.realize_add
#check Language.Term.realize_mul
#check Language.Term.realize_one
#check Language.Term.realize_zero
#synth One (Language.ring.Term ℕ)
#synth Add (Language.ring.Term ℕ)
#check MvPolynomial.eval₂Hom
#check MvPolynomial.eval₂Hom_X
#check MvPolynomial.eval₂Hom_C



end Problem

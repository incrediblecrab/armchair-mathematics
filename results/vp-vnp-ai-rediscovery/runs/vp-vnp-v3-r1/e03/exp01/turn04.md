```lean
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
```

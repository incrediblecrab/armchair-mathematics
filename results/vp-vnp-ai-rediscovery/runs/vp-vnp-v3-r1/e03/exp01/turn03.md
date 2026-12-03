```lean
inductive GateOp (V : Type) (k : ℕ) where
  | var (v : V)
  | scalar
  | plus (i j : Fin k)
  | times (i j : Fin k)
  deriving Fintype, DecidableEq

abbrev Layout (V : Type) (s : ℕ) := ((k : Fin s) → GateOp V k.val) × Fin s

def GateOp.act {V A : Type} [CommSemiring A] {k : ℕ}
    (g : GateOp V k) (x : V → A) (c : A) (prev : Fin k → A) : A :=
  match g with
  | .var v => x v
  | .scalar => c
  | .plus i j => prev i + prev j
  | .times i j => prev i * prev j

def layoutRun {V A : Type} [CommSemiring A] {s : ℕ}
    (D : (k : Fin s) → GateOp V k.val) (x : V → A) (c : Fin s → A) (k : Fin s) : A :=
  (D k).act x (c k) (fun i => layoutRun D x c ⟨i.val, i.isLt.trans k.isLt⟩)
termination_by k.val

theorem layoutRun_unique {V A : Type} [CommSemiring A] {s : ℕ}
    (D : (k : Fin s) → GateOp V k.val) (x : V → A) (c l : Fin s → A)
    (hl : ∀ k, l k = (D k).act x (c k) (fun i => l ⟨i.val, i.isLt.trans k.isLt⟩))
    (k : Fin s) : layoutRun D x c k = l k := by
  rw [layoutRun, hl k]
  exact congrArg ((D k).act x (c k)) (funext fun i =>
    layoutRun_unique D x c l hl ⟨i.val, i.isLt.trans k.isLt⟩)
termination_by k.val

theorem layoutRun_map {V A A' : Type} [CommSemiring A] [CommSemiring A'] {s : ℕ}
    (D : (k : Fin s) → GateOp V k.val) (x : V → A) (c : Fin s → A)
    (φ : A →+* A') (k : Fin s) :
    layoutRun D (fun v => φ (x v)) (fun j => φ (c j)) k = φ (layoutRun D x c k) := by
  apply layoutRun_unique D _ _ (fun j => φ (layoutRun D x c j))
  intro j
  rw [layoutRun]
  cases D j <;> simp [GateOp.act]

noncomputable def layoutPoly {V F : Type} [CommSemiring F] {s : ℕ}
    (D : Layout V s) (c : Fin s → F) : MvPolynomial V F :=
  layoutRun D.1 X (fun i => C (c i)) D.2

theorem computes_iff_layout {V F : Type} [CommSemiring F] {s : ℕ}
    (p : MvPolynomial V F) :
    Computes p s ↔ ∃ (D : Layout V s) (c : Fin s → F), layoutPoly D c = p := by
  classical
  constructor
  · rintro ⟨l, hl, o, ho, hout⟩
    have hex (k : Fin s) : ∃ (g : GateOp V k.val) (a : F),
        l k = g.act X (C a) (fun i => l i.val) := by
      rcases hl k k.isLt with ⟨v, h⟩ | ⟨a, h⟩ | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩
      · exact ⟨.var v, 0, h⟩
      · exact ⟨.scalar, a, h⟩
      · exact ⟨.plus ⟨i,hi⟩ ⟨j,hj⟩, 0, h⟩
      · exact ⟨.times ⟨i,hi⟩ ⟨j,hj⟩, 0, h⟩
    choose D c h using hex
    exact ⟨⟨D, ⟨o,ho⟩⟩, c, (layoutRun_unique D X (fun i => C (c i))
      (fun i => l i.val) h ⟨o,ho⟩).trans hout⟩
  · rintro ⟨⟨D,o⟩, c, hout⟩
    let l (i : ℕ) : MvPolynomial V F :=
      if h : i < s then layoutRun D X (fun j => C (c j)) ⟨i,h⟩ else 0
    have hl (k : Fin s) : l k.val = layoutRun D X (fun j => C (c j)) k :=
      dif_pos k.isLt
    have step (k : Fin s) : l k.val = (D k).act X (C (c k)) (fun i => l i.val) := by
      rw [hl, layoutRun]
      exact congrArg ((D k).act X (C (c k))) (funext fun i =>
        (hl ⟨i.val,i.isLt.trans k.isLt⟩).symm)
    refine ⟨l, ?_, o.val, o.isLt, (hl o).trans hout⟩
    intro i hi
    have h := step ⟨i,hi⟩
    cases hg : D ⟨i,hi⟩ with
    | var v => exact Or.inl ⟨v, by simpa [hg, GateOp.act] using h⟩
    | scalar => exact Or.inr (Or.inl ⟨_, by simpa [hg, GateOp.act] using h⟩)
    | plus j k => exact Or.inr (Or.inr (Or.inl ⟨j.val,j.isLt,k.val,k.isLt,
        by simpa [hg, GateOp.act] using h⟩))
    | times j k => exact Or.inr (Or.inr (Or.inr ⟨j.val,j.isLt,k.val,k.isLt,
        by simpa [hg, GateOp.act] using h⟩))

#check MvPolynomial.as_sum
#check MvPolynomial.totalDegree
#check MvPolynomial.mem_support_iff
#check MvPolynomial.coeff_map
#check MvPolynomial.map_monomial
#check MvPolynomial.aeval_monomial
#check MvPolynomial.eval₂Hom
#check MvPolynomial.totalDegree_le_iff
#check MvPolynomial.totalDegree_rename_le
#check FirstOrder.Language.ring
#check FirstOrder.Language.BoundedFormula.iInf
#check FirstOrder.Language.BoundedFormula.iSup
#check FirstOrder.Language.BoundedFormula.all
#check FirstOrder.Language.Term.equal
```

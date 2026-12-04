```lean
namespace BudgetQE

inductive Gate (V : Type) (n : ℕ) where
  | var (v : V)
  | scalar
  | add (i j : Fin n)
  | mul (i j : Fin n)
  deriving Fintype

abbrev Shape (V : Type) (s : ℕ) := (i : Fin s) → Gate V i.val

def prior {s : ℕ} (i : Fin s) (j : Fin i.val) : Fin s :=
  ⟨j.val, j.isLt.trans i.isLt⟩

def Gate.act {V R : Type} [CommSemiring R] {n : ℕ}
    (g : Gate V n) (x : V → R) (c : R) (a : Fin n → R) : R :=
  match g with
  | .var v => x v
  | .scalar => c
  | .add i j => a i + a j
  | .mul i j => a i * a j

def run {V R : Type} [CommSemiring R] {s : ℕ}
    (x : V → R) (c : Fin s → R) (sh : Shape V s) (i : Fin s) : R :=
  (sh i).act x (c i) (fun j => run x c sh (prior i j))
termination_by i.val
decreasing_by exact j.isLt

theorem run_step {V R : Type} [CommSemiring R] {s : ℕ}
    (x : V → R) (c : Fin s → R) (sh : Shape V s) (i : Fin s) :
    run x c sh i = (sh i).act x (c i) (fun j => run x c sh (prior i j)) := by
  rw [run]

theorem run_unique {V R : Type} [CommSemiring R] {s : ℕ}
    (x : V → R) (c : Fin s → R) (sh : Shape V s) (l : Fin s → R)
    (hl : ∀ i, l i = (sh i).act x (c i) (fun j => l (prior i j))) (i : Fin s) :
    run x c sh i = l i := by
  calc
    _ = (sh i).act x (c i) (fun j => run x c sh (prior i j)) := run_step .. 
    _ = (sh i).act x (c i) (fun j => l (prior i j)) :=
      congrArg ((sh i).act x (c i))
        (funext fun j => run_unique x c sh l hl (prior i j))
    _ = l i := (hl i).symm
termination_by i.val
decreasing_by exact j.isLt

theorem computes_iff_run {V F : Type} [CommSemiring F] {s : ℕ}
    (p : MvPolynomial V F) :
    Computes p s ↔ ∃ (sh : Shape V s) (o : Fin s) (c : Fin s → F),
      run X (fun i => C (c i)) sh o = p := by
  classical
  constructor
  · rintro ⟨l, hl, o, ho, hp⟩
    have hex (i : Fin s) : ∃ (g : Gate V i.val) (a : F),
        l i = g.act X (C a) (fun j => l j.val) := by
      rcases hl i.val i.isLt with ⟨v, h⟩ | ⟨a, h⟩ |
        ⟨j, hj, k, hk, h⟩ | ⟨j, hj, k, hk, h⟩
      · exact ⟨.var v, 0, h⟩
      · exact ⟨.scalar, a, h⟩
      · exact ⟨.add ⟨j, hj⟩ ⟨k, hk⟩, 0, h⟩
      · exact ⟨.mul ⟨j, hj⟩ ⟨k, hk⟩, 0, h⟩
    choose sh c hc using hex
    exact ⟨sh, ⟨o, ho⟩, c,
      (run_unique X (fun i => C (c i)) sh (fun i => l i.val) hc ⟨o, ho⟩).trans hp⟩
  · rintro ⟨sh, o, c, hp⟩
    let a := run (X : V → MvPolynomial V F) (fun i => C (c i)) sh
    let l (k : ℕ) := if h : k < s then a ⟨k, h⟩ else 0
    have hl (i : Fin s) : l i.val = a i := by simp [l, i.isLt]
    refine ⟨l, ?_, o.val, o.isLt, (hl o).trans hp⟩
    intro k hk
    let i : Fin s := ⟨k, hk⟩
    have ht : l k = (sh i).act X (C (c i)) (fun j => l j.val) := by
      calc
        _ = a i := hl i
        _ = (sh i).act X (C (c i)) (fun j => a (prior i j)) := run_step ..
        _ = _ := congrArg ((sh i).act X (C (c i)))
          (funext fun j => (hl (prior i j)).symm)
    cases h : sh i with
    | var v => exact Or.inl ⟨v, by simpa [h, Gate.act] using ht⟩
    | scalar => exact Or.inr (Or.inl ⟨c i, by simpa [h, Gate.act] using ht⟩)
    | add j z =>
      exact Or.inr (Or.inr (Or.inl
        ⟨j.val, j.isLt, z.val, z.isLt, by simpa [h, Gate.act] using ht⟩))
    | mul j z =>
      exact Or.inr (Or.inr (Or.inr
        ⟨j.val, j.isLt, z.val, z.isLt, by simpa [h, Gate.act] using ht⟩))

end BudgetQE
```

```lean
namespace RootSplit

abbrev I (n : ℕ) := Fin (n + 1)
abbrev S (n : ℕ) := Option (Option (I n))
abbrev E (n : ℕ) := Option (Option (Fin n))

def tail {n : ℕ} : E n → S n
  | none => none
  | some none => some (some (Fin.last n))
  | some (some i) => some (some i.castSucc)

def head {n : ℕ} : E n → S n
  | none => some (some 0)
  | some none => some none
  | some (some i) => some (some i.succ)

noncomputable def pathPoly (R : Type) [CommSemiring R] (n : ℕ) :
    MvPolynomial (S n × S n) R :=
  ∑ σ : Equiv.Perm (S n), ∏ e : E n, X (σ (tail e), σ (head e))

def cycleEdge {n : ℕ} (τ : Equiv.Perm (I n)) : E n → Option (I n) × Option (I n)
  | none => (none, some (τ 0))
  | some none => (some (τ (Fin.last n)), none)
  | some (some i) => (some (τ i.castSucc), some (τ i.succ))

noncomputable def rootedCyclePoly (R : Type) [CommSemiring R] (n : ℕ) :
    MvPolynomial (Option (I n) × Option (I n)) R :=
  ∑ τ : Equiv.Perm (I n), ∏ e : E n, X (cycleEdge τ e)

noncomputable def linPath (R : Type) [CommSemiring R] (n : ℕ) :
    MvPolynomial (I n × I n) R :=
  ∑ τ : Equiv.Perm (I n), ∏ i : Fin n, X (τ i.castSucc, τ i.succ)

noncomputable def eraseRoot {R : Type} [CommSemiring R] {n : ℕ} :
    Option (I n) × Option (I n) → MvPolynomial (I n × I n) R
  | (some i, some j) => X (i, j)
  | _ => 1

theorem cycle_projects (R : Type) [CommSemiring R] (n : ℕ) :
    aeval eraseRoot (rootedCyclePoly R n) = linPath R n := by
  classical
  simp [rootedCyclePoly, linPath, E, Fintype.prod_option, cycleEdge, eraseRoot]

def optFirst (k : ℕ) : Option (Fin k) ≃ Fin (k + 1) where
  toFun := fun o => o.elim 0 Fin.succ
  invFun := Fin.cases none some
  left_inv := by rintro (_ | i) <;> simp
  right_inv := by intro i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

def optLast (k : ℕ) : Option (Fin k) ≃ Fin (k + 1) where
  toFun := fun o => o.elim (Fin.last k) Fin.castSucc
  invFun := Fin.lastCases none some
  left_inv := by rintro (_ | i) <;> simp
  right_inv := by intro i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

def bookends (k : ℕ) : Option (Option (Fin k)) ≃ Fin (k+2) :=
  (optLast k).optionCongr.trans (optFirst (k+1))

theorem bookends_tail {n : ℕ} (e : E n) :
    bookends (n+1) (tail e) = (bookends n e).castSucc := by
  rcases e with _ | (_ | i) <;> rfl

theorem bookends_head {n : ℕ} (e : E n) :
    bookends (n+1) (head e) = (bookends n e).succ := by
  rcases e with _ | (_ | i) <;> rfl

#check Equiv.permCongr
#check Equiv.permCongr_apply
#check Equiv.sum_comp
#check Equiv.prod_comp
#check MvPolynomial.totalDegree_finsetSum
#check MvPolynomial.totalDegree_finsetProd
#check MvPolynomial.totalDegree_X
#check MvPolynomial.totalDegree_X_le
#check Equiv.Perm.IsCycle
#check Equiv.Perm.IsCycle.exists_pow_eq
#check Equiv.Perm.IsCycleOn
#check Equiv.Perm.isCycleOn_univ
#check finRotate

theorem split_is_linPath (R : Type) [CommSemiring R] (n : ℕ) :
    rename (Prod.map (bookends (n+1)).symm (bookends (n+1)).symm)
      (linPath R (n+2)) = pathPoly R n := by
  classical
  let b := bookends (n+1)
  let c := bookends n
  let w := fun σ : Equiv.Perm (Fin (n+3)) =>
    ∏ j : Fin (n+2), (X (b.symm (σ j.castSucc), b.symm (σ j.succ)) :
      MvPolynomial (S n × S n) R)
  calc
    _ = ∑ σ, w σ := by simp [linPath, w, b]
    _ = ∑ τ : Equiv.Perm (S n), w (b.permCongr τ) := (b.permCongr.sum_comp w).symm
    _ = pathPoly R n := by
      apply Finset.sum_congr rfl
      intro τ _
      let t := fun j : Fin (n+2) =>
        (X (b.symm ((b.permCongr τ) j.castSucc), b.symm ((b.permCongr τ) j.succ)) :
          MvPolynomial (S n × S n) R)
      calc
        _ = ∏ e : E n, t (c e) := (c.prod_comp t).symm
        _ = _ := by
          apply Finset.prod_congr rfl
          intro e _
          dsimp only [t, c]
          rw [← bookends_tail, ← bookends_head]
          simp [b, Equiv.permCongr_apply]

end RootSplit
```

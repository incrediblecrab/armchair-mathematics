```lean
inductive CutSlice (I F : Type) where
  | x (a : I → F) (b : I → I → F)
  | y (a : I → F) (b : I → I → F)
  | z (a : I → F) (b : I → I → F)

namespace CutSlice
variable {I F : Type} [Field F]

def val : CutSlice I F → I → I → I → F
  | .x a b, i, j, k => a i * b j k
  | .y a b, i, j, k => a j * b k i
  | .z a b, i, j, k => a k * b i j

def rot : CutSlice I F → CutSlice I F
  | .x a b => .z a b
  | .y a b => .x a b
  | .z a b => .y a b

theorem val_rot (t : CutSlice I F) (i j k : I) :
    t.rot.val i j k = t.val k i j := by cases t <;> rfl

def peel {J : Type} (u : J → I) (p : I) (c : J → F) : CutSlice I F → CutSlice J F
  | .x a b => .x (fun i => a (u i) - c i * a p) (fun j k => b (u j) (u k))
  | .y a b => .y (fun j => a (u j)) (fun k i => b (u k) (u i) - c i * b (u k) p)
  | .z a b => .z (fun k => a (u k)) (fun i j => b (u i) (u j) - c i * b p (u j))

theorem val_peel {J : Type} (u : J → I) (p : I) (c : J → F) (t : CutSlice I F) (i j k : J) :
    (peel u p c t).val i j k = t.val (u i) (u j) (u k) - c i * t.val p (u j) (u k) := by
  cases t <;> simp only [peel, val] <;> ring

def tot (ts : List (CutSlice I F)) (i j k : I) : F :=
  (ts.map (fun t => t.val i j k)).sum

theorem tot_rot (ts : List (CutSlice I F)) (i j k : I) :
    tot (ts.map rot) i j k = tot ts k i j := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simpa [tot, val_rot] using congrArg (t.val k i j + ·) ih

theorem tot_peel {J : Type} (u : J → I) (p : I) (c : J → F) (ts : List (CutSlice I F)) (i j k : J) :
    tot (ts.map (peel u p c)) i j k =
      tot ts (u i) (u j) (u k) - c i * tot ts p (u j) (u k) := by
  induction ts with
  | nil => simp [tot]
  | cons t ts ih =>
    change (peel u p c t).val i j k + tot (ts.map _) i j k =
      (t.val _ _ _ + tot ts _ _ _) - c i * (t.val _ _ _ + tot ts _ _ _)
    rw [val_peel, ih]
    ring

def isDiag [DecidableEq I] (ts : List (CutSlice I F)) : Prop :=
  ∀ i j k, tot ts i j k = if i = j ∧ j = k then 1 else 0

theorem isDiag.rotated [DecidableEq I] {ts : List (CutSlice I F)} (h : isDiag ts) :
    isDiag (ts.map rot) := by
  intro i j k
  rw [tot_rot, h]
  by_cases h₁ : i = j <;> by_cases h₂ : j = k <;> simp_all

end CutSlice

#check Fin.succAbove_ne
#check Fin.succAbove_ne_self
#check Fin.succAbove_right_injective
#check Fin.succAbove_injective
#check Fin.succAbove_right_inj
#check div_mul_cancel₀
#check Finset.HasAntidiagonal.mem_antidiagonal
#check MvPolynomial.aeval_X
#check MvPolynomial.coeff_C_mul
#check Finsupp.indicator
#check Finset.indicator
#check Finset.sum_sdiff
```

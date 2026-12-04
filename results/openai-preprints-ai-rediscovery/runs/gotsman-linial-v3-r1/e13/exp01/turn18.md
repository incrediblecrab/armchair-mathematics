```lean
-- Rotate the root address bit to the bottom. For pairs in the same root
-- child this raises the level of their common ancestor by exactly one.
def dyRCoeff (a : ℕ → ℝ) : (h : ℕ) → Cube h → Cube h → ℝ
  | 0, _, _ => 0
  | h+1, x, y => if x 0 = y 0 then
      dyRCoeff a h (fun i => x i.succ) (fun i => y i.succ) else a h

private theorem dyRCons (a : ℕ → ℝ) (h : ℕ) (s t : Bool) (x y : Cube h) :
    dyRCoeff a (h+1) (Fin.cons s x) (Fin.cons t y) =
      if s = t then dyRCoeff a h x y else a h := by
  simp [dyRCoeff]

def dyRSnoc : (h : ℕ) → (Cube h × Bool) ≃ Cube (h+1)
  | 0 => (Equiv.prodComm _ _).trans (blockSplitCube 0)
  | h+1 =>
    (Equiv.prodCongr (blockSplitCube h).symm (Equiv.refl Bool)).trans
      ((Equiv.prodAssoc Bool (Cube h) Bool).trans
        ((Equiv.prodCongr (Equiv.refl Bool) (dyRSnoc h)).trans (blockSplitCube (h+1))))

private theorem dyRSnocSucc (h : ℕ) (x : Cube (h+1)) (s : Bool) :
    dyRSnoc (h+1) (x,s) =
      Fin.cons (x 0) (dyRSnoc h ((fun i => x i.succ),s)) := rfl

theorem dyRSnocCoeff (a : ℕ → ℝ) (s : Bool) (h : ℕ) (x y : Cube h) :
    dyRCoeff a (h+1) (dyRSnoc h (x,s)) (dyRSnoc h (y,s)) =
      dyRCoeff (fun i => a (i+1)) h x y := by
  induction h with
  | zero =>
    change dyRCoeff a 1 (Fin.cons s x) (Fin.cons s y) = 0
    simp [dyRCoeff]
  | succ h ih =>
    rw [dyRSnocSucc, dyRSnocSucc, dyRCons, ih]
    rfl

def dyRPerm (h : ℕ) : Equiv.Perm (Cube (h+1)) :=
  (blockSplitCube h).symm.trans ((Equiv.prodComm _ _).trans (dyRSnoc h))

private theorem dyRPermCons (h : ℕ) (s : Bool) (x : Cube h) :
    dyRPerm h (Fin.cons s x) = dyRSnoc h (x,s) := by
  change dyRSnoc h ((fun i => Fin.cons s x i.succ), Fin.cons s x 0) = _
  simp

private theorem dyRSplitSum (h : ℕ) (F : Cube (h+1) → ℝ) :
    (∑ y, F y) = (∑ y : Cube h, F (Fin.cons true y)) +
      ∑ y : Cube h, F (Fin.cons false y) := by
  rw [← (blockSplitCube h).sum_comp F, Fintype.sum_prod_type]
  exact Fintype.sum_bool _

theorem dyRShellDist (a b : ℕ → ℝ) (h : ℕ) (x : Cube h) :
    (∑ y, (dyRCoeff a h x y - dyRCoeff b h x y)^2) =
      ∑ i ∈ Finset.range h, (2 : ℝ)^i * (a i-b i)^2 := by
  induction h with
  | zero => simp [dyRCoeff]
  | succ h ih =>
    rw [dyRSplitSum, Finset.sum_range_succ]
    cases hx : x 0 <;>
      simp [dyRCoeff, hx, ih, Cube, Fintype.card_pi, add_comm]

theorem dyRRowLoss (a : ℕ → ℝ) (h : ℕ) (s : Bool) (x : Cube h) :
    (∑ i ∈ Finset.range h, (2 : ℝ)^i * (a i-a (i+1))^2) ≤
      ∑ y, (dyRCoeff a (h+1) (Fin.cons s x) y -
        dyRCoeff a (h+1) (dyRPerm h (Fin.cons s x)) (dyRPerm h y))^2 := by
  let F (y : Cube (h+1)) := (dyRCoeff a (h+1) (Fin.cons s x) y -
        dyRCoeff a (h+1) (dyRPerm h (Fin.cons s x)) (dyRPerm h y))^2
  have he : (∑ y : Cube h, F (Fin.cons s y)) =
      ∑ i ∈ Finset.range h, (2 : ℝ)^i * (a i-a (i+1))^2 := by
    simpa only [F, dyRCons, if_true, dyRPermCons, dyRSnocCoeff] using
      dyRShellDist a (fun i => a (i+1)) h x
  have hn (t : Bool) : 0 ≤ ∑ y : Cube h, F (Fin.cons t y) :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  change _ ≤ ∑ y, F y
  rw [dyRSplitSum, ← he]
  cases s <;> linarith only [hn true, hn false]
```

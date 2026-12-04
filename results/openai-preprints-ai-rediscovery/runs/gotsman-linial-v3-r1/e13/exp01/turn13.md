```lean
-- A subtree communicates only its spin sum and its internal energy.
def dyJoin (a : ℝ) (L R : ℝ × ℝ) : ℝ × ℝ :=
  (L.1 + R.1, L.2 + R.2 + a * L.1 * R.1)

def dyStore (a : ℝ) (s : ℝ × ℝ) : ℝ × ℝ := (s.1, s.2 + a)

theorem dyJoinStore (a u v : ℝ) (L R : ℝ × ℝ) :
    dyJoin a (dyStore u L) (dyStore v R) = dyStore (u+v) (dyJoin a L R) := by
  apply Prod.ext
  · rfl
  · simp only [dyJoin, dyStore]
    ring

noncomputable def dyStack (a : ℕ → ℝ) : (h : ℕ) → (Cube h → ℝ × ℝ) → ℝ × ℝ
  | 0, X => X Fin.elim0
  | h+1, X => dyJoin (a h)
      (dyStack a h (fun x => X (Fin.cons true x)))
      (dyStack a h (fun x => X (Fin.cons false x)))

private theorem dyStackSumSplit (h : ℕ) (u : Cube (h+1) → ℝ) :
    (∑ x, u x) = (∑ x : Cube h, u (Fin.cons true x)) +
      ∑ x : Cube h, u (Fin.cons false x) := by
  rw [← (blockSplitCube h).sum_comp u, Fintype.sum_prod_type]
  exact Fintype.sum_bool _

-- Independent block switches are additive *at the root*, without
-- conditioning on the ancestor energies or assuming their independence.
theorem dyStackSwitches (a : ℕ → ℝ) (h : ℕ) (X : Cube h → ℝ × ℝ) (u : Cube h → ℝ) :
    dyStack a h (fun x => dyStore (u x) (X x)) = dyStore (∑ x, u x) (dyStack a h X) := by
  induction h with
  | zero =>
    have he : (∑ x : Cube 0, u x) = u Fin.elim0 := by
      exact Fintype.sum_unique.trans (congrArg u (Subsingleton.elim _ _))
    simp only [dyStack, he]
  | succ h ih =>
    simp only [dyStack]
    rw [ih (fun x => X (Fin.cons true x)) (fun x => u (Fin.cons true x)),
      ih (fun x => X (Fin.cons false x)) (fun x => u (Fin.cons false x)),
      dyJoinStore, dyStackSumSplit]

-- Eight-leaf exact switch: put the two pluses in the same bottom pair
-- versus one in each root child. This is a leaf permutation, not a
-- resampling of the energy. Its jump spacing does not depend on level 2.
def dyOctState (a b c : ℝ) (x : Fin 8 → ℝ) : ℝ × ℝ :=
  let pair (i j : Fin 8) := dyJoin a (x i, 0) (x j, 0)
  dyJoin c (dyJoin b (pair 0 1) (pair 2 3)) (dyJoin b (pair 4 5) (pair 6 7))

theorem dyOctSwitch (a b c : ℝ) :
    dyOctState a b c ![1,1,-1,-1,-1,-1,-1,-1] = (-4, 4*a) ∧
    dyOctState a b c ![1,-1,-1,-1,1,-1,-1,-1] = (-4, 4*c) := by
  constructor <;> apply Prod.ext <;> norm_num [dyOctState, dyJoin] <;> ring

theorem dyOctSpacing (a c : ℝ) (ha : a = 1 ∨ a = -1)
    (hc : c = 1/2 ∨ c = -(1/2)) :
    |4*a - 4*c| = 2 ∨ |4*a - 4*c| = 6 := by
  rcases ha with rfl | rfl <;> rcases hc with rfl | rfl <;> norm_num

-- Sampling a fresh fair choice between X and π(X) remains uniform,
-- even when π is not an involution.
theorem dySwitchLaw {α : Type*} [Fintype α] (π : Equiv.Perm α) (F : α → ℝ) :
    (∑ x, (F x + F (π x))/2) = ∑ x, F x := by
  rw [← Finset.sum_div, Finset.sum_add_distrib, π.sum_comp F]
  ring
```

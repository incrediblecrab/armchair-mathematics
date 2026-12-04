```lean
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

theorem dyStackSwitches (a : ℕ → ℝ) (h : ℕ) (X : Cube h → ℝ × ℝ) (u : Cube h → ℝ) :
    dyStack a h (fun x => dyStore (u x) (X x)) = dyStore (∑ x, u x) (dyStack a h X) := by
  classical
  induction h with
  | zero =>
    have he : (∑ x : Cube 0, u x) = u Fin.elim0 := by
      apply Finset.sum_eq_single_of_mem _ (Finset.mem_univ _)
      intro b _ h
      exact (h (Subsingleton.elim _ _)).elim
    simp only [dyStack, he]
  | succ h ih =>
    simp only [dyStack]
    rw [ih (fun x => X (Fin.cons true x)) (fun x => u (Fin.cons true x)),
      ih (fun x => X (Fin.cons false x)) (fun x => u (Fin.cons false x)),
      dyJoinStore, dyStackSumSplit]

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

theorem dySwitchLaw {α : Type*} [Fintype α] (π : Equiv.Perm α) (F : α → ℝ) :
    (∑ x, (F x + F (π x))/2) = ∑ x, F x := by
  rw [← Finset.sum_div, Finset.sum_add_distrib, Equiv.sum_comp π F]
  ring

-- Each fixed switch assignment preserves the uniform law on all base
-- configurations. The decision which switches to expose can then be made
-- conditional on the base, provided the other switches are sampled too.
theorem dyBlockSwitchLaw {ι S : Type*} [Fintype ι] [Fintype S]
    {α : ι → Type*} [∀ i, Fintype (α i)] (π : S → (i : ι) → Equiv.Perm (α i))
    (F : ((i : ι) → α i) → ℝ) :
    (∑ x : (i : ι) → α i, ∑ s : S, F (fun i => π s i (x i))) =
      (Fintype.card S : ℝ) * ∑ x, F x := by
  classical
  rw [Finset.sum_comm]
  have one (s : S) : (∑ x : (i : ι) → α i, F (fun i => π s i (x i))) = ∑ x, F x := by
    let e : ((i : ι) → α i) ≃ ((i : ι) → α i) :=
      ⟨fun x i => π s i (x i), fun y i => (π s i).symm (y i),
        fun x => by funext i; exact (π s i).symm_apply_apply _,
        fun y => by funext i; exact (π s i).apply_symm_apply _⟩
    exact e.sum_comp F
  simp_rw [one]
  simp
```

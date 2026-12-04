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

theorem dyBlockSwitchLaw {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S]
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

theorem dyTreePairSupport {α : Type*} [Fintype α]
    (q : α → Bool → Bool → ℝ) (t : ℝ)
    (hd : ∀ x, q x true true + q x false false ≠ q x true false + q x false true) :
    (Fintype.card α : ℝ) ≤
      ∑ x, ∑ s : Bool, ∑ r : Bool, if q x s r = t then (0 : ℝ) else 1 := by
  classical
  calc
    _ = ∑ _x : α, (1 : ℝ) := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro x _
      simp only [Fintype.sum_bool]
      by_contra! h
      have hh := hd x
      split_ifs at h <;> first | norm_num at h | exact hh (by simp_all)

-- Losing a fixed fraction of the available switches costs O(1/L),
-- enough even for L of order sqrt(n). No independence of the edge
-- width and the switch count is assumed in this tail estimate.
theorem dyTreeFewSwitches {α : Type*} [Fintype α] (p Z : α → ℝ)
    (L δ μ : ℝ) (hL : 0 < L) (hδ : 0 < δ)
    (hp0 : ∀ x, 0 ≤ p x) (hμ : δ*L ≤ μ)
    (hvar : (∑ x, p x * (Z x-μ)^2) ≤ L) :
    (∑ x, if Z x ≤ δ*L/2 then p x else 0) * (δ^2*L) ≤ 4 := by
  classical
  have h : (∑ x, if Z x ≤ δ*L/2 then p x else 0) * (δ*L/2)^2 ≤
      ∑ x, p x * (Z x-μ)^2 := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro x _
    by_cases hz : Z x ≤ δ*L/2
    · rw [if_pos hz]
      apply mul_le_mul_of_nonneg_left _ (hp0 x)
      calc
        _ ≤ (μ-Z x)^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
        _ = _ := by ring
    · rw [if_neg hz, zero_mul]
      exact mul_nonneg (hp0 x) (sq_nonneg _)
  apply (mul_le_mul_iff_of_pos_right hL).mp
  linarith only [h.trans hvar]
```

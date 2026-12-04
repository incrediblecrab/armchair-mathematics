```lean
def rsToggle {n : ℕ} (s : Finset (Fin n)) (x : Cube n) : Cube n :=
  fun i => if i ∈ s then !(x i) else x i

def rsToggleEquiv {n : ℕ} (s : Finset (Fin n)) : Cube n ≃ Cube n where
  toFun := rsToggle s
  invFun := rsToggle s
  left_inv x := by
    funext i
    by_cases h : i ∈ s <;> simp [rsToggle, h]
  right_inv x := by
    funext i
    by_cases h : i ∈ s <;> simp [rsToggle, h]

theorem rsToggle_singleton {n : ℕ} (i : Fin n) (x : Cube n) :
    rsToggle {i} x = flipAt i x := by
  funext j
  by_cases h : j = i
  · subst j
    simp [rsToggle, flipAt]
  · simp [rsToggle, flipAt, h, Function.update_of_ne h]

theorem rsToggle_insert {n : ℕ} (i : Fin n) (s : Finset (Fin n))
    (hi : i ∉ s) (x : Cube n) :
    rsToggle (insert i s) x = rsToggle {i} (rsToggle s x) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [rsToggle, hi]
  · simp [rsToggle, h]

noncomputable def rsHit (a b : ℝ) : ℝ := if a ≠ b then 1 else 0

theorem rsHit_triangle (a b c : ℝ) :
    rsHit a c ≤ rsHit a b + rsHit b c := by
  by_cases hab : a = b
  · subst b
    simp [rsHit]
  by_cases hbc : b = c
  · subst c
    simp [rsHit]
  by_cases hac : a = c <;> norm_num [rsHit, hab, hbc, hac]

noncomputable def rsCost {n : ℕ} (f : Cube n → ℝ) (s : Finset (Fin n)) : ℝ :=
  (∑ x : Cube n, rsHit (f x) (f (rsToggle s x))) / (2 : ℝ)^n

theorem rsCost_singleton {n : ℕ} (f : Cube n → ℝ) (i : Fin n) :
    rsCost f {i} = ((sensitiveVertices f i).card : ℝ) / (2 : ℝ)^n := by
  classical
  simp [rsCost, rsToggle_singleton, rsHit, sensitiveVertices, ← Finset.sum_filter]

theorem rsCost_le_singletons {n : ℕ} (f : Cube n → ℝ) (s : Finset (Fin n)) :
    rsCost f s ≤ ∑ i ∈ s, rsCost f {i} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have he (x : Cube n) : rsToggle ∅ x = x := by
        funext j
        simp [rsToggle]
      simp [rsCost, he, rsHit]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      calc
        rsCost f (insert i s) ≤ rsCost f {i} + rsCost f s := by
          unfold rsCost
          rw [← add_div]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          calc
            _ ≤ ∑ x : Cube n,
                (rsHit (f (rsToggle s x)) (f (rsToggle {i} (rsToggle s x))) +
                 rsHit (f x) (f (rsToggle s x))) := by
              apply Finset.sum_le_sum
              intro x _
              rw [rsToggle_insert i s hi, add_comm]
              apply rsHit_triangle
            _ = _ := by
              rw [Finset.sum_add_distrib]
              congr 1
              exact (rsToggleEquiv s).sum_comp
                (fun x => rsHit (f x) (f (rsToggle {i} x)))
        _ ≤ _ := add_le_add_left ih _

def rsUniform {n m : ℕ} (g : Cube n → Cube m) : Prop :=
  ∀ H : Cube m → ℝ,
    (∑ x : Cube n, H (g x)) / (2 : ℝ)^n = (∑ y : Cube m, H y) / (2 : ℝ)^m

theorem rsTransfer {n m : ℕ} (g : Cube n → Cube m) (F : Cube m → ℝ)
    (A : Fin n → Finset (Fin m)) (hg : rsUniform g)
    (hflip : ∀ i x, g (flipAt i x) = rsToggle (A i) (g x)) :
    averageSensitivity (F ∘ g) ≤
      ∑ a : Fin m, ((Finset.univ.filter fun i => a ∈ A i).card : ℝ) * rsCost F {a} := by
  classical
  calc
    averageSensitivity (F ∘ g) = ∑ i : Fin n, rsCost F (A i) := by
      unfold averageSensitivity
      apply Finset.sum_congr rfl
      intro i _
      rw [← rsCost_singleton (F ∘ g) i]
      simpa only [rsCost, rsToggle_singleton, Function.comp_apply, hflip] using
        hg (fun y => rsHit (F y) (F (rsToggle (A i) y)))
    _ ≤ ∑ i : Fin n, ∑ a ∈ A i, rsCost F {a} :=
      Finset.sum_le_sum fun i _ => rsCost_le_singletons F (A i)
    _ = ∑ i : Fin n, ∑ a : Fin m, if a ∈ A i then rsCost F {a} else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_filter]
      have h : Finset.univ.filter (fun a => a ∈ A i) = A i := by ext a; simp
      rw [h]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.sum_filter]
      simp

theorem rsTransfer_cap {n m d : ℕ} (g : Cube n → Cube m) (F : Cube m → ℝ)
    (A : Fin n → Finset (Fin m)) (hg : rsUniform g)
    (hflip : ∀ i x, g (flipAt i x) = rsToggle (A i) (g x))
    (hcap : ∀ a : Fin m, (Finset.univ.filter fun i => a ∈ A i).card ≤ d) :
    averageSensitivity (F ∘ g) ≤ (d : ℝ) * averageSensitivity F := by
  classical
  apply (rsTransfer g F A hg hflip).trans
  unfold averageSensitivity
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  rw [rsCost_singleton]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcap a) (by positivity)
```

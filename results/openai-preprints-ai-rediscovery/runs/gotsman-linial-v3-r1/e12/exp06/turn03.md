```lean
set_option maxHeartbeats 1500000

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
  · simp [rsToggle, flipAt, h]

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
  unfold rsHit
  rw [if_pos hab, if_pos hbc]
  split <;> norm_num

noncomputable def rsAvg {n : ℕ} (H : Cube n → ℝ) : ℝ :=
  (∑ x : Cube n, H x) / (2 : ℝ)^n

theorem rsAvg_const (n : ℕ) (c : ℝ) : rsAvg (fun _ : Cube n => c) = c := by
  unfold rsAvg
  apply (div_eq_iff (by positivity : (2 : ℝ)^n ≠ 0)).2
  simp [Cube, mul_comm]

noncomputable def rsCost {n : ℕ} (f : Cube n → ℝ) (s : Finset (Fin n)) : ℝ :=
  rsAvg fun x => rsHit (f x) (f (rsToggle s x))

theorem rsCost_singleton {n : ℕ} (f : Cube n → ℝ) (i : Fin n) :
    rsCost f {i} = ((sensitiveVertices f i).card : ℝ) / (2 : ℝ)^n := by
  classical
  unfold rsCost rsAvg sensitiveVertices
  simp only [rsToggle_singleton, rsHit]
  rw [← Finset.sum_filter]
  simp

theorem rsCost_le_singletons {n : ℕ} (f : Cube n → ℝ) (s : Finset (Fin n)) :
    rsCost f s ≤ ∑ i ∈ s, rsCost f {i} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have he (x : Cube n) : rsToggle ∅ x = x := by
        funext j
        simp [rsToggle]
      simp [rsCost, rsAvg, he, rsHit]
  | @insert i s hi ih =>
      have reindex (H : Cube n → ℝ) :
          (∑ x : Cube n, H (rsToggle s x)) = ∑ x : Cube n, H x :=
        (rsToggleEquiv s).sum_comp H
      let H : Cube n → ℝ := fun y => rsHit (f y) (f (rsToggle {i} y))
      have ht (x : Cube n) : rsHit (f x) (f (rsToggle (insert i s) x)) ≤
          H (rsToggle s x) + rsHit (f x) (f (rsToggle s x)) := by
        rw [rsToggle_insert i s hi, add_comm]
        exact rsHit_triangle _ _ _
      rw [Finset.sum_insert hi]
      refine le_trans ?_ (add_le_add (le_refl (rsCost f {i})) ih)
      unfold rsCost rsAvg
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      calc
        _ ≤ _ := Finset.sum_le_sum (fun x _ => ht x)
        _ = _ := by rw [Finset.sum_add_distrib, reindex H]

theorem rsTransfer_random {n k m : ℕ} (f : Cube n → ℝ) (F : Cube m → ℝ)
    (g : Cube n → Cube k → Cube m) (A : Fin n → Finset (Fin m))
    (hg : ∀ H : Cube m → ℝ,
      rsAvg (fun x => rsAvg (fun r => H (g x r))) = rsAvg H)
    (hf : ∀ x r, F (g x r) = f x)
    (hflip : ∀ i x r, g (flipAt i x) r = rsToggle (A i) (g x r)) :
    averageSensitivity f ≤
      ∑ a : Fin m, ((Finset.univ.filter fun i => a ∈ A i).card : ℝ) * rsCost F {a} := by
  classical
  have hc (i : Fin n) : rsCost f {i} = rsCost F (A i) := by
    have h := hg (fun y => rsHit (F y) (F (rsToggle (A i) y)))
    simp only [← hflip, hf, rsAvg_const] at h
    simpa only [rsCost, rsToggle_singleton] using h
  calc
    averageSensitivity f = ∑ i : Fin n, rsCost F (A i) := by
      unfold averageSensitivity
      apply Finset.sum_congr rfl
      intro i _
      rw [← rsCost_singleton, hc]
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

theorem rsTransfer_random_cap {n k m d : ℕ} (f : Cube n → ℝ) (F : Cube m → ℝ)
    (g : Cube n → Cube k → Cube m) (A : Fin n → Finset (Fin m))
    (hg : ∀ H : Cube m → ℝ,
      rsAvg (fun x => rsAvg (fun r => H (g x r))) = rsAvg H)
    (hf : ∀ x r, F (g x r) = f x)
    (hflip : ∀ i x r, g (flipAt i x) r = rsToggle (A i) (g x r))
    (hcap : ∀ a : Fin m, (Finset.univ.filter fun i => a ∈ A i).card ≤ d) :
    averageSensitivity f ≤ (d : ℝ) * averageSensitivity F := by
  classical
  apply (rsTransfer_random f F g A hg hf hflip).trans
  unfold averageSensitivity
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  rw [rsCost_singleton]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcap a) (by positivity)
```

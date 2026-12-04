```lean
noncomputable def pmMean : (n : ℕ) → (Cube n → ℝ) → ℝ
  | 0, f => f (fun i => Fin.elim0 i)
  | n+1, f => (pmMean n (fun x => f (Fin.cons false x)) +
                pmMean n (fun x => f (Fin.cons true x))) / 2

theorem pmMean_eq_sum (n : ℕ) (f : Cube n → ℝ) :
    pmMean n f = (∑ x, f x) / (2 : ℝ)^n := by
  induction n with
  | zero =>
    simp [pmMean] <;> exact congrArg f (Subsingleton.elim _ _)
  | succ n ih =>
    rw [← (blockSplitCube n).sum_comp f, Fintype.sum_prod_type]
    change _ = (∑ b : Bool, ∑ x : Cube n, f (Fin.cons b x)) / _
    rw [Fintype.sum_bool]
    simp only [pmMean, ih, pow_succ]
    field_simp <;> ring

@[simp] theorem pmMean_const (n : ℕ) (c : ℝ) : pmMean n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pmMean, ih]; ring

theorem pmMean_finSum {α : Type*} [Fintype α] (n : ℕ) (f : α → Cube n → ℝ) :
    pmMean n (fun x => ∑ i, f i x) = ∑ i, pmMean n (f i) := by
  simp only [pmMean_eq_sum, ← Finset.sum_div]
  rw [Finset.sum_comm]

theorem pmMean_scale (n : ℕ) (c : ℝ) (f : Cube n → ℝ) :
    pmMean n (fun x => c * f x) = c * pmMean n f := by
  simp only [pmMean_eq_sum, ← Finset.mul_sum]
  ring

theorem pmMean_sub_le (n : ℕ) (f g : Cube n → ℝ) (a : ℝ)
    (h : ∀ x, f x - g x ≤ a) : pmMean n f - pmMean n g ≤ a := by
  induction n with
  | zero => exact h _
  | succ n ih =>
    have hb (b : Bool) := ih (fun x => f (Fin.cons b x))
      (fun x => g (Fin.cons b x)) (fun x => h (Fin.cons b x))
    simp only [pmMean]
    linarith only [hb true, hb false]

theorem pmMean_variance_bd (n : ℕ) (f : Cube n → ℝ) (L : Fin n → ℝ)
    (h : ∀ i x y, (∀ j, j ≠ i → x j = y j) → f x - f y ≤ L i) :
    pmMean n (fun x => (f x)^2) - (pmMean n f)^2 ≤ (∑ i, (L i)^2) / 4 := by
  induction n with
  | zero => simp [pmMean]
  | succ n ih =>
    let fb (b : Bool) (x : Cube n) := f (Fin.cons b x)
    have hv (b : Bool) :
        pmMean n (fun x => (fb b x)^2) - (pmMean n (fb b))^2 ≤
        (∑ i : Fin n, (L i.succ)^2) / 4 := by
      apply ih
      intro i x y ha
      apply h i.succ
      intro j
      refine Fin.cases ?_ ?_ j
      · simp
      · intro t ht
        simpa using ha t (fun he => ht (congrArg Fin.succ he))
    have hb (b c : Bool) : pmMean n (fb b) - pmMean n (fb c) ≤ L 0 := by
      apply pmMean_sub_le
      intro x
      apply h 0
      intro j
      refine Fin.cases ?_ ?_ j
      · simp
      · intro t _
        simp
    change (pmMean n (fun x => (fb false x)^2) + pmMean n (fun x => (fb true x)^2))/2 -
      ((pmMean n (fb false) + pmMean n (fb true))/2)^2 ≤ _
    rw [Fin.sum_univ_succ]
    nlinarith only [hv false, hv true,
      mul_nonneg (sub_nonneg.mpr (hb true false)) (sub_nonneg.mpr (hb false true))]

def pmBit {n : ℕ} (x : Cube n) (i : Fin n) : ℝ := if x i then 1 else 0

@[simp] theorem pmBit_head {n : ℕ} (b : Bool) (x : Cube n) :
    pmBit (Fin.cons b x) 0 = (if b then 1 else 0) := by simp [pmBit]

@[simp] theorem pmBit_tail {n : ℕ} (b : Bool) (x : Cube n) (i : Fin n) :
    pmBit (Fin.cons b x) i.succ = pmBit x i := by simp [pmBit]

theorem pmMean_bit (n : ℕ) (i : Fin n) :
    pmMean n (fun x => pmBit x i) = 1/2 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => norm_num [pmMean]
    | succ i => norm_num [pmMean, ih]

theorem pmMean_bit_pair (n : ℕ) (i j : Fin n) (h : i ≠ j) :
    pmMean n (fun x => pmBit x i * pmBit x j) = 1/4 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact False.elim (h rfl)
      | succ j => norm_num [pmMean, pmMean_bit]
    | succ i =>
      cases j using Fin.cases with
      | zero => norm_num [pmMean, pmMean_bit]
      | succ j =>
        have hij : i ≠ j := fun e => h (congrArg Fin.succ e)
        norm_num [pmMean, ih i j hij]
```

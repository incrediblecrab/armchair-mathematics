```lean
noncomputable def pmMean : (n : ℕ) → (Cube n → ℝ) → ℝ
  | 0, f => f (fun i => Fin.elim0 i)
  | n+1, f => (pmMean n (fun x => f (Fin.cons false x)) +
                pmMean n (fun x => f (Fin.cons true x))) / 2

theorem pmMean_eq_sum (n : ℕ) (f : Cube n → ℝ) :
    pmMean n f = (∑ x, f x) / (2 : ℝ)^n := by
  induction n with
  | zero => simp [pmMean] <;> exact congrArg f (Subsingleton.elim _ _)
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

theorem pmMean_add (n : ℕ) (f g : Cube n → ℝ) :
    pmMean n (fun x => f x + g x) = pmMean n f + pmMean n g := by
  simp only [pmMean_eq_sum, Finset.sum_add_distrib, add_div]

theorem pmMean_center (n : ℕ) (f : Cube n → ℝ) :
    pmMean n (fun x => (f x - pmMean n f)^2) =
      pmMean n (fun x => (f x)^2) - (pmMean n f)^2 := by
  let a := pmMean n f
  calc
    _ = pmMean n (fun x => ((f x)^2 + (-2*a) * f x) + a^2) := by
      congr 1
      funext x
      dsimp only [a]
      ring
    _ = _ := by rw [pmMean_add, pmMean_add, pmMean_scale, pmMean_const]; dsimp only [a]; ring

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

noncomputable def pmEnergy {α : Type*} [Fintype α]
    (w : α → α → ℝ) (s : α → ℝ) : ℝ :=
  ∑ i, ∑ j, w i j * s i * s j

theorem pmEnergy_delete {α : Type*} [Fintype α] [DecidableEq α]
    (w : α → α → ℝ) (s : α → ℝ) (t : α)
    (hsym : ∀ i j, w i j = w j i) (hd : w t t = 0) :
    pmEnergy w (Function.update s t 0) +
      2 * ((∑ j, w t j * s j) * s t) = pmEnergy w s := by
  have ht (i j : α) :
      w i j * Function.update s t 0 i * Function.update s t 0 j =
        w i j * s i * s j -
          (if i = t then w t j * s j * s t else 0) -
          (if j = t then w t i * s i * s t else 0) := by
    by_cases hi : i = t <;> by_cases hj : j = t
    · subst i; subst j; simp [hd]
    · subst i; simp [hj, Function.update]; ring
    · subst j; simp [hi, Function.update, hsym i t]
    · simp [hi, hj, Function.update]
  unfold pmEnergy
  simp_rw [ht, Finset.sum_sub_distrib]
  simp [Finset.sum_ite_irrel, ← Finset.sum_mul] <;> ring

theorem pmEnergy_delete_lower {α : Type*} [Fintype α] [DecidableEq α]
    (w : α → α → ℝ) (s : α → ℝ) (t : α) (R : ℝ)
    (hsym : ∀ i j, w i j = w j i) (hd : w t t = 0)
    (hw : ∀ i j, 0 ≤ w i j) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1)
    (hrow : ∑ j, w t j ≤ R) :
    pmEnergy w s - 2 * R ≤ pmEnergy w (Function.update s t 0) := by
  have h₀ : 0 ≤ ∑ j, w t j * s j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hw t j) (hs j).1
  have h₁ : ∑ j, w t j * s j ≤ ∑ j, w t j :=
    Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (hw t j) (hs j).2
  have h₂ := mul_le_of_le_one_right h₀ (hs t).2
  linarith only [pmEnergy_delete w s t hsym hd, h₂, h₁, hrow]

theorem pmMean_energy (n : ℕ) (w : Fin n → Fin n → ℝ) (hd : ∀ i, w i i = 0) :
    pmMean n (fun x => pmEnergy w (pmBit x)) = (∑ i, ∑ j, w i j) / 4 := by
  calc
    _ = ∑ i, ∑ j, w i j * pmMean n (fun x => pmBit x i * pmBit x j) := by
      simp only [pmEnergy, mul_assoc, pmMean_finSum, pmMean_scale]
    _ = ∑ i, ∑ j, w i j / 4 := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : i = j
      · subst j; simp [hd]
      · rw [pmMean_bit_pair n i j h]; ring
    _ = _ := by simp only [Finset.sum_div]

theorem pmBit_bounds {n : ℕ} (x : Cube n) (i : Fin n) :
    0 ≤ pmBit x i ∧ pmBit x i ≤ 1 := by cases h : x i <;> norm_num [pmBit, h]

theorem pmEnergy_moment_bound (n : ℕ) (w : Fin n → Fin n → ℝ) (R : ℝ)
    (hsym : ∀ i j, w i j = w j i) (hd : ∀ i, w i i = 0)
    (hw : ∀ i j, 0 ≤ w i j) (hr : ∀ i, ∑ j, w i j ≤ R) :
    pmMean n (fun x => (pmEnergy w (pmBit x) - (∑ i, ∑ j, w i j)/4)^2) ≤
      R * ∑ i, ∑ j, w i j := by
  let r (i : Fin n) := ∑ j, w i j
  have hr0 (i) : 0 ≤ r i := Finset.sum_nonneg fun j _ => hw i j
  have hv := pmMean_variance_bd n (fun x => pmEnergy w (pmBit x)) (fun i => 2*r i) (by
    intro i x y h
    have hu : Function.update (pmBit x) i 0 = Function.update (pmBit y) i 0 := by
      funext j
      by_cases e : j = i
      · subst j; simp
      · simp [Function.update, e, pmBit, h j e]
    have hl := pmEnergy_delete_lower w (pmBit x) i (r i) hsym (hd i) hw (pmBit_bounds x)
      (le_refl _)
    rw [hu] at hl
    have hy := pmEnergy_delete w (pmBit y) i hsym (hd i)
    have hp : 0 ≤ (∑ j, w i j * pmBit y j) * pmBit y i :=
      mul_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hw i j) (pmBit_bounds y j).1)
        (pmBit_bounds y i).1
    linarith only [hl, hy, hp])
  rw [← pmMean_energy n w hd, pmMean_center]
  apply hv.trans
  calc
    _ ≤ (∑ i, R * r i * 4) / 4 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply Finset.sum_le_sum
      intro i _
      nlinarith only [mul_le_mul_of_nonneg_right (hr i) (hr0 i)]
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]; ring

theorem pm_all_deletions (n : ℕ) (w : Fin n → Fin n → ℝ) (R W : ℝ)
    (hsym : ∀ i j, w i j = w j i) (hd : ∀ i, w i i = 0)
    (hw : ∀ i j, 0 ≤ w i j) (hr : ∀ i, ∑ j, w i j ≤ R)
    (hW : (∑ i, ∑ j, w i j) = W) (hsize : 32*R ≤ W) :
    (W/16)^2 * pmMean n (fun x => if ∃ t : Fin n,
      pmEnergy w (Function.update (pmBit x) t 0) < W/8 then 1 else 0) ≤ R*W := by
  classical
  let bad (x : Cube n) : ℝ := if ∃ t : Fin n,
    pmEnergy w (Function.update (pmBit x) t 0) < W/8 then 1 else 0
  have hW0 : 0 ≤ W := hW ▸ Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hw i j))
  have h (x : Cube n) : (W/16)^2 * bad x ≤ (pmEnergy w (pmBit x) - W/4)^2 := by
    dsimp only [bad]
    split_ifs with he
    · obtain ⟨t, ht⟩ := he
      have hl := pmEnergy_delete_lower w (pmBit x) t R hsym (hd t) hw (pmBit_bounds x) (hr t)
      have ha : W/16 ≤ W/4 - pmEnergy w (pmBit x) := by linarith only [ht, hl, hsize]
      have hb := pow_le_pow_left₀ (show 0 ≤ W/16 by positivity) ha 2
      linarith only [hb]
    · simpa only [mul_zero] using sq_nonneg (pmEnergy w (pmBit x) - W/4)
  have hc := pmMean_sub_le n (fun x => (W/16)^2 * bad x)
    (fun x => (pmEnergy w (pmBit x) - W/4)^2) 0 (fun x => sub_nonpos.mpr (h x))
  rw [pmMean_scale] at hc
  have hv := pmEnergy_moment_bound n w R hsym hd hw hr
  rw [hW] at hv
  exact (sub_nonpos.mp hc).trans hv
```

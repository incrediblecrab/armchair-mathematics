```lean
noncomputable def pmMean : (n : ℕ) → (Cube n → ℝ) → ℝ
  | 0, f => f (fun i => Fin.elim0 i)
  | n+1, f => (pmMean n (fun x => f (Fin.cons false x)) +
                pmMean n (fun x => f (Fin.cons true x))) / 2

theorem pmMean_eq_sum (n : ℕ) (f : Cube n → ℝ) :
    pmMean n f = (∑ x, f x) / (2 : ℝ)^n := by
  induction n with
  | zero => simp [pmMean]
  | succ n ih =>
    rw [← (blockSplitCube n).sum_comp f, Fintype.sum_prod_type]
    change _ = (∑ b : Bool, ∑ x : Cube n, f (Fin.cons b x)) / _
    rw [Fintype.sum_bool]
    simp only [pmMean, ih, pow_succ]
    field_simp <;> ring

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
```

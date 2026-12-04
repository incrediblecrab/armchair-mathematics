```lean
noncomputable def fhMean {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ a, f a) / (Fintype.card α : ℝ)

private theorem fhMean_scale {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    fhMean (fun a => c * f a) = c * fhMean f := by
  unfold fhMean
  rw [← Finset.mul_sum]
  ring

private theorem fhMean_sum {α ι : Type*} [Fintype α] [Fintype ι] (f : ι → α → ℝ) :
    fhMean (fun a => ∑ i, f i a) = ∑ i, fhMean (f i) := by
  unfold fhMean
  rw [Finset.sum_comm, Finset.sum_div]

private theorem fhMean_prod {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (f : ι → α → ℝ) :
    fhMean (fun h : ι → α => ∏ i, f i (h i)) = ∏ i, fhMean (f i) := by
  classical
  have H : (∏ i, ∑ a, f i a) = ∑ h : ι → α, ∏ i, f i (h i) := by
    rw [Fintype.prod_sum]
  simp only [fhMean, ← H, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fun, Nat.cast_pow]

private theorem fhSwapMean {α : Type*} [Fintype α] (H : α → α → ℝ) :
    (∑ a, fhMean (fun b => H a b)) = ∑ b, fhMean (fun a => H a b) := by
  unfold fhMean
  rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_comm]

def fhBit (s x : Bool) : ℝ := if s then (if x then 1 else -1) else 1

noncomputable def fhChi {n : ℕ} (s x : Cube n) : ℝ :=
  ∏ i, fhBit (s i) (x i)

noncomputable def fhCoef {n : ℕ} (g : Cube n → ℝ) (s : Cube n) : ℝ :=
  fhMean (fun x => g x * fhChi s x)

def fhShift {n : ℕ} (t x : Cube n) : Cube n := fun i =>
  if t i then x i else !(x i)

def fhLevel {n : ℕ} (s : Cube n) : ℕ :=
  (Finset.univ.filter fun i => s i = true).card

private theorem fhOrthog {n : ℕ} (x y : Cube n) :
    fhMean (fun s : Cube n => fhChi s x * fhChi s y) =
      if x = y then 1 else 0 := by
  classical
  have bit (a b : Bool) :
      fhMean (fun q : Bool => fhBit q a * fhBit q b) = if a = b then 1 else 0 := by
    cases a <;> cases b <;> norm_num [fhMean, Fintype.sum_bool, fhBit]
  calc
    _ = fhMean (fun s : Cube n => ∏ i, fhBit (s i) (x i) * fhBit (s i) (y i)) := by
      apply congrArg fhMean
      funext s
      exact Finset.prod_mul_distrib.symm
    _ = ∏ i, fhMean (fun q : Bool => fhBit q (x i) * fhBit q (y i)) :=
      fhMean_prod (fun i q => fhBit q (x i) * fhBit q (y i))
    _ = _ := by
      simp only [bit]
      by_cases h : x = y
      · subst y
        simp
      · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
          by_contra! h'
          exact h (funext h')
        rw [if_neg h]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem fhInversion {n : ℕ} (g : Cube n → ℝ) (x : Cube n) :
    (∑ s, fhCoef g s * fhChi s x) = g x := by
  classical
  have expand (s : Cube n) : fhCoef g s * fhChi s x =
      fhMean (fun y => g y * (fhChi s y * fhChi s x)) := by
    unfold fhCoef
    rw [mul_comm, ← fhMean_scale]
    apply congrArg fhMean
    funext y
    ring
  calc
    _ = ∑ s : Cube n, fhMean (fun y => g y * (fhChi s y * fhChi s x)) :=
      Finset.sum_congr rfl fun s _ => expand s
    _ = ∑ y : Cube n, fhMean (fun s => g y * (fhChi s y * fhChi s x)) :=
      fhSwapMean (fun s y => g y * (fhChi s y * fhChi s x))
    _ = g x := by simp_rw [fhMean_scale, fhOrthog]; simp [mul_ite]

private theorem fhChi_shift {n : ℕ} (s t x : Cube n) :
    fhChi s (fhShift t x) = fhChi s t * fhChi s x := by
  unfold fhChi
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases hs : s i <;> cases ht : t i <;> cases hx : x i <;>
    norm_num [fhShift, fhBit, hs, ht, hx]

theorem fhCorrelation {n : ℕ} (g : Cube n → ℝ) (t : Cube n) :
    fhMean (fun x => g x * g (fhShift t x)) =
      ∑ s, (fhCoef g s)^2 * fhChi s t := by
  classical
  let F (s x : Cube n) := (fhCoef g s * fhChi s t) * (g x * fhChi s x)
  calc
    _ = fhMean (fun x => ∑ s, F s x) := by
      apply congrArg fhMean
      funext x
      rw [← fhInversion g (fhShift t x), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [fhChi_shift]
      dsimp only [F]
      ring
    _ = ∑ s, fhMean (F s) := fhMean_sum F
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      dsimp only [F]
      rw [fhMean_scale]
      change (fhCoef g s * fhChi s t) * fhCoef g s = _
      ring

theorem fhParseval {n : ℕ} (g : Cube n → ℝ) :
    fhMean (fun x => (g x)^2) = ∑ s, (fhCoef g s)^2 := by
  let t : Cube n := fun _ => true
  have sh (x : Cube n) : fhShift t x = x := by funext i; simp [fhShift, t]
  have ch (s : Cube n) : fhChi s t = 1 := by
    unfold fhChi
    apply Finset.prod_eq_one
    intro i _
    cases h : s i <;> simp [fhBit, t, h]
  simpa only [sh, ch, mul_one, pow_two] using fhCorrelation g t

def fhHashStep {n m : ℕ} (j : Fin m) (h : Fin n → Fin m) : Cube n :=
  fun i => decide (h i ≠ j)

theorem fhHashMultiplier {n m : ℕ} (j : Fin m) (s : Cube n) :
    fhMean (fun h : Fin n → Fin m => fhChi s (fhHashStep j h)) =
      (1-2/(m : ℝ))^(fhLevel s) := by
  classical
  have hm : 0 < m := Nat.zero_lt_of_lt j.isLt
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have bit (q : Bool) : fhMean (fun a : Fin m => fhBit q (decide (a ≠ j))) =
      if q then 1-2/(m : ℝ) else 1 := by
    cases q with
    | false => simp [fhMean, fhBit, hmR]
    | true =>
      have eqn (a : Fin m) : fhBit true (decide (a ≠ j)) =
          1 - (if a = j then (2 : ℝ) else 0) := by
        by_cases ha : a = j <;> norm_num [fhBit, ha]
      simp only [fhMean, eqn, Finset.sum_sub_distrib]
      simp
      <;> field_simp [hmR]
  calc
    _ = ∏ i : Fin n, fhMean (fun a : Fin m => fhBit (s i) (decide (a ≠ j))) :=
      fhMean_prod (fun i a => fhBit (s i) (decide (a ≠ j)))
    _ = ∏ i : Fin n, if s i then 1-2/(m : ℝ) else 1 := by simp_rw [bit]
    _ = _ := by rw [← Finset.prod_filter]; simp [fhLevel]

theorem fhHashedCorrelation {n m : ℕ} (g : Cube n → ℝ) (j : Fin m) :
    fhMean (fun h : Fin n → Fin m =>
      fhMean (fun x => g x * g (fhShift (fhHashStep j h) x))) =
      ∑ s, (fhCoef g s)^2 * (1-2/(m : ℝ))^(fhLevel s) := by
  simp_rw [fhCorrelation]
  rw [fhMean_sum (fun s (h : Fin n → Fin m) => (fhCoef g s)^2 * fhChi s (fhHashStep j h))]
  simp_rw [fhMean_scale, fhHashMultiplier]

private theorem fhDampedBernoulli (r : ℝ) (hr : r ≤ 1) (j : ℕ) :
    (1-r)^j * (1+(j:ℝ)*r) ≤ 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : (1-r)*(1+((j:ℝ)+1)*r) ≤ 1+(j:ℝ)*r := by
      nlinarith only [mul_nonneg (show 0 ≤ (j:ℝ)+1 by positivity) (sq_nonneg r)]
    calc
      _ = (1-r)^j * ((1-r)*(1+((j:ℝ)+1)*r)) := by rw [Nat.cast_succ, pow_succ, mul_assoc]
      _ ≤ (1-r)^j * (1+(j:ℝ)*r) :=
        mul_le_mul_of_nonneg_left h (pow_nonneg (sub_nonneg.mpr hr) _)
      _ ≤ 1 := ih

theorem fhMultiplierHalf {k j : ℕ} (hk : 1 ≤ k) (hj : k ≤ j) :
    (1-1/(k:ℝ))^j ≤ 1/2 := by
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h0 : (0:ℝ) < k := by linarith
  have hr : 1/(k:ℝ) ≤ 1 := (div_le_iff₀ h0).2 (by simpa using h1)
  have hscale : (1:ℝ) ≤ (j:ℝ)*(1/(k:ℝ)) := by
    calc
      (1:ℝ) = (k:ℝ)*(1/(k:ℝ)) := by field_simp [h0.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by positivity)
  have h := mul_le_mul_of_nonneg_left
    (show (2:ℝ) ≤ 1+(j:ℝ)*(1/(k:ℝ)) by linarith)
    (pow_nonneg (sub_nonneg.mpr hr) j)
  linarith only [h, fhDampedBernoulli (1/(k:ℝ)) hr j]

noncomputable def fhWalshTail {n : ℕ} (g : Cube n → ℝ) (k : ℕ) : ℝ :=
  ∑ s : Cube n, if k ≤ fhLevel s then (fhCoef g s)^2 else 0

theorem fhHashedTail {n k : ℕ} (g : Cube n → ℝ) (hk : 1 ≤ k) (j : Fin (2*k)) :
    let R := fhMean (fun h : Fin n → Fin (2*k) =>
      fhMean (fun x => g x * g (fhShift (fhHashStep j h) x)))
    0 ≤ R ∧ fhWalshTail g k ≤ 2 * (fhMean (fun x => (g x)^2) - R) := by
  classical
  dsimp only
  rw [fhHashedCorrelation, fhParseval]
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h0 : (0 : ℝ) < k := by linarith
  have hbase : 0 ≤ 1-1/(k:ℝ) :=
    sub_nonneg.mpr ((div_le_iff₀ h0).2 (by simpa using h1))
  have he : 1-2/((2*k : ℕ) : ℝ) = 1-1/(k:ℝ) := by
    push_cast
    field_simp [h0.ne'] <;> ring
  rw [he]
  constructor
  · exact Finset.sum_nonneg fun s _ => mul_nonneg (sq_nonneg _) (pow_nonneg hbase _)
  · unfold fhWalshTail
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro s _
    by_cases hs : k ≤ fhLevel s
    · rw [if_pos hs]
      linarith only [mul_le_mul_of_nonneg_left (fhMultiplierHalf hk hs) (sq_nonneg (fhCoef g s))]
    · rw [if_neg hs]
      have hle : (1-1/(k:ℝ))^(fhLevel s) ≤ 1 :=
        pow_le_one₀ hbase (by linarith [one_div_pos.mpr h0])
      linarith only [mul_le_mul_of_nonneg_left hle (sq_nonneg (fhCoef g s))]
```

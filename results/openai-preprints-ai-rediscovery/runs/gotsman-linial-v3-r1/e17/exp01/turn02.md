```lean
noncomputable def pvAlive (t : ℝ) : ℝ := if t = 0 then 0 else 1

noncomputable def pvHits {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  ∑ x, pvAlive (f x)

def pvOrder : (n : ℕ) → Cube n → ℕ
  | 0, _ => 0
  | n+1, s => (if s 0 then 1 else 0) + pvOrder n (fun j => s j.succ)

-- Coefficients indexed by masks; a true bit includes the corresponding variable.
noncomputable def pvSeries : (n : ℕ) → (Cube n → ℝ) → Cube n → ℝ
  | 0, a, _ => a (fun i => Fin.elim0 i)
  | n+1, a, x =>
    pvSeries n (fun s => a (Fin.cons false s)) (fun j => x j.succ) +
    cubeCoord x 0 * pvSeries n (fun s => a (Fin.cons true s)) (fun j => x j.succ)

private theorem pvSeriesZero (n : ℕ) (x : Cube n) :
    pvSeries n (fun _ => 0) x = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pvSeries, ih]

private theorem pvPairHits (u v : ℝ) :
    pvAlive v ≤ pvAlive (u+v) + pvAlive (u-v) := by
  unfold pvAlive
  split_ifs <;> first | norm_num | exfalso <;> apply_assumption <;> linarith

private theorem pvPivotSum {n : ℕ} (F : Cube (n+1) → ℝ) :
    (∑ x, F x) =
      (∑ x : Cube n, F (Fin.cons true x)) + ∑ x : Cube n, F (Fin.cons false x) := by
  rw [← (blockSplitCube n).sum_comp F, Fintype.sum_prod_type]
  change (∑ s : Bool, ∑ x : Cube n, F (Fin.cons s x)) = _
  rw [Fintype.sum_bool] <;> ring

-- If the reconstructed score has degree at most d+1 globally, a discrepancy
-- on fewer than 2^(-d-1) of all inputs is impossible, irrespective of K.
theorem pvSparseFloor (n D : ℕ) (a : Cube n → ℝ)
    (hdeg : ∀ s, D < pvOrder n s → a s = 0)
    (hnz : ∃ x, pvSeries n a x ≠ 0) :
    (2 : ℝ)^n ≤ (2 : ℝ)^D * pvHits (pvSeries n a) := by
  classical
  induction n generalizing D with
  | zero =>
    obtain ⟨x, hx⟩ := hnz
    have hone : 1 ≤ pvHits (pvSeries 0 a) := by
      calc
        1 = pvAlive (pvSeries 0 a x) := by simp [pvAlive, hx]
        _ ≤ _ := Finset.single_le_sum
          (fun (i : Cube 0) (_ : i ∈ (Finset.univ : Finset (Cube 0))) =>
            show 0 ≤ pvAlive (pvSeries 0 a i) by unfold pvAlive; split <;> norm_num)
          (Finset.mem_univ x)
    calc
      (2 : ℝ)^0 = 1 * 1 := by norm_num
      _ ≤ _ := mul_le_mul (one_le_pow₀ (by norm_num)) hone (by norm_num) (by positivity)
  | succ n ih =>
    let l (s : Cube n) := a (Fin.cons false s)
    let h (s : Cube n) := a (Fin.cons true s)
    let U := pvSeries n l
    let V := pvSeries n h
    have he (b : Bool) (x : Cube n) :
        pvSeries (n+1) a (Fin.cons b x) =
          if b then U x + V x else U x - V x := by
      cases b <;> simp [pvSeries, U, V, l, h, cubeCoord, sub_eq_add_neg]
    have pair : pvHits (pvSeries (n+1) a) =
        ∑ x : Cube n, (pvAlive (U x + V x) + pvAlive (U x - V x)) := by
      unfold pvHits
      rw [pvPivotSum, Finset.sum_add_distrib]
      simp [he]
    have hl (s : Cube n) (hs : D < pvOrder n s) : l s = 0 := by
      apply hdeg
      simpa [pvOrder] using hs
    by_cases hz : ∀ x, V x = 0
    · have hu : ∃ x, U x ≠ 0 := by
        obtain ⟨x, hx⟩ := hnz
        refine ⟨fun j => x j.succ, ?_⟩
        intro hu
        change U (fun j => x j.succ) + cubeCoord x 0 * V (fun j => x j.succ) ≠ 0 at hx
        exact hx (by rw [hu, hz, mul_zero, add_zero])
      have bound : (2 : ℝ)^n ≤ (2 : ℝ)^D * pvHits U := ih D l hl hu
      rw [pair]
      simp only [hz, add_zero, sub_zero, Finset.sum_add_distrib]
      change (2 : ℝ)^(n+1) ≤ (2 : ℝ)^D * (pvHits U + pvHits U)
      rw [pow_succ]
      linarith only [bound]
    · obtain ⟨x, hx⟩ := not_forall.mp hz
      cases D with
      | zero =>
        have hh : h = fun _ => 0 := by
          funext s
          apply hdeg
          simp [pvOrder]
        exact False.elim (hx (by simp [V, hh, pvSeriesZero]))
      | succ D =>
        have hh (s : Cube n) (hs : D < pvOrder n s) : h s = 0 := by
          apply hdeg
          have ht : D+1 < 1 + pvOrder n s := by omega
          simpa [pvOrder] using ht
        have bound : (2 : ℝ)^n ≤ (2 : ℝ)^D * pvHits V := ih D h hh ⟨x, hx⟩
        have cover : pvHits V ≤ pvHits (pvSeries (n+1) a) := by
          rw [pair]
          exact Finset.sum_le_sum fun z _ => pvPairHits (U z) (V z)
        have scaled := mul_le_mul_of_nonneg_left cover (show 0 ≤ (2 : ℝ)^D by positivity)
        simp only [pow_succ]
        linarith only [bound, scaled]

theorem pvSparseUnique {n D : ℕ} (f q : Cube n → ℝ) (a : Cube n → ℝ)
    (hdeg : ∀ s, D < pvOrder n s → a s = 0)
    (hr : ∀ x, f x - q x = pvSeries n a x)
    (hclose : (2 : ℝ)^D * pvHits (fun x => f x - q x) < (2 : ℝ)^n) :
    f = q := by
  classical
  by_contra hn
  have hw : ∃ x, pvSeries n a x ≠ 0 := by
    by_contra! hz
    exact hn (funext fun x => sub_eq_zero.mp ((hr x).trans (hz x)))
  have he : (fun x => f x - q x) = pvSeries n a := funext hr
  rw [he] at hclose
  exact (not_lt_of_ge (pvSparseFloor n D a hdeg hw)) hclose
```

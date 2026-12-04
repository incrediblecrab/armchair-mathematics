```lean
noncomputable def pvAlive (t : ℝ) : ℝ := if t = 0 then 0 else 1

noncomputable def pvHits {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  ∑ x, pvAlive (f x)

def pvOrder : (n : ℕ) → Cube n → ℕ
  | 0, _ => 0
  | n+1, s => (if s 0 then 1 else 0) + pvOrder n (fun j => s j.succ)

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
  by_cases hv : v = 0
  · subst v
    by_cases hu : u = 0 <;> norm_num [pvAlive, hu]
  by_cases hp : u+v = 0
  · have hm : u-v ≠ 0 := by
      intro he
      exact hv (by linarith)
    simp [pvAlive, hv, hp, hm]
  · unfold pvAlive
    rw [if_neg hv, if_neg hp]
    split <;> norm_num

private theorem pvPivotSum {n : ℕ} (F : Cube (n+1) → ℝ) :
    (∑ x, F x) =
      (∑ x : Cube n, F (Fin.cons true x)) + ∑ x : Cube n, F (Fin.cons false x) := by
  rw [← (blockSplitCube n).sum_comp F, Fintype.sum_prod_type]
  change (∑ s : Bool, ∑ x : Cube n, F (Fin.cons s x)) = _
  rw [Fintype.sum_bool]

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

theorem pvCostSum {Y : Type*} [Fintype Y] (s : Y → ℕ) (R : Y → ℝ)
    (hmin : ∀ y, 1 ≤ s y) (hbalance : ∑ y, ((s y : ℝ)-2) = 0)
    (hcap : ∀ y, R y ≤ (s y : ℝ)+2) (hgood : ∀ y, s y = 2 → R y ≤ 0) :
    ∑ y, R y ≤ 8 * ∑ y, if s y = 1 then (1 : ℝ) else 0 := by
  classical
  calc
    _ ≤ ∑ y, (8 * (if s y = 1 then (1 : ℝ) else 0) + 5*((s y : ℝ)-2)) := by
      apply Finset.sum_le_sum
      intro y _
      by_cases h₁ : s y = 1
      · have hh := hcap y
        norm_num [h₁] at hh ⊢
        exact hh
      by_cases h₂ : s y = 2
      · simpa [h₂] using hgood y h₂
      · have ht : 3 ≤ s y := by have := hmin y; omega
        have ht' : (3 : ℝ) ≤ (s y : ℝ) := by exact_mod_cast ht
        rw [if_neg h₁]
        linarith [hcap y]
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hbalance, mul_zero, add_zero]

private theorem pvHitsSub {n : ℕ} (u v : Cube n → ℝ) :
    pvHits (fun x => u x - v x) ≤ pvHits u + pvHits v := by
  unfold pvHits
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  by_cases hu : u x = 0
  · by_cases hv : v x = 0 <;> simp [pvAlive, hu, hv]
  · by_cases hv : v x = 0
    · simp [pvAlive, hu, hv]
    · by_cases he : u x - v x = 0 <;> simp [pvAlive, hu, hv, he]

theorem pvFixedRigidity {d m : ℕ} (e : (Cube m × Cube d) ≃ Cube (d+m))
    (p q : Cube (d+m) → ℝ) (s : Cube m → ℕ) (a : Cube (d+m) → ℝ)
    (hmin : ∀ y, 1 ≤ s y) (hbalance : ∑ y, ((s y : ℝ)-2) = 0)
    (hp : ∀ y, pvHits (fun x => p (e (y,x))) = (s y : ℝ))
    (hq : ∀ y, pvHits (fun x => q (e (y,x))) ≤ 2)
    (hgood : ∀ y, s y = 2 → ∀ x, p (e (y,x)) = q (e (y,x)))
    (hdeg : ∀ t, d+1 < pvOrder (d+m) t → a t = 0)
    (hr : ∀ z, p z - q z = pvSeries (d+m) a z)
    (hsmall : 16 * (∑ y, if s y = 1 then (1 : ℝ) else 0) < (2 : ℝ)^m) :
    p = q := by
  classical
  let R (y : Cube m) := pvHits (fun x : Cube d => p (e (y,x)) - q (e (y,x)))
  have hcap (y : Cube m) : R y ≤ (s y : ℝ)+2 :=
    (pvHitsSub (fun x => p (e (y,x))) (fun x => q (e (y,x)))).trans
      (add_le_add (hp y).le (hq y))
  have hz (y : Cube m) (hy : s y = 2) : R y ≤ 0 := by
    simp [R, hgood y hy, pvHits, pvAlive]
  have hsum : pvHits (fun z => p z - q z) = ∑ y, R y := by
    unfold R pvHits
    rw [← e.sum_comp (fun z => pvAlive (p z - q z)), Fintype.sum_prod_type]
  apply pvSparseUnique p q a hdeg hr
  rw [hsum]
  calc
    _ ≤ (2 : ℝ)^(d+1) * (8 * ∑ y, if s y = 1 then (1 : ℝ) else 0) :=
      mul_le_mul_of_nonneg_left (pvCostSum s R hmin hbalance hcap hz) (by positivity)
    _ = (2 : ℝ)^d * (16 * ∑ y, if s y = 1 then (1 : ℝ) else 0) := by
      rw [pow_succ]
      ring
    _ < (2 : ℝ)^(d+m) := by
      rw [pow_add]
      exact mul_lt_mul_of_pos_left hsmall (by positivity)

-- A frozen assignment is defective if its two scores differ anywhere.
-- A support floor within each defective assignment controls the *actual hits*
-- there, without assuming that each frozen assignment has mean hit count two.
theorem pvFrozenBudget {Z Y : Type*} [Fintype Z] [Fintype Y]
    (s : Z × Y → ℕ) (R : Z × Y → ℝ) (B : Z → Prop) [DecidablePred B]
    (L : ℝ) (hL : 0 ≤ L) (hR : ∀ u, 0 ≤ R u)
    (hmin : ∀ u, 1 ≤ s u) (hbalance : ∑ u, ((s u : ℝ)-2) = 0)
    (hcap : ∀ u, R u ≤ (s u : ℝ)+2) (hgood : ∀ u, s u = 2 → R u ≤ 0)
    (hfloor : ∀ z, B z → (∑ _y : Y, (1 : ℝ)) ≤ L * ∑ y : Y, R (z,y)) :
    (∑ u : Z × Y, if B u.1 then (s u : ℝ) else 0) ≤
      (16*L+1) * ∑ u, if s u = 1 then (1 : ℝ) else 0 := by
  classical
  let one (u : Z × Y) : ℝ := if s u = 1 then 1 else 0
  let surplus (u : Z × Y) : ℝ := ((s u : ℝ)-2) + one u
  have hs0 (u : Z × Y) : 0 ≤ surplus u := by
    by_cases h : s u = 1
    · norm_num [surplus, one, h]
    · have hh : 2 ≤ s u := by have := hmin u; omega
      have hh' : (2 : ℝ) ≤ (s u : ℝ) := by exact_mod_cast hh
      simpa [surplus, one, h] using sub_nonneg.mpr hh'
  have hs : ∑ u, surplus u = ∑ u, one u := by
    simp only [surplus, Finset.sum_add_distrib, hbalance, zero_add]
  have mass : (∑ u : Z × Y, if B u.1 then (1 : ℝ) else 0) ≤ L * ∑ u, R u := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro z _
    by_cases hb : B z
    · simpa only [if_pos hb] using hfloor z hb
    · simp only [if_neg hb, Finset.sum_const_zero]
      exact mul_nonneg hL (Finset.sum_nonneg fun y _ => hR (z,y))
  have cover (u : Z × Y) :
      (if B u.1 then (s u : ℝ) else 0) ≤
        2 * (if B u.1 then (1 : ℝ) else 0) + surplus u := by
    by_cases hb : B u.1
    · simp only [if_pos hb, mul_one, surplus]
      have h : 0 ≤ one u := by unfold one; split <;> norm_num
      linarith only [h]
    · simpa [hb] using hs0 u
  have htotal := Finset.sum_le_sum (s := Finset.univ) (fun u _ => cover u)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hs] at htotal
  have cost : (∑ u, R u) ≤ 8 * ∑ u, one u :=
    pvCostSum s R hmin hbalance hcap hgood
  have hm := mass.trans (mul_le_mul_of_nonneg_left cost hL)
  change _ ≤ (16*L+1) * ∑ u, one u
  linarith only [htotal, hm]
```

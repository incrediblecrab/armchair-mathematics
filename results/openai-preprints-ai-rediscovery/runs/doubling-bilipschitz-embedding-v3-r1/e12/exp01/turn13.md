```lean
namespace SparsePeel

noncomputable def live {I : Type*} [Fintype I] (v : I → ℝ) : Finset I := by
  classical
  exact Finset.univ.filter fun i => v i ≠ 0

@[simp] theorem mem_live {I : Type*} [Fintype I] {v : I → ℝ} {i : I} :
    i ∈ live v ↔ v i ≠ 0 := by
  classical
  simp [live]

private theorem has_pivot {I : Type*} [Fintype I] (v : I → ℝ)
    (H : (live v).Nonempty) :
    ∃ i ∈ live v, ∀ j ∈ live v, |v i| ≤ |v j| :=
  Finset.exists_min_image (live v) (fun i => |v i|) H

noncomputable def level {I : Type*} [Fintype I] (s : ℕ) (v : I → ℝ) : ℝ := by
  classical
  exact if H : (live v).card = s ∧ (live v).Nonempty then
    |v (Classical.choose (has_pivot v H.2))| else 0

theorem level_spec {I : Type*} [Fintype I] (s : ℕ) (v : I → ℝ) :
    0 ≤ level s v ∧
    (∀ i ∈ live v, level s v ≤ |v i|) ∧
    (0 < level s v → (live v).card = s ∧ (live v).Nonempty) ∧
    ((live v).card = s → (live v).Nonempty → ∃ i ∈ live v, level s v = |v i|) := by
  classical
  unfold level
  split_ifs with H
  · have T := Classical.choose_spec (has_pivot v H.2)
    exact ⟨abs_nonneg _, T.2, fun _ => H, fun _ _ => ⟨_, T.1, rfl⟩⟩
  · exact ⟨le_rfl, fun i _ => abs_nonneg _, fun h => (lt_irrefl _ h).elim,
      fun hc he => (H ⟨hc, he⟩).elim⟩

theorem live_eq_of_close {I : Type*} [Fintype I] (s : ℕ) (v w : I → ℝ)
    (hw : (live w).card ≤ s) (d : ℝ) (hd : 0 ≤ d)
    (err : ∀ i, |v i - w i| ≤ d) (close : d < level s v) :
    live v = live w := by
  classical
  have V := level_spec s v
  have sat := V.2.2.1 (hd.trans_lt close)
  apply Finset.eq_of_subset_of_card_le _ (hw.trans_eq sat.1.symm)
  intro i hi
  apply mem_live.mpr
  intro hzero
  have T := err i
  rw [hzero, sub_zero] at T
  exact (not_le_of_gt close) ((V.2.1 i hi).trans T)

theorem level_shift {I : Type*} [Fintype I] (s : ℕ) (v w : I → ℝ)
    (hw : (live w).card ≤ s) (d : ℝ) (hd : 0 ≤ d) (err : ∀ i, |v i - w i| ≤ d) :
    level s v ≤ level s w + d := by
  by_cases H : d < level s v
  · have he := live_eq_of_close s v w hw d hd err H
    have V := level_spec s v
    have sat := V.2.2.1 (hd.trans_lt H)
    rw [he] at sat
    obtain ⟨i, hi, hwi⟩ := (level_spec s w).2.2.2 sat.1 sat.2
    have hvi := V.2.1 i (he.symm ▸ hi)
    have T := abs_add_le (v i - w i) (w i)
    rw [sub_add_cancel] at T
    linarith only [hvi, hwi, T, err i]
  · linarith only [le_of_not_gt H, (level_spec s w).1]

noncomputable def shrink (t a : ℝ) : ℝ := max (a-t) 0 + min (a+t) 0

theorem shrink_zero {t a : ℝ} (H : |a| ≤ t) : shrink t a = 0 := by
  obtain ⟨lo, hi⟩ := abs_le.mp H
  rw [shrink, max_eq_right (by linarith), min_eq_right (by linarith), add_zero]

theorem shrink_displacement (a t : ℝ) (ht : 0 ≤ t) : |a - shrink t a| ≤ t := by
  simp only [shrink, max_def, min_def]
  split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith

theorem shrink_lip (a b t u : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    |shrink t a - shrink u b| ≤ |a-b| + |t-u| := by
  have A := le_abs_self (a-b)
  have B := neg_abs_le (a-b)
  have C := le_abs_self (t-u)
  have D := neg_abs_le (t-u)
  have E := abs_nonneg (a-b)
  have F := abs_nonneg (t-u)
  simp only [shrink, max_def, min_def]
  split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith

noncomputable def peel {I : Type*} [Fintype I] (s : ℕ) (v : I → ℝ) (i : I) : ℝ :=
  shrink (level s v) (v i)

theorem peel_card {I : Type*} [Fintype I] (s : ℕ) (v : I → ℝ)
    (hv : (live v).card ≤ s+1) : (live (peel (s+1) v)).card ≤ s := by
  classical
  have V := level_spec (s+1) v
  have sub : live (peel (s+1) v) ⊆ live v := by
    intro j hj
    apply mem_live.mpr
    intro hz
    exact (mem_live.mp hj) (shrink_zero (by simpa only [hz, abs_zero] using V.1))
  by_cases H : (live v).card = s+1
  · have ne : (live v).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i, hi, hp⟩ := V.2.2.2 H ne
    have kill : peel (s+1) v i = 0 := shrink_zero hp.ge
    have sub' : live (peel (s+1) v) ⊆ (live v).erase i := by
      intro j hj
      refine Finset.mem_erase.mpr ⟨?_, sub hj⟩
      intro he
      subst j
      exact (mem_live.mp hj) kill
    have hc := Finset.card_le_card sub'
    rw [Finset.card_erase_of_mem hi, H] at hc
    omega
  · have hc := Finset.card_le_card sub
    omega

theorem shrink_recover (a b t u : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (H : (t ≤ a ∧ u ≤ b) ∨ (a ≤ -t ∧ b ≤ -u) ∨ (a = 0 ∧ b = 0)) :
    |a-b| ≤ |shrink t a - shrink u b| + |t-u| := by
  rcases H with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨rfl, rfl⟩
  · simp only [shrink, max_eq_left (sub_nonneg.mpr ha), max_eq_left (sub_nonneg.mpr hb),
      min_eq_right (by linarith : 0 ≤ a+t), min_eq_right (by linarith : 0 ≤ b+u), add_zero]
    convert abs_add_le ((a-t)-(b-u)) (t-u) using 2 <;> ring
  · simp only [shrink, max_eq_right (by linarith : a-t ≤ 0),
      max_eq_right (by linarith : b-u ≤ 0), min_eq_left (by linarith : a+t ≤ 0),
      min_eq_left (by linarith : b+u ≤ 0), zero_add]
    have T := abs_sub_le ((a+t)-(b+u)) 0 (t-u)
    rw [sub_zero, zero_sub, abs_neg] at T
    convert T using 2 <;> ring
  · simp only [sub_self, abs_zero]
    positivity

theorem peel_local_recovery {I : Type*} [Fintype I] (s : ℕ) (v w : I → ℝ)
    (hw : (live w).card ≤ s) (d : ℝ) (hd : 0 ≤ d)
    (err : ∀ i, |v i - w i| ≤ d) (close : d < level s v) (i : I) :
    |v i - w i| ≤ |peel s v i - peel s w i| + |level s v - level s w| := by
  have he := live_eq_of_close s v w hw d hd err close
  have V := level_spec s v
  have W := level_spec s w
  apply shrink_recover _ _ _ _ V.1 W.1
  by_cases hi : i ∈ live v
  · have vi := V.2.1 i hi
    have wi := W.2.1 i (he ▸ hi)
    rcases lt_or_gt_of_ne (mem_live.mp hi) with H | H
    · rw [abs_of_neg H] at vi
      have hwneg : w i < 0 := by
        linarith only [vi, close, err i, neg_abs_le (v i - w i)]
      rw [abs_of_neg hwneg] at wi
      exact Or.inr (Or.inl ⟨by linarith only [vi], by linarith only [wi]⟩)
    · rw [abs_of_pos H] at vi
      have hwpos : 0 < w i := by
        linarith only [vi, close, err i, le_abs_self (v i - w i)]
      rw [abs_of_pos hwpos] at wi
      exact Or.inl ⟨vi, wi⟩
  · have hi' : i ∉ live w := he ▸ hi
    exact Or.inr (Or.inr ⟨not_ne_iff.mp (fun h => hi (mem_live.mpr h)),
      not_ne_iff.mp (fun h => hi' (mem_live.mpr h))⟩)

theorem peel_step_model {H I : Type*} [PseudoMetricSpace H] [Fintype I]
    (T : Finset (H × (I → ℝ))) (s : ℕ)
    (hs : ∀ x : T, (live x.val.2).card ≤ s+1) :
    ∃ Y : Finset ((H × ℝ) × (I → ℝ)), ∃ p : T → Y, ∃ t : T → ℝ,
      Function.Surjective p ∧ (∀ z : Y, (live z.val.2).card ≤ s) ∧
      (∀ x y, t x ≤ t y + dist x y) ∧
      (∀ x y, dist (p x) (p y) ≤ 2 * dist x y) ∧
      (∀ x y, t x ≤ t y + dist (p x) (p y)) ∧
      (∀ x y, dist x y < t x → dist x y ≤ 2 * dist (p x) (p y)) ∧
      ∀ x y, dist x y ≤ 2 * (dist (p x) (p y) + max (t x) (t y)) := by
  classical
  let u (x : T) := x.val.1
  let v (x : T) := x.val.2
  let t (x : T) := level (s+1) (v x)
  let w (x : T) := peel (s+1) (v x)
  let B (x : T) : (H × ℝ) × (I → ℝ) := ((u x, t x), w x)
  let Y := Finset.univ.image B
  let p (x : T) : Y := ⟨B x, Finset.mem_image_of_mem B (Finset.mem_univ x)⟩
  have onto : Function.Surjective p := by
    intro z
    obtain ⟨x, _, he⟩ := Finset.mem_image.mp z.property
    exact ⟨x, Subtype.ext he⟩
  have head (x y : T) : dist (u x) (u y) ≤ dist x y :=
    le_max_left (dist (u x) (u y)) (dist (v x) (v y))
  have coord (x y : T) (i : I) : |v x i - v y i| ≤ dist x y :=
    (dist_pi_le_iff (dist_nonneg : 0 ≤ dist x y)).mp
      (le_max_right (dist (u x) (u y)) (dist (v x) (v y))) i
  have source (x y : T) (D : ℝ) (hD : 0 ≤ D)
      (hu : dist (u x) (u y) ≤ D) (hv : ∀ i, |v x i - v y i| ≤ D) : dist x y ≤ D :=
    max_le hu ((dist_pi_le_iff hD).mpr hv)
  have shift (x y : T) : t x ≤ t y + dist x y :=
    level_shift (s+1) (v x) (v y) (hs y) _ dist_nonneg (coord x y)
  have tAbs (x y : T) : |t x - t y| ≤ dist x y := by
    have rev := shift y x
    rw [dist_comm y x] at rev
    exact abs_le.mpr ⟨by linarith only [rev], by linarith only [shift x y]⟩
  have tn (x : T) : 0 ≤ t x := (level_spec (s+1) (v x)).1
  have base (x y : T) (D : ℝ) (hD : 0 ≤ D) :
      dist (p x) (p y) ≤ D ↔
        (dist (u x) (u y) ≤ D ∧ |t x - t y| ≤ D) ∧ ∀ i, |w x i - w y i| ≤ D := by
    change max (max (dist (u x) (u y)) (dist (t x) (t y))) (dist (w x) (w y)) ≤ D ↔ _
    simp only [max_le_iff, dist_pi_le_iff hD, Real.dist_eq]
  have atBase (x y : T) := (base x y _ dist_nonneg).mp le_rfl
  refine ⟨Y, p, t, onto, ?_, shift, ?_, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨x, rfl⟩ := onto z
    exact peel_card s (v x) (hs x)
  · intro x y
    apply (base x y _ (by positivity)).mpr
    have hd : 0 ≤ dist x y := dist_nonneg
    refine ⟨⟨by linarith only [head x y, hd], by linarith only [tAbs x y, hd]⟩, ?_⟩
    intro i
    change |shrink (t x) (v x i) - shrink (t y) (v y i)| ≤ _
    linarith only [shrink_lip (v x i) (v y i) (t x) (t y) (tn x) (tn y), coord x y i, tAbs x y]
  · intro x y
    linarith only [(atBase x y).1.2, le_abs_self (t x - t y)]
  · intro x y hxy
    apply source x y _ (by positivity)
    · linarith only [(atBase x y).1.1, dist_nonneg (x := p x) (y := p y)]
    · intro i
      have recov : |v x i - v y i| ≤ |w x i - w y i| + |t x - t y| :=
        peel_local_recovery (s+1) (v x) (v y) (hs y) _ dist_nonneg (coord x y) hxy i
      linarith only [recov, (atBase x y).2 i, (atBase x y).1.2]
  · intro x y
    let D := dist (p x) (p y)
    let M := max (t x) (t y)
    have hx : t x ≤ M := le_max_left ..
    have hy : t y ≤ M := le_max_right ..
    have hM : 0 ≤ M := (tn x).trans hx
    have hD : 0 ≤ D := dist_nonneg
    change dist x y ≤ 2*(D+M)
    apply source x y _ (by positivity)
    · have h : dist (u x) (u y) ≤ D := (atBase x y).1.1
      linarith only [h, hD, hM]
    · intro i
      have left : |v x i - w x i| ≤ t x := shrink_displacement _ _ (tn x)
      have right : |w y i - v y i| ≤ t y := by
        rw [abs_sub_comm]
        exact shrink_displacement _ _ (tn y)
      have middle : |w x i - w y i| ≤ D := (atBase x y).2 i
      calc
        |v x i - v y i| = |((v x i - w x i) + (w x i - w y i)) + (w y i - v y i)| := by
          congr 1 <;> ring
        _ ≤ _ := (abs_add_le ..).trans (by
          linarith only [abs_add_le (v x i - w x i) (w x i - w y i), left, right, middle, hx, hy, hD])

end SparsePeel
```

```lean
theorem schur_two_anchor_cut
    (N : ℕ) (a b : ℕ → ℝ)
    (ha : ∑ i ∈ Finset.range N, a i = 1)
    (hb : ∑ i ∈ Finset.range N, b i = 1)
    (hcolumn : ∀ i < N, a i + b i ≤ 1) :
    ∃ d : ℕ, 0 < d ∧ d < N ∧
      1 / 4 ≤ max (∑ i ∈ Finset.range d, a i) (∑ i ∈ Finset.range d, b i) ∧
      1 / 4 ≤ max (1 - ∑ i ∈ Finset.range d, a i) (1 - ∑ i ∈ Finset.range d, b i) := by
  classical
  let A (k : ℕ) := ∑ i ∈ Finset.range k, a i
  let B (k : ℕ) := ∑ i ∈ Finset.range k, b i
  have h0 : A 0 + B 0 = 0 := by simp [A, B]
  have hN : A N + B N = 2 := by dsimp [A, B]; rw [ha, hb]; norm_num
  have hA (k : ℕ) : A (k + 1) = A k + a k := Finset.sum_range_succ ..
  have hB (k : ℕ) : B (k + 1) = B k + b k := Finset.sum_range_succ ..
  have hex : ∃ k : ℕ, k ≤ N ∧ 1 / 2 ≤ A k + B k := ⟨N, le_rfl, by linarith⟩
  let d := Nat.find hex
  have hd : d ≤ N ∧ 1 / 2 ≤ A d + B d := Nat.find_spec hex
  have hp : 0 < d := by
    by_contra! hn
    have he : d = 0 := by omega
    have h := hd.2
    rw [he, h0] at h
    norm_num at h
  have hu : A d + B d ≤ 3 / 2 := by
    cases he : d with
    | zero => rw [h0]; norm_num
    | succ k =>
      have hk : k < d := by omega
      have hkN : k < N := by omega
      have hprev : ¬ (k ≤ N ∧ 1 / 2 ≤ A k + B k) := Nat.find_min hex hk
      have hs : A k + B k < 1 / 2 := lt_of_not_ge (fun h => hprev ⟨hkN.le, h⟩)
      rw [hA, hB]
      linarith [hcolumn k hkN]
  have hlt : d < N := lt_of_le_of_ne hd.1 (by
    intro he
    rw [he, hN] at hu
    norm_num at hu)
  refine ⟨d, hp, hlt, ?_, ?_⟩
  · change 1 / 4 ≤ max (A d) (B d)
    linarith [le_max_left (A d) (B d), le_max_right (A d) (B d), hd.2]
  · change 1 / 4 ≤ max (1 - A d) (1 - B d)
    linarith [le_max_left (1 - A d) (1 - B d), le_max_right (1 - A d) (1 - B d)]

open Filter Topology in
theorem complementary_cut_forces_strong
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (Pj : ℕ → H →L[ℂ] H) (hcontr : ∀ j w, ‖Pj j w‖ ≤ ‖w‖)
    (hnest : ∀ j r, j ≤ r → ∀ w, Pj r (Pj j w) = Pj j w)
    (m r : ℕ → ℕ) (hmr : ∀ n, m n ≤ r n)
    (x y : ℕ → H) (u v : H) (hsum : ∀ n, x n + y n = u)
    (htail : Tendsto (fun n => ‖x n - Pj (m n) (x n)‖) atTop (𝓝 0))
    (hu : Tendsto (fun n => Pj (r n) u) atTop (𝓝 u))
    (htrunc : Tendsto (fun n => Pj (r n) (y n)) atTop (𝓝 v)) :
    Tendsto x atTop (𝓝 (u - v)) ∧ Tendsto y atTop (𝓝 v) := by
  have he : Tendsto (fun n => x n - Pj (r n) (x n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hlim := htail.add htail
    simp only [add_zero] at hlim
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
    have hid : x n - Pj (r n) (x n) =
        (x n - Pj (m n) (x n)) - Pj (r n) (x n - Pj (m n) (x n)) := by
      rw [map_sub, hnest _ _ (hmr n)]
      abel
    rw [hid]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (hcontr _ _))
  have hx : Tendsto x atTop (𝓝 (u - v)) := by
    have hl := he.add (hu.sub htrunc)
    rw [zero_add] at hl
    apply hl.congr
    intro n
    change x n - Pj (r n) (x n) + (Pj (r n) u - Pj (r n) (y n)) = x n
    rw [← hsum n, map_add]
    abel
  refine ⟨hx, ?_⟩
  have hl := (tendsto_const_nhds : Tendsto (fun _ : ℕ => u) atTop (𝓝 u)).sub hx
  rw [sub_sub_cancel] at hl
  apply hl.congr
  intro n
  change u - x n = y n
  rw [← hsum n]
  abel
```

```lean
/-- A pairwise source-scale test sufficient for simultaneous demand realization.
A source of scale less than `L i / 8` must stay out of the `L i / 8` ball at `p i`.
No separation at all is required between sources of comparable scales. The sinks
need not be specified in advance: every sink in the indicated annulus works. -/
theorem separated_source_scales_chart
    {S : Set RealL2} {b : ℕ} (hb : DoublingAtMost S b)
    {ι : Type*} (I : Finset ι) (p : ι → S) (L : ι → ℝ)
    (hL : ∀ i ∈ I, 0 < L i)
    (hsc : ∀ i ∈ I, ∀ j ∈ I, 8 * L j < L i →
      L i / 8 ≤ dist (p i) (p j)) :
    ∃ f : Fin (b^27 + 1) → S → ℝ,
      (∀ c x y, |f c x - f c y| ≤ dist x y) ∧
      ∀ i ∈ I, ∃ c, ∀ y : S, L i ≤ dist (p i) y → dist (p i) y ≤ 2 * L i →
        dist (p i) y ≤ 512 * (f c (p i) - f c y) := by
  classical
  let d (i j : ι) := dist (p i) (p j)
  have ds (i j : ι) : d i j = d j i := dist_comm _ _

  have net (B : Finset ι) : B ⊆ I →
      ∃ A : Finset ι, A ⊆ B ∧
        (∀ i ∈ A, ∀ j ∈ A, i ≠ j → min (L i) (L j) / 1024 ≤ d i j) ∧
        ∀ i ∈ B, ∃ j ∈ A, d i j ≤ min (L i) (L j) / 1024 := by
    induction B using Finset.induction_on with
    | empty => exact fun _ => ⟨∅, by simp, by simp, by simp⟩
    | insert a B _ ih =>
      intro hBI
      have sub : B ⊆ I := fun _ hz => hBI (Finset.mem_insert_of_mem hz)
      obtain ⟨A, hAB, sep, cov⟩ := ih sub
      by_cases hit : ∃ j ∈ A, d a j < min (L a) (L j) / 1024
      · refine ⟨A, fun _ hz => Finset.mem_insert_of_mem (hAB hz), sep, ?_⟩
        intro i hi
        rcases Finset.mem_insert.mp hi with hi | hi
        · subst i
          obtain ⟨j, hj, hj'⟩ := hit
          exact ⟨j, hj, hj'.le⟩
        · exact cov i hi
      · refine ⟨insert a A, ?_, ?_, ?_⟩
        · intro z hz
          rcases Finset.mem_insert.mp hz with he | hz
          · exact Finset.mem_insert.mpr (Or.inl he)
          · exact Finset.mem_insert_of_mem (hAB hz)
        · intro x hx y hy hxy
          by_cases hxa : x = a
          · subst x
            have hy' := (Finset.mem_insert.mp hy).resolve_left hxy.symm
            exact le_of_not_gt (fun h => hit ⟨y, hy', h⟩)
          · have hx' := (Finset.mem_insert.mp hx).resolve_left hxa
            by_cases hya : y = a
            · subst y
              rw [min_comm, ds x a]
              exact le_of_not_gt (fun h => hit ⟨x, hx', h⟩)
            · exact sep x hx' y ((Finset.mem_insert.mp hy).resolve_left hya) hxy
        · intro i hi
          rcases Finset.mem_insert.mp hi with hi | hi
          · subst i
            refine ⟨a, Finset.mem_insert_self .., ?_⟩
            have ha := hL a (hBI (Finset.mem_insert_self ..))
            simpa [d] using (show (0 : ℝ) ≤ L a / 1024 by positivity)
          · obtain ⟨j, hj, hl⟩ := cov i hi
            exact ⟨j, Finset.mem_insert_of_mem hj, hl⟩
  obtain ⟨A, hAI, sep, cov⟩ := net I (fun _ hz => hz)

  let near (a j : ι) : Prop :=
    L a ≤ 256 * L j ∧ L j ≤ 256 * L a ∧ d a j ≤ 128 * L a ∧ d a j ≤ 128 * L j
  have rev (a j : ι) (h : near a j) : near j a :=
    ⟨h.2.1, h.1, by rw [ds j a]; exact h.2.2.2, by rw [ds j a]; exact h.2.2.1⟩
  have count (a : ι) (ha : a ∈ A) (B : Finset ι) (sub : B ⊆ A) :
      (B.filter (near a)).card ≤ b^27 := by
    have ha0 := hL a (hAI ha)
    apply prism_pack_labels hb p (L a / 524288) (by positivity) 27 (p a) (B.filter (near a))
    · intro j hj
      have rel := (Finset.mem_filter.mp hj).2
      have hd : d a j ≤ 128 * L a := rel.2.2.1
      change d j a < (2 : ℝ)^27 * (L a / 524288)
      rw [ds j a]
      linarith only [hd, ha0]
    · intro j hj k hk hjk
      obtain ⟨hjB, rj⟩ := Finset.mem_filter.mp hj
      obtain ⟨hkB, rk⟩ := Finset.mem_filter.mp hk
      have hm : L a / 256 ≤ min (L j) (L k) :=
        le_min (by linarith only [rj.1]) (by linarith only [rk.1])
      change 2 * (L a / 524288) ≤ d j k
      linarith only [hm, sep j (sub hjB) k (sub hkB) hjk]

  have color (B : Finset ι) : B ⊆ A →
      ∃ col : ι → Fin (b^27 + 1),
        ∀ x ∈ B, ∀ y ∈ B, x ≠ y → near x y → col x ≠ col y := by
    induction B using Finset.induction_on with
    | empty => exact fun _ => ⟨fun _ => 0, by simp⟩
    | insert a B _ ih =>
      intro hBA
      have sub : B ⊆ A := fun _ hz => hBA (Finset.mem_insert_of_mem hz)
      obtain ⟨col, good⟩ := ih sub
      let U := (B.filter (near a)).image col
      have hU : U.card ≤ b^27 := calc
        U.card ≤ (B.filter (near a)).card := Finset.card_image_le
        _ ≤ b^27 := count a (hBA (Finset.mem_insert_self ..)) B sub
      have free : ∃ t : Fin (b^27 + 1), t ∉ U := by
        by_contra! hall
        have hsub : (Finset.univ : Finset (Fin (b^27 + 1))) ⊆ U := fun t _ => hall t
        have bad : b^27 + 1 ≤ b^27 := by
          simpa using (Finset.card_le_card hsub).trans hU
        omega
      obtain ⟨t, ht⟩ := free
      have diff (y : ι) (hy : y ∈ B) (hr : near a y) : t ≠ col y := by
        intro he
        apply ht
        rw [he]
        exact Finset.mem_image_of_mem col (Finset.mem_filter.mpr ⟨hy, hr⟩)
      refine ⟨fun z => if z = a then t else col z, ?_⟩
      intro x hx y hy hxy hr
      by_cases hxa : x = a
      · subst x
        have hy' := (Finset.mem_insert.mp hy).resolve_left hxy.symm
        simpa [hxy.symm] using diff y hy' hr
      · have hx' := (Finset.mem_insert.mp hx).resolve_left hxa
        by_cases hya : y = a
        · subst y
          simpa [hxa] using (diff x hx' (rev _ _ hr)).symm
        · have hy' := (Finset.mem_insert.mp hy).resolve_left hya
          simpa [hxa, hya] using good x hx' y hy' hxy hr
  obtain ⟨col, good⟩ := color A (fun _ hz => hz)

  -- Take the maximum of the tents of each color, with zero as a floor.
  let V (c : Fin (b^27 + 1)) (x : S) : Finset ℝ :=
    insert 0 ((A.filter (fun j => col j = c)).image (fun j => L j / 16 - dist x (p j)))
  have memV (c x v) : v ∈ V c x ↔ v = 0 ∨
      ∃ j ∈ A, col j = c ∧ L j / 16 - dist x (p j) = v := by
    simp only [V, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, and_assoc]
  have neV (c x) : (V c x).Nonempty := ⟨0, (memV c x 0).mpr (Or.inl rfl)⟩
  let f (c : Fin (b^27 + 1)) (x : S) := (V c x).max' (neV c x)
  have dom (c x v) (hv : v ∈ V c x) : v ≤ f c x := Finset.le_max' _ _ hv
  have att (c x) : f c x = 0 ∨
      ∃ j ∈ A, col j = c ∧ L j / 16 - dist x (p j) = f c x :=
    (memV c x _).mp (Finset.max'_mem _ _)
  have cone (c x j) (hj : j ∈ A) (hc : col j = c) :
      L j / 16 - dist x (p j) ≤ f c x :=
    dom c x _ ((memV c x _).mpr (Or.inr ⟨j, hj, hc, rfl⟩))
  have upper (c x y) : f c x - f c y ≤ dist x y := by
    rcases att c x with he | ⟨j, hj, hc, he⟩
    · have hy := dom c y 0 ((memV c y 0).mpr (Or.inl rfl))
      have hd : 0 ≤ dist x y := dist_nonneg
      linarith only [he, hy, hd]
    · have hd := dist_triangle y x (p j)
      rw [dist_comm y x] at hd
      linarith only [he, hd, cone c y j hj hc]
  refine ⟨f, ?_, ?_⟩
  · intro c x y
    have h := upper c y x
    rw [dist_comm y x] at h
    exact abs_le.mpr ⟨by linarith only [h], upper c x y⟩
  · intro i hi
    obtain ⟨a, ha, hclose⟩ := cov i hi
    have hi0 := hL i hi
    have ha0 := hL a (hAI ha)
    have di : d i a ≤ L i / 1024 := by
      linarith only [hclose, min_le_left (L i) (L a)]
    have da : d i a ≤ L a / 1024 := by
      linarith only [hclose, min_le_right (L i) (L a)]
    have ai : L a ≤ 8 * L i := by
      by_contra! hh
      have hh' : L a / 8 ≤ d a i := hsc a (hAI ha) i hi hh
      rw [ds a i] at hh'
      linarith only [hh', da, ha0]
    have ia : L i ≤ 8 * L a := by
      by_contra! hh
      have hh' : L i / 8 ≤ d i a := hsc i hi a (hAI ha) hh
      linarith only [hh', di, hi0]
    refine ⟨col a, ?_⟩
    intro y hlo hhi
    have lower : L a / 16 - d i a ≤ f (col a) (p i) := cone _ _ a ha rfl
    have lowSink : f (col a) y ≤ L i / 512 := by
      by_contra! hy
      rcases att (col a) y with he | ⟨j, hj, hc, he⟩
      · linarith only [he, hy, hi0]
      · have hn : 0 ≤ dist y (p j) := dist_nonneg
        have ty : dist y (p j) < L j / 16 := by linarith only [he, hy, hi0]
        have small : L i < 32 * L j := by linarith only [he, hy, hn]
        have dij : d i j ≤ dist (p i) y + dist y (p j) := dist_triangle _ _ _
        have big : L j ≤ 32 * L i := by
          by_cases hh : 8 * L i < L j
          · have H : L j / 8 ≤ d j i := hsc j (hAI hj) i hi hh
            rw [ds j i] at H
            linarith only [H, dij, hhi, ty]
          · linarith only [hh, hi0]
        have daj : d a j ≤ d i a + d i j := by
          have H : d a j ≤ d a i + d i j := dist_triangle _ _ _
          simpa only [ds a i] using H
        have hne : a ≠ j := by
          intro eq
          subst j
          have H := dist_triangle (p i) (p a) y
          rw [dist_comm (p a) y] at H
          change dist (p i) y ≤ d i a + dist y (p a) at H
          linarith only [H, di, ty, ai, hlo, hi0]
        have hr : near a j := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · linarith only [ai, small]
          · linarith only [big, ia]
          · linarith only [daj, di, dij, hhi, ty, big, ia, hi0]
          · linarith only [daj, di, dij, hhi, ty, small, hi0]
        exact (good a ha j hj hne hr) hc.symm
    linarith only [lower, di, ia, lowSink, hhi, hi0]
```

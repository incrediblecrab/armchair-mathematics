```lean
/-- Uniform charts on balls of radius `h a / 8` control every pair at distance
at most `2^m * h x` from its positive-height endpoint `x`. The coordinate count
is independent of the number of height scales, and the charts need not agree
on overlaps. -/
theorem whitney_local_chart_transfer
    {S : Set RealL2} {b : ℕ} (hb : DoublingAtMost S b)
    (T : Finset S) (h : S → ℝ) (hh : ∀ x y, h x - h y ≤ dist x y)
    (m k : ℕ) (D : ℝ) (hD : 1 ≤ D)
    (g : S → Fin k → S → ℝ)
    (hg : ∀ a ∈ T, ∀ c x y, g a c x - g a c y ≤ dist x y)
    (hloc : ∀ a ∈ T, 0 < h a → ∀ x ∈ T, ∀ y ∈ T,
      dist x a ≤ h a / 8 → dist y a ≤ h a / 8 →
      ∃ c, dist x y ≤ D * |g a c x - g a c y|) :
    ∃ F : Option (Fin (b^(m+17) + 1) × Option (Fin k)) → S → ℝ,
      (∀ c x y, |F c x - F c y| ≤ dist x y) ∧
      ∀ x ∈ T, ∀ y ∈ T, 0 < h x → dist x y ≤ (2:ℝ)^m * h x →
        ∃ c, dist x y ≤ (32 * (2:ℝ)^m * D) * |F c x - F c y| := by
  classical
  let M := (2:ℝ)^m
  have pow1 (n : ℕ) : 1 ≤ (2:ℝ)^n := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [pow_succ]; linarith
  have hM : 1 ≤ M := pow1 m
  have hM0 : 0 ≤ M := by linarith
  let I := T.filter (fun a => 0 < h a)
  have net (B : Finset S) (hB : B ⊆ I) :
      ∃ A : Finset S, A ⊆ B ∧
        (∀ i ∈ A, ∀ j ∈ A, i ≠ j → min (h i) (h j) / 64 ≤ dist i j) ∧
        ∀ i ∈ B, ∃ j ∈ A, dist i j ≤ min (h i) (h j) / 64 := by
    induction B using Finset.induction_on with
    | empty => exact ⟨∅, by simp, by simp, by simp⟩
    | insert a B _ ih =>
      have sub : B ⊆ I := fun _ hz => hB (Finset.mem_insert_of_mem hz)
      obtain ⟨A, hAB, sep, cov⟩ := ih sub
      by_cases hit : ∃ j ∈ A, dist a j < min (h a) (h j) / 64
      · refine ⟨A, fun _ hz => Finset.mem_insert_of_mem (hAB hz), sep, ?_⟩
        intro i hi
        rcases Finset.mem_insert.mp hi with he | hi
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
            exact le_of_not_gt (fun e => hit
              ⟨y, (Finset.mem_insert.mp hy).resolve_left hxy.symm, e⟩)
          · have hx' := (Finset.mem_insert.mp hx).resolve_left hxa
            by_cases hya : y = a
            · subst y
              rw [min_comm, dist_comm x a]
              exact le_of_not_gt (fun e => hit ⟨x, hx', e⟩)
            · exact sep x hx' y ((Finset.mem_insert.mp hy).resolve_left hya) hxy
        · intro i hi
          rcases Finset.mem_insert.mp hi with he | hi
          · subst i
            have ha : 0 < h a := (Finset.mem_filter.mp (hB (Finset.mem_insert_self ..))).2
            exact ⟨a, Finset.mem_insert_self .., by simp; positivity⟩
          · obtain ⟨j, hj, hd⟩ := cov i hi
            exact ⟨j, Finset.mem_insert_of_mem hj, hd⟩
  obtain ⟨A, hAI, sep, cov⟩ := net I (fun _ hz => hz)
  have pos (a) (ha : a ∈ A) : 0 < h a := (Finset.mem_filter.mp (hAI ha)).2
  have inT (a) (ha : a ∈ A) : a ∈ T := (Finset.mem_filter.mp (hAI ha)).1

  let near (a j : S) : Prop :=
    h a ≤ 8*h j ∧ h j ≤ 8*h a ∧ dist a j ≤ 4*M*(h a + h j)
  have rev (a j) (e : near a j) : near j a :=
    ⟨e.2.1, e.1, by simpa only [dist_comm j a, add_comm (h j) (h a)] using e.2.2⟩
  have count (a : S) (ha : a ∈ A) (B : Finset S) (sub : B ⊆ A) :
      (B.filter (near a)).card ≤ b^(m+17) := by
    have ha0 := pos a ha
    apply prism_pack_labels hb id (h a / 1024) (by positivity) (m+17) a
    · intro j hj
      have e := (Finset.mem_filter.mp hj).2
      change dist j a < _
      calc
        dist j a = dist a j := dist_comm ..
        _ ≤ 4*M*(h a + h j) := e.2.2
        _ ≤ 4*M*(h a + 8*h a) :=
          mul_le_mul_of_nonneg_left (add_le_add_right e.2.1 _) (by positivity)
        _ < (2:ℝ)^(m+17)*(h a/1024) := by
          rw [pow_add]
          change 4*M*(h a + 8*h a) < M*2^17*(h a/1024)
          nlinarith only [mul_pos (lt_of_lt_of_le zero_lt_one hM) ha0]
    · intro i hi j hj hij
      obtain ⟨hiB, ei⟩ := Finset.mem_filter.mp hi
      obtain ⟨hjB, ej⟩ := Finset.mem_filter.mp hj
      have hm : h a / 8 ≤ min (h i) (h j) :=
        le_min (by linarith only [ei.1]) (by linarith only [ej.1])
      change 2*(h a/1024) ≤ dist i j
      linarith only [hm, sep i (sub hiB) j (sub hjB) hij]

  let N := b^(m+17)
  have color (B : Finset S) (hB : B ⊆ A) :
      ∃ col : S → Fin (N+1), ∀ x ∈ B, ∀ y ∈ B, x ≠ y → near x y → col x ≠ col y := by
    induction B using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | insert a B _ ih =>
      have sub : B ⊆ A := fun _ hz => hB (Finset.mem_insert_of_mem hz)
      obtain ⟨col, good⟩ := ih sub
      let U := (B.filter (near a)).image col
      have hU : U.card ≤ N :=
        Finset.card_image_le.trans (count a (hB (Finset.mem_insert_self ..)) B sub)
      have free : ∃ t : Fin (N+1), t ∉ U := by
        by_contra! hall
        have hsub : (Finset.univ : Finset (Fin (N+1))) ⊆ U := fun t _ => hall t
        have bad : N+1 ≤ N := by simpa using (Finset.card_le_card hsub).trans hU
        omega
      obtain ⟨t, ht⟩ := free
      have diff (y : S) (hy : y ∈ B) (e : near a y) : t ≠ col y := by
        intro he
        exact ht (he ▸ Finset.mem_image_of_mem col (Finset.mem_filter.mpr ⟨hy, e⟩))
      refine ⟨fun z => if z = a then t else col z, ?_⟩
      intro x hx y hy hxy e
      by_cases hxa : x = a
      · subst x
        simpa [hxy.symm] using diff y ((Finset.mem_insert.mp hy).resolve_left hxy.symm) e
      · have hx' := (Finset.mem_insert.mp hx).resolve_left hxa
        by_cases hya : y = a
        · subst y
          simpa [hxa] using (diff x hx' (rev _ _ e)).symm
        · simpa [hxa, hya] using good x hx' y ((Finset.mem_insert.mp hy).resolve_left hya) hxy e
  obtain ⟨col, good⟩ := color A (fun _ hz => hz)

  let w (a : S) (u : Option (Fin k)) (z : S) : ℝ := match u with
    | none => h a / 4 - dist z a
    | some c => min (h a / 2 - dist z a) (h a / 4 + (g a c z - g a c a))
  have wlip (a) (ha : a ∈ A) (u z v) : w a u z - w a u v ≤ dist z v := by
    have hd := dist_triangle v z a
    rw [dist_comm v z] at hd
    cases u with
    | none => dsimp [w]; linarith only [hd]
    | some c =>
      dsimp [w]
      rcases le_total (h a/2 - dist v a) (h a/4 + (g a c v - g a c a)) with e | e
      · rw [min_eq_left e]
        linarith only [hd, min_le_left (h a/2 - dist z a) (h a/4 + (g a c z - g a c a))]
      · rw [min_eq_right e]
        linarith only [hg a (inT a ha) c z v,
          min_le_right (h a/2 - dist z a) (h a/4 + (g a c z - g a c a))]
  have supp (a) (ha : a ∈ A) (u z) (hw : 0 < w a u z) : dist z a < h a/2 := by
    cases u with
    | none => dsimp [w] at hw; linarith only [hw, pos a ha]
    | some c =>
      have H : 0 < h a/2 - dist z a := hw.trans_le (min_le_left ..)
      linarith only [H]

  let V (t : Fin (N+1)) (u : Option (Fin k)) (z : S) :=
    insert (0:ℝ) ((A.filter (fun j => col j = t)).image (fun j => w j u z))
  have memV (t u z v) : v ∈ V t u z ↔ v = 0 ∨ ∃ j ∈ A, col j = t ∧ w j u z = v := by
    simp only [V, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, and_assoc]
  have zeroV (t u z) : 0 ∈ V t u z := (memV ..).mpr (Or.inl rfl)
  let G (t u z) := (V t u z).max' ⟨0, zeroV t u z⟩
  have dom (t u z v) (hv : v ∈ V t u z) : v ≤ G t u z := Finset.le_max' _ _ hv
  have att (t u z) : G t u z = 0 ∨ ∃ j ∈ A, col j = t ∧ w j u z = G t u z :=
    (memV ..).mp (Finset.max'_mem _ _)
  have glip (t u x y) : G t u x - G t u y ≤ dist x y := by
    rcases att t u x with e | ⟨j, hj, ht, e⟩
    · linarith only [e, dom t u y 0 (zeroV ..), (dist_nonneg : 0 ≤ dist x y)]
    · have low := dom t u y _ ((memV ..).mpr (Or.inr ⟨j, hj, ht, rfl⟩))
      linarith only [low, wlip j hj u x y, e]
  have single (a) (ha : a ∈ A) (z : S)
      (hz : ∀ j ∈ A, col j = col a → dist z j < h j / 2 → j = a) (u) :
      G (col a) u z = max 0 (w a u z) := by
    apply le_antisymm
    · rcases att (col a) u z with e | ⟨j, hj, hc, e⟩
      · rw [e]; exact le_max_left ..
      · rw [← e]
        by_cases hw : 0 < w j u z
        · rw [hz j hj hc (supp j hj u z hw)]; exact le_max_right ..
        · exact (le_of_not_gt hw).trans (le_max_left ..)
    · exact max_le (dom _ _ _ _ (zeroV ..))
        (dom _ _ _ _ ((memV ..).mpr (Or.inr ⟨a, ha, rfl, rfl⟩)))

  let F (c : Option (Fin (N+1) × Option (Fin k))) : S → ℝ := match c with
    | none => h
    | some (t,u) => G t u
  refine ⟨F, ?_, ?_⟩
  · intro c x y
    have H (c : Option (Fin (N+1) × Option (Fin k))) (x y) : F c x - F c y ≤ dist x y := by
      cases c with
      | none => exact hh x y
      | some p => exact glip p.1 p.2 x y
    have H' := H c y x
    rw [dist_comm y x] at H'
    exact abs_le.mpr ⟨by linarith only [H'], H c x y⟩
  · intro x hx y hy hx0 hxy
    change dist x y ≤ M*h x at hxy
    have cheap (v : ℝ) (hv : h x ≤ 32*v) : dist x y ≤ 32*M*D*v := by
      have hv0 : 0 ≤ v := by linarith only [hv, hx0]
      have e := mul_le_mul_of_nonneg_left hv hM0
      nlinarith only [hxy, e, mul_nonneg (mul_nonneg hM0 hv0) (sub_nonneg.mpr hD)]
    by_cases large : h x/2 ≤ |h x - h y|
    · exact ⟨none, cheap _ (by linarith only [large, abs_nonneg (h x - h y)])⟩
    have bal := abs_lt.mp (lt_of_not_ge large)
    obtain ⟨a, ha, close⟩ := cov x (Finset.mem_filter.mpr ⟨hx,hx0⟩)
    have ha0 := pos a ha
    have tiny : dist x a ≤ h a/64 := by linarith only [close, min_le_right (h x) (h a)]
    have dx : dist x a ≤ h x/64 := by linarith only [close, min_le_left (h x) (h a)]
    have ax := hh a x
    rw [dist_comm a x] at ax
    have xa : h x ≤ 2*h a := by linarith only [hh x a, tiny, ha0]
    have ax' : h a ≤ 2*h x := by linarith only [ax, dx, hx0]
    have uniq (z : S) (zl : h x/2 ≤ h z) (zu : h z ≤ 2*h x)
        (zd : dist x z ≤ M*h x) (j) (hj : j ∈ A) (hc : col j = col a)
        (hs : dist z j < h j/2) : j = a := by
      by_contra hne
      apply (good a ha j hj (Ne.symm hne) ?_) hc.symm
      have jz := hh j z
      rw [dist_comm j z] at jz
      refine ⟨by linarith only [ax', zl, hh z j, hs, pos j hj],
        by linarith only [xa, zu, jz, hs], ?_⟩
      have tri := dist_triangle a x j
      rw [dist_comm a x] at tri
      have ea := mul_le_mul_of_nonneg_left xa hM0
      have eb := mul_le_mul_of_nonneg_right hM ha0.le
      have ec := mul_le_mul_of_nonneg_right hM (pos j hj).le
      nlinarith only [tri, dist_triangle x z j, zd, tiny, hs, ea, eb, ec, ha0, pos j hj]
    have ex := single a ha x (uniq x (by linarith) (by linarith)
      (by rw [dist_self]; exact mul_nonneg hM0 hx0.le))
    have ey := single a ha y (uniq y (by linarith only [bal.2]) (by linarith only [bal.1,hx0]) hxy)
    have core (z) (hz : dist z a ≤ h a/8) (c : Fin k) :
        max 0 (w a (some c) z) = h a/4 + (g a c z - g a c a) := by
      have up := hg a (inT a ha) c z a
      have lo := hg a (inT a ha) c a z
      rw [dist_comm a z] at lo
      change max 0 (min _ _) = _
      rw [min_eq_right (by linarith only [up,hz]), max_eq_right (by linarith only [lo,hz,ha0])]
    have cx : dist x a ≤ h a/8 := by linarith only [tiny,ha0]
    by_cases cy : dist y a ≤ h a/8
    · obtain ⟨c, hc⟩ := hloc a (inT a ha) ha0 x hx y hy cx cy
      refine ⟨some (col a, some c), ?_⟩
      change dist x y ≤ 32*M*D*|G (col a) (some c) x - G (col a) (some c) y|
      have ex' := (ex (some c)).trans (core x cx c)
      have ey' := (ey (some c)).trans (core y cy c)
      have eq : G (col a) (some c) x - G (col a) (some c) y = g a c x - g a c y := by
        linarith only [ex', ey']
      have coeff : D ≤ 32*M*D := by
        nlinarith only [mul_le_mul_of_nonneg_right hM (show 0 ≤ D by linarith), hD]
      calc
        dist x y ≤ D * |g a c x - g a c y| := hc
        _ ≤ 32*M*D*|g a c x - g a c y| :=
          mul_le_mul_of_nonneg_right coeff (abs_nonneg _)
        _ = 32*M*D*|G (col a) (some c) x - G (col a) (some c) y| :=
          congrArg (fun r : ℝ => 32*M*D*|r|) eq.symm
    · refine ⟨some (col a, none), cheap _ ?_⟩
      change h x ≤ 32*|G (col a) none x - G (col a) none y|
      have left : h a/4 - dist x a ≤ G (col a) none x := calc
        h a/4 - dist x a ≤ max 0 (w a none x) := le_max_right _ _
        _ = G (col a) none x := (ex none).symm
      have right : G (col a) none y ≤ h a/8 := calc
        G (col a) none y = max 0 (w a none y) := ey none
        _ ≤ h a/8 := max_le (by positivity)
          (show h a/4 - dist y a ≤ h a/8 by linarith only [lt_of_not_ge cy])
      linarith only [left,right,tiny,xa,ha0,le_abs_self (G (col a) none x - G (col a) none y)]
```

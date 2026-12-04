```lean
/-- If at most `k` labels have a positive distance in any window `[t/32,t]`,
all observed distances can be scheduled in `k` lists for
`spectral_gap_band_reuse`. Gaps inside a label's spectrum are allowed;
only actually observed distances count towards the capacity. -/
theorem spectral_band_schedule
    {A I : Type*} [Fintype A] (label : A → I) (d : A → ℝ)
    (hd : ∀ a, 0 < d a) (k : ℕ)
    (capacity : ∀ (t : ℝ) (s : Finset I),
      (∀ i ∈ s, ∃ a, label a = i ∧ d a ≤ t ∧ t ≤ 32 * d a) →
      s.card ≤ k) :
    ∃ L : Fin k → List (I × ℝ × ℝ),
      (∀ c, (L c).Pairwise (fun p q => 32 * q.2.2 ≤ p.2.1)) ∧
      (∀ c, ∀ p ∈ L c, 0 < p.2.1 ∧ p.2.1 ≤ p.2.2 ∧
        ∀ a, label a = p.1 →
          (d a < p.2.1 → 32 * d a < p.2.1) ∧
          (p.2.2 < d a → 32 * p.2.2 < d a)) ∧
      ∀ a, ∃ c, ∃ p ∈ L c,
        p.1 = label a ∧ p.2.1 ≤ d a ∧ d a ≤ p.2.2 := by
  classical
  let win (i : I) (t : ℝ) := ∃ a, label a = i ∧ d a ≤ t ∧ t ≤ 32 * d a
  let sigAt (i : I) (r : ℝ) : I × Set ℝ := (i, {t | r ≤ t ∧ ¬win i t})
  let key (a : A) := sigAt (label a) (d a)
  have slide (i : I) (x y : ℝ) (hxy : x ≤ y)
      (h : ∀ t, x ≤ t → t < y → win i t) : sigAt i x = sigAt i y := by
    refine Prod.ext rfl (Set.ext fun t => ?_)
    change (x ≤ t ∧ ¬win i t) ↔ (y ≤ t ∧ ¬win i t)
    constructor
    · rintro ⟨hx, hn⟩
      exact ⟨le_of_not_gt (fun ht => hn (h t hx ht)), hn⟩
    · rintro ⟨hy, hn⟩
      exact ⟨hxy.trans hy, hn⟩
  have near (a z : A) (h : label a = label z) (h₁ : d a ≤ d z)
      (h₂ : d z ≤ 32 * d a) : key a = key z := by
    change sigAt (label a) (d a) = sigAt (label z) (d z)
    rw [← h]
    exact slide _ _ _ h₁ (fun t ht ht' => ⟨a, rfl, ht, ht'.le.trans h₂⟩)
  let K := Finset.univ.image key
  let T (b : ↥K) := (Finset.univ.filter (fun a : A => key a = b.val)).image d
  have memT (b : ↥K) (r : ℝ) :
      r ∈ T b ↔ ∃ a, key a = b.val ∧ d a = r := by
    simp only [T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  have ne (b : ↥K) : (T b).Nonempty := by
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp b.property
    exact ⟨d a, (memT b _).mpr ⟨a, ha, rfl⟩⟩
  let lo (b : ↥K) := (T b).min' (ne b)
  let hi (b : ↥K) := (T b).max' (ne b)
  have bounds (b : ↥K) (a : A) (ha : key a = b.val) :
      lo b ≤ d a ∧ d a ≤ hi b := by
    have hm := (memT b _).mpr ⟨a, ha, rfl⟩
    exact ⟨Finset.min'_le _ _ hm, Finset.le_max' _ _ hm⟩
  have ends (b : ↥K) :
      (∃ a, key a = b.val ∧ d a = lo b) ∧ (∃ a, key a = b.val ∧ d a = hi b) :=
    ⟨(memT b _).mp (Finset.min'_mem _ _), (memT b _).mp (Finset.max'_mem _ _)⟩
  have sigOf (b : ↥K) (a : A) (ha : key a = b.val) :
      sigAt b.val.1 (d a) = b.val := by
    have h : label a = b.val.1 := congrArg Prod.fst ha
    change sigAt (label a) (d a) = b.val at ha
    simpa only [h] using ha
  have sigs (b : ↥K) :
      sigAt b.val.1 (lo b) = b.val ∧ sigAt b.val.1 (hi b) = b.val := by
    obtain ⟨⟨a, ha, ea⟩, ⟨z, hz, ez⟩⟩ := ends b
    exact ⟨by simpa only [ea] using sigOf b a ha,
      by simpa only [ez] using sigOf b z hz⟩
  have window (b : ↥K) (t : ℝ) (hl : lo b ≤ t) (ht : t ≤ 32 * hi b) :
      win b.val.1 t := by
    by_contra hn
    have mem : t ∈ (sigAt b.val.1 (lo b)).2 := ⟨hl, hn⟩
    have e := (sigs b).1.trans (sigs b).2.symm
    rw [e] at mem
    have hz : hi b ≤ t := mem.1
    obtain ⟨a, ha, ea⟩ := (ends b).2
    exact hn ⟨a, congrArg Prod.fst ha, ea.le.trans hz, by simpa only [ea] using ht⟩
  have good (b : ↥K) : 0 < lo b ∧ lo b ≤ hi b ∧
      ∀ a, label a = b.val.1 →
        (d a < lo b → 32 * d a < lo b) ∧
        (hi b < d a → 32 * hi b < d a) := by
    obtain ⟨⟨x, hx, ex⟩, ⟨y, hy, ey⟩⟩ := ends b
    have lx : label x = b.val.1 := congrArg Prod.fst hx
    have ly : label y = b.val.1 := congrArg Prod.fst hy
    refine ⟨by simpa only [ex] using hd x,
      by simpa only [ex] using (bounds b x hx).2, ?_⟩
    intro a ha
    constructor
    · intro hs
      by_contra! hn
      have e := near a x (ha.trans lx.symm) (by linarith only [hs, ex])
        (by linarith only [hn, ex])
      exact (not_lt_of_ge (bounds b a (e.trans hx)).1) hs
    · intro hs
      by_contra! hn
      have e := near y a (ly.trans ha.symm) (by linarith only [hs, ey])
        (by linarith only [hn, ey])
      exact (not_lt_of_ge (bounds b a (e.symm.trans hy)).2) hs
  have cap (V : Finset ↥K) (t : ℝ)
      (active : ∀ b ∈ V, lo b ≤ t ∧ t ≤ 32 * hi b) : V.card ≤ k := by
    let g (b : ↥K) := b.val.1
    have atTime (b : ↥K) (hb : b ∈ V) : b.val = sigAt (g b) t :=
      (sigs b).1.symm.trans (slide _ _ _ (active b hb).1
        (fun s hs hs' => window b s hs (hs'.le.trans (active b hb).2)))
    have inj : Set.InjOn g (↑V : Set ↥K) := by
      intro b hb z hz h
      apply Subtype.ext
      exact (atTime b hb).trans ((congrArg (fun i => sigAt i t) h).trans (atTime z hz).symm)
    calc
      V.card = (V.image g).card := (Finset.card_image_of_injOn inj).symm
      _ ≤ k := by
        apply capacity t
        intro i hi'
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hi'
        exact window b t (active b hb).1 (active b hb).2
  have alloc (V : Finset ↥K) :
      ∃ (L : Fin k → List ↥K) (f : ↥K → ℕ),
        (∀ c, (L c).Pairwise (fun p q => 32 * hi q ≤ lo p)) ∧
        (∀ c z, z ∈ L c → z ∈ V ∧ f z = c.val) ∧
        ∀ z ∈ V, ∃ c, z ∈ L c := by
    induction V using Finset.strongInductionOn
    rename_i V ih
    by_cases hempty : V = ∅
    · subst V
      exact ⟨fun _ => [], fun _ => 0, by simp, by simp, by simp⟩
    obtain ⟨b, hb, largest⟩ :=
      Finset.exists_max_image V lo (Finset.nonempty_iff_ne_empty.mpr hempty)
    let W := V.erase b
    obtain ⟨L, f, hp, hf, hc⟩ := ih W (Finset.erase_ssubset hb)
    let U := W.filter (fun z => lo b ≤ 32 * hi z)
    have hu : U.card < k := by
      have h := cap (insert b U) (lo b) (by
        intro z hz
        rcases Finset.mem_insert.mp hz with he | hz'
        · subst z
          exact ⟨le_rfl, by linarith only [(good b).1, (good b).2.1]⟩
        · obtain ⟨hzW, hzt⟩ := Finset.mem_filter.mp hz'
          exact ⟨largest z (Finset.mem_erase.mp hzW).2, hzt⟩)
      have hn : b ∉ U := by simp [U, W]
      simp [hn] at h
      omega
    have free : ∃ c : Fin k, c.val ∉ U.image f := by
      by_contra nh
      have inc : Finset.range k ⊆ U.image f := by
        intro j hj
        by_contra hn
        exact nh ⟨⟨j, Finset.mem_range.mp hj⟩, hn⟩
      have h : (Finset.range k).card ≤ U.card :=
        (Finset.card_le_card inc).trans Finset.card_image_le
      rw [Finset.card_range] at h
      omega
    obtain ⟨c, hfree⟩ := free
    let M (j : Fin k) := if j = c then b :: L j else L j
    let f' (z : ↥K) := if z = b then c.val else f z
    refine ⟨M, f', ?_, ?_, ?_⟩
    · intro j
      by_cases hj : j = c
      · subst j
        simp only [M, if_pos rfl, List.pairwise_cons]
        refine ⟨fun z hz => ?_, hp c⟩
        by_contra! hh
        obtain ⟨hzW, hzval⟩ := hf c z hz
        exact hfree (Finset.mem_image.mpr
          ⟨z, Finset.mem_filter.mpr ⟨hzW, hh.le⟩, hzval⟩)
      · simpa only [M, if_neg hj] using hp j
    · intro j z hz
      have old (hz₀ : z ∈ L j) : z ∈ V ∧ f' z = j.val := by
        obtain ⟨hzW, hv⟩ := hf j z hz₀
        obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hzW
        exact ⟨hm, by simpa only [f', if_neg hne] using hv⟩
      by_cases hj : j = c
      · subst j
        simp only [M, if_pos rfl, List.mem_cons] at hz
        rcases hz with he | hz'
        · subst z
          exact ⟨hb, by simp [f']⟩
        · exact old hz'
      · exact old (by simpa only [M, if_neg hj] using hz)
    · intro z hz
      by_cases hzb : z = b
      · subst z
        exact ⟨c, by simp [M]⟩
      · obtain ⟨j, hj⟩ := hc z (Finset.mem_erase.mpr ⟨hzb, hz⟩)
        refine ⟨j, ?_⟩
        change z ∈ (if j = c then b :: L j else L j)
        split_ifs
        · exact List.mem_cons_of_mem _ hj
        · exact hj
  obtain ⟨L, _, hp, _, hc⟩ := alloc Finset.univ
  let band (b : ↥K) : I × ℝ × ℝ := (b.val.1, lo b, hi b)
  refine ⟨fun c => (L c).map band, ?_, ?_, ?_⟩
  · intro c
    simpa only [List.pairwise_map] using hp c
  · intro c p hm
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hm
    exact good b
  · intro a
    let b : ↥K := ⟨key a, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩
    obtain ⟨c, hm⟩ := hc b (Finset.mem_univ _)
    obtain ⟨hl, hu⟩ := bounds b a rfl
    exact ⟨c, band b, List.mem_map.mpr ⟨b, hm, rfl⟩, rfl, hl, hu⟩
```

```lean
set_option maxHeartbeats 1500000 in
theorem finite_spectral_band_coloring
    {I : Type*} [Fintype I] (s : I → Finset ℝ) (k : ℕ)
    (hpos : ∀ i a, a ∈ s i → 0 < a)
    (hcap : ∀ q : ℝ, 0 < q → ∀ A : Finset I,
      (∀ i ∈ A, ∃ a ∈ s i, q / 16 ≤ a ∧ a ≤ 16 * q) → A.card ≤ k) :
    ∃ B : I → Finset ℝ,
      let J := (i : I) × ↥(B i)
      ∃ (U : J → ℝ) (bands : Fin (k + 1) → List J),
        (∀ j : J, 0 < (j.2 : ℝ) ∧ (j.2 : ℝ) ≤ U j ∧
          (∀ a ∈ s j.1, a < (j.2 : ℝ) → 16 * a ≤ (j.2 : ℝ)) ∧
          (∀ a ∈ s j.1, U j < a → 16 * U j ≤ a)) ∧
        (∀ c, (bands c).Pairwise (fun j t => 16 * U t ≤ (j.2 : ℝ))) ∧
        ∀ i a, a ∈ s i → ∃ c, ∃ j ∈ bands c,
          j.1 = i ∧ (j.2 : ℝ) ≤ a ∧ a ≤ U j := by
  classical
  let B (i : I) := (s i).filter (fun l => ∀ a ∈ s i, a < l → 16 * a ≤ l)
  let J := (i : I) × ↥(B i)
  let axis (j : J) : I := j.1
  let L (j : J) : ℝ := j.2.val
  have cut (j : J) : L j ∈ B (axis j) := j.2.property
  have cutSpec (j : J) : L j ∈ s (axis j) := (Finset.mem_filter.mp (cut j)).1
  have pos (j : J) : 0 < L j := hpos _ _ (cutSpec j)
  let T (j : J) := (s (axis j)).filter (fun a => L j ≤ a ∧
    ∀ z ∈ B (axis j), z ≤ a → z ≤ L j)
  have start (j : J) : L j ∈ T j :=
    Finset.mem_filter.mpr ⟨cutSpec j, le_rfl, fun _ _ h => h⟩
  let U (j : J) := (T j).max' ⟨L j, start j⟩
  have last (j : J) : U j ∈ T j := Finset.max'_mem _ _
  have topSpec (j : J) : U j ∈ s (axis j) := (Finset.mem_filter.mp (last j)).1
  have len (j : J) : L j ≤ U j := Finset.le_max' _ _ (start j)
  have noCut (j : J) : ∀ z ∈ B (axis j), z ≤ U j → z ≤ L j :=
    (Finset.mem_filter.mp (last j)).2.2

  have upperGap (j : J) (a : ℝ) (ha : a ∈ s (axis j)) (hua : U j < a) :
      16 * U j ≤ a := by
    by_contra hn
    have hmem : a ∈ T j := by
      refine Finset.mem_filter.mpr ⟨ha, (len j).trans hua.le, ?_⟩
      intro z hz hza
      by_cases hzU : z ≤ U j
      · exact noCut j z hz hzU
      · have h := (Finset.mem_filter.mp hz).2 (U j) (topSpec j) (lt_of_not_ge hzU)
        exact (hn (h.trans hza)).elim
    exact (not_le_of_gt hua) (Finset.le_max' _ _ hmem)

  have covers (i : I) (a : ℝ) (ha : a ∈ s i) :
      ∃ j : J, axis j = i ∧ L j ≤ a ∧ a ≤ U j := by
    obtain ⟨l, hl, hmin⟩ := Finset.exists_min_image (s i) id ⟨a, ha⟩
    have hlB : l ∈ B i := Finset.mem_filter.mpr ⟨hl, fun z hz h =>
      ((not_lt_of_ge (hmin z hz)) h).elim⟩
    let F := (B i).filter (fun z => z ≤ a)
    have hlF : l ∈ F := Finset.mem_filter.mpr ⟨hlB, hmin a ha⟩
    obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image F id ⟨l, hlF⟩
    have hw' : w ∈ B i ∧ w ≤ a := Finset.mem_filter.mp hw
    let j : J := ⟨i, ⟨w, hw'.1⟩⟩
    refine ⟨j, rfl, hw'.2, ?_⟩
    have hm : a ∈ T j := Finset.mem_filter.mpr ⟨ha, hw'.2,
      fun z hz hza => hmax z (Finset.mem_filter.mpr ⟨hz, hza⟩)⟩
    exact Finset.le_max' _ _ hm

  -- A band crossing the coloring scale has a genuine spectral witness nearby.
  have near (j : J) (q : ℝ) (hl : L j ≤ q) (hu : q ≤ 16 * U j) :
      ∃ a ∈ s (axis j), q / 16 ≤ a ∧ a ≤ 16 * q := by
    have hq := (pos j).trans_le hl
    by_cases h : U j ≤ q
    · exact ⟨U j, topSpec j, by linarith only [hu], by linarith only [h, hq]⟩
    let F := (s (axis j)).filter (fun z => q ≤ z)
    have hF : U j ∈ F := Finset.mem_filter.mpr ⟨topSpec j, (lt_of_not_ge h).le⟩
    obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image F id ⟨U j, hF⟩
    have hz' : z ∈ s (axis j) ∧ q ≤ z := Finset.mem_filter.mp hz
    refine ⟨z, hz'.1, by linarith only [hz'.2, hq], ?_⟩
    by_contra hn
    have hcut : z ∈ B (axis j) := by
      refine Finset.mem_filter.mpr ⟨hz'.1, ?_⟩
      intro a ha haz
      have haq : a < q := by
        by_contra hn'
        exact (not_le_of_gt haz) (hmin a (Finset.mem_filter.mpr ⟨ha, le_of_not_gt hn'⟩))
      linarith only [haq, lt_of_not_ge hn]
    have hzL := noCut j z hcut (hmin _ hF)
    linarith only [lt_of_not_ge hn, hzL, hl, hq]

  have same (u v : J) (h : axis u = axis v) (e : L u = L v) : u = v := by
    rcases u with ⟨i, x⟩
    rcases v with ⟨t, y⟩
    change i = t at h
    subst t
    have hxy : x = y := Subtype.ext e
    cases hxy
    rfl
  have separated (u v : J) (h : axis u = axis v) (hl : L u < L v) :
      16 * U u ≤ L v := by
    have hc : L v ∈ B (axis u) := h.symm ▸ cut v
    have huv : U u < L v := lt_of_not_ge (fun e => (not_le_of_gt hl) (noCut u _ hc e))
    exact (Finset.mem_filter.mp hc).2 _ (topSpec u) huv

  have active (q : ℝ) (hq : 0 < q) (H : Finset J)
      (hh : ∀ j ∈ H, L j ≤ q ∧ q < 16 * U j) : H.card ≤ k := by
    have hinj : Set.InjOn axis (↑H : Set J) := by
      intro u hu v hv he
      rcases lt_trichotomy (L u) (L v) with h | h | h
      · exact ((not_le_of_gt (hh u hu).2) ((separated u v he h).trans (hh v hv).1)).elim
      · exact same u v he h
      · exact ((not_le_of_gt (hh v hv).2) ((separated v u he.symm h).trans (hh u hu).1)).elim
    have hcard := hcap q hq (H.image axis) (by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      exact near j q (hh j hj).1 (hh j hj).2.le)
    simpa only [Finset.card_image_of_injOn hinj] using hcard

  have build (A : Finset J) :
      ∃ (bands : Fin (k + 1) → List J) (owner : J → Fin (k + 1)),
        (∀ c, (bands c).Pairwise (fun j t => 16 * U t ≤ L j)) ∧
        (∀ t ∈ A, ∃ c, t ∈ bands c) ∧
        ∀ c t, t ∈ bands c → t ∈ A ∧ owner t = c := by
    induction A using Finset.strongInductionOn with
    | _ A ih =>
      by_cases he : A = ∅
      · subst A
        exact ⟨fun _ => [], fun _ => 0, by simp, by simp, by simp⟩
      obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image A L (Finset.nonempty_iff_ne_empty.mpr he)
      obtain ⟨bits, own, hp, hall, ho⟩ := ih (A.erase j) (Finset.erase_ssubset hj)
      let H := (A.erase j).filter (fun t => L j < 16 * U t)
      have hs : (H.image own).card ≤ k := Finset.card_image_le.trans (active (L j) (pos j) H (by
        intro t ht
        obtain ⟨ht', hlt⟩ := Finset.mem_filter.mp ht
        exact ⟨hmax t (Finset.mem_erase.mp ht').2, hlt⟩))
      have free : ∃ c : Fin (k + 1), c ∉ H.image own := by
        by_contra hn
        have hsub : (Finset.univ : Finset (Fin (k + 1))) ⊆ H.image own := by
          intro c _
          by_contra hc
          exact hn ⟨c, hc⟩
        have hcard := Finset.card_le_card hsub
        simp only [Finset.card_univ, Fintype.card_fin] at hcard
        omega
      obtain ⟨c0, hc0⟩ := free
      let bits' (c : Fin (k + 1)) := if c = c0 then j :: bits c else bits c
      refine ⟨bits', (fun t => if t = j then c0 else own t), ?_, ?_, ?_⟩
      · intro c
        by_cases h : c = c0
        · subst c
          simp only [bits', if_pos rfl, List.pairwise_cons]
          refine ⟨?_, hp c0⟩
          intro t ht
          apply le_of_not_gt
          intro hlt
          obtain ⟨hmem, hown⟩ := ho c0 t ht
          exact hc0 (Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨hmem, hlt⟩, hown⟩)
        · simpa only [bits', if_neg h] using hp c
      · intro t ht
        by_cases h : t = j
        · subst t
          exact ⟨c0, by simp [bits']⟩
        · obtain ⟨c, hc⟩ := hall t (Finset.mem_erase.mpr ⟨h, ht⟩)
          refine ⟨c, ?_⟩
          by_cases heq : c = c0
          · simpa only [bits', if_pos heq, List.mem_cons] using (Or.inr hc : t = j ∨ t ∈ bits c)
          · simpa only [bits', if_neg heq] using hc
      · intro c t ht
        have old (hm : t ∈ bits c) : t ∈ A ∧ (if t = j then c0 else own t) = c := by
          obtain ⟨her, hown⟩ := ho c t hm
          obtain ⟨hne, ha⟩ := Finset.mem_erase.mp her
          exact ⟨ha, by simpa only [if_neg hne] using hown⟩
        by_cases h : c = c0
        · simp only [bits', if_pos h, List.mem_cons] at ht
          rcases ht with e | hm
          · subst t
            exact ⟨hj, by simpa only [if_pos rfl] using h.symm⟩
          · exact old hm
        · exact old (by simpa only [bits', if_neg h] using ht)

  obtain ⟨bands, _, hp, hall, _⟩ := build Finset.univ
  refine ⟨B, U, bands, ?_, hp, ?_⟩
  · intro j
    exact ⟨pos j, len j, (Finset.mem_filter.mp (cut j)).2, upperGap j⟩
  · intro i a ha
    obtain ⟨j, hi, hl, hu⟩ := covers i a ha
    obtain ⟨c, hc⟩ := hall j (Finset.mem_univ _)
    exact ⟨c, j, hc, hi, hl, hu⟩
```

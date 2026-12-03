```lean
theorem reuse_packing {X : Type*} [PseudoMetricSpace X] (b : ℕ)
    (hd : ∀ x : X, ∀ R : ℝ, 0 < R →
      ∃ C : Finset X, C.card ≤ b ∧ ∀ y : X, dist y x < R →
        ∃ c ∈ C, dist y c < R / 2)
    (r : ℝ) (hr : 0 < r) (n : ℕ) :
    ∀ (x : X) (F : Finset X), (∀ y ∈ F, dist y x < (2 : ℝ)^n * r) →
      (∀ y ∈ F, ∀ z ∈ F, y ≠ z → 2*r ≤ dist y z) → F.card ≤ b^n := by
  classical
  induction n with
  | zero =>
    intro x F hball hsep
    simp only [pow_zero, one_mul] at hball
    rw [pow_zero]
    apply Finset.card_le_one.mpr
    intro y hy z hz
    by_contra hne
    have ht := dist_triangle y x z
    rw [dist_comm x z] at ht
    linarith [hsep y hy z hz hne, hball y hy, hball z hz]
  | succ n ih =>
    intro x F hball hsep
    obtain ⟨C, hC, hcov⟩ := hd x ((2 : ℝ)^(n+1)*r) (by positivity)
    let piece (c : X) := F.filter (fun y => dist y c < (2 : ℝ)^n*r)
    have sub : F ⊆ C.biUnion piece := by
      intro y hy
      obtain ⟨c, hc, hyc⟩ := hcov y (hball y hy)
      refine Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_filter.mpr ⟨hy, ?_⟩⟩
      rw [pow_succ] at hyc
      linarith
    have small (c : X) : (piece c).card ≤ b^n := by
      apply ih c
      · intro y hy
        exact (Finset.mem_filter.mp hy).2
      · intro y hy z hz
        exact hsep y (Finset.mem_filter.mp hy).1 z (Finset.mem_filter.mp hz).1
    calc
      F.card ≤ (C.biUnion piece).card := Finset.card_le_card sub
      _ ≤ ∑ c ∈ C, (piece c).card := by exact?
      _ ≤ ∑ _c ∈ C, b^n := Finset.sum_le_sum (fun c _ => small c)
      _ = C.card * b^n := by simp
      _ ≤ b * b^n := Nat.mul_le_mul_right _ hC
      _ = b^(n+1) := by rw [pow_succ, Nat.mul_comm]

theorem reuse_interval_coloring {ι : Type*} (L R : ι → ℝ)
    (hLR : ∀ i, L i ≤ R i) (B : ℕ) (s : Finset ι) :
    (∀ x : ℝ, (s.filter (fun j => L j ≤ x ∧ x ≤ R j)).card ≤ B) →
    ∃ f : ι → ℕ, (∀ i ∈ s, f i < B) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → L i ≤ R j → L j ≤ R i → f i ≠ f j := by
  classical
  induction s using Finset.strongInductionOn
  rename_i s ih
  intro hd
  by_cases hs : s.Nonempty
  · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image s L hs
    have hd' (x : ℝ) :
        ((s.erase i).filter (fun j => L j ≤ x ∧ x ≤ R j)).card ≤ B := by
      refine le_trans (Finset.card_le_card ?_) (hd x)
      intro j hj
      obtain ⟨hj', hx⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hj', hx⟩
    obtain ⟨f, hf, hdiff⟩ := ih (s.erase i) (Finset.erase_ssubset hi) hd'
    let active := s.filter (fun j => L j ≤ L i ∧ L i ≤ R j)
    have hiA : i ∈ active := Finset.mem_filter.mpr ⟨hi, le_rfl, hLR i⟩
    have hlt : ((active.erase i).image f).card < B := calc
      _ ≤ (active.erase i).card := Finset.card_image_le
      _ < active.card := Finset.card_lt_card (Finset.erase_ssubset hiA)
      _ ≤ B := hd (L i)
    have hfree : ∃ n ∈ Finset.range B, n ∉ (active.erase i).image f := by
      by_contra hn
      have sub : Finset.range B ⊆ (active.erase i).image f := by
        intro n hnB
        by_contra hnf
        exact hn ⟨n, hnB, hnf⟩
      have hh := Finset.card_le_card sub
      rw [Finset.card_range] at hh
      omega
    obtain ⟨n, hn, hnf⟩ := hfree
    have avoid (j : ι) (hj : j ∈ s) (hne : j ≠ i) (hr : L i ≤ R j) :
        n ≠ f j := by
      intro heq
      apply hnf
      exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr
        ⟨hne, Finset.mem_filter.mpr ⟨hj, hmax j hj, hr⟩⟩, heq.symm⟩
    refine ⟨fun j => if j = i then n else f j, ?_, ?_⟩
    · intro a ha
      by_cases h : a = i
      · simpa [h] using Finset.mem_range.mp hn
      · simpa [h] using hf a (Finset.mem_erase.mpr ⟨h, ha⟩)
    · intro a ha c hc hac h₁ h₂
      by_cases h : a = i
      · subst a
        simpa [Ne.symm hac] using avoid c hc (Ne.symm hac) h₁
      · by_cases h' : c = i
        · subst c
          simpa [h] using (avoid a ha h h₂).symm
        · simpa [h, h'] using hdiff a (Finset.mem_erase.mpr ⟨h, ha⟩)
            c (Finset.mem_erase.mpr ⟨h', hc⟩) hac h₁ h₂
  · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    subst s
    exact ⟨fun _ => 0, by simp, by simp⟩
```

```lean
open scoped ENNReal Pointwise

private theorem twoAnchor_short_set (D : Set ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hd : ∀ x ∈ D, ∀ y ∈ D, x - y ≤ a) :
    volume D ≤ ENNReal.ofReal a := by
  rcases Set.eq_empty_or_nonempty D with he | hn
  · simp [he]
  obtain ⟨z, hz⟩ := hn
  have hbd : BddBelow D :=
    ⟨z - a, fun y hy => by linarith only [hd z hz y hy]⟩
  have hs : D ⊆ Icc (sInf D) (sInf D + a) := by
    intro x hx
    have h : x - a ≤ sInf D :=
      le_csInf ⟨z, hz⟩ fun y hy => by linarith only [hd x hx y hy]
    exact ⟨csInf_le hbd hx, by linarith only [h]⟩
  simpa [Real.volume_Icc] using measure_mono (μ := volume) hs

private theorem twoAnchor_interval_window (T R : Set ℝ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hT : ∀ x ∈ T, ∀ y ∈ T, Icc x y ⊆ T)
    (hR : ∀ t : ℝ, t - a ∈ T → t + b ∈ T → t ∈ R) :
    volume (T \ R) ≤ ENNReal.ofReal (a + b) := by
  let L : Set ℝ := {t | t ∈ T ∧ t - a ∉ T}
  let H : Set ℝ := {t | t ∈ T ∧ t + b ∉ T}
  have hL : volume L ≤ ENNReal.ofReal a := by
    apply twoAnchor_short_set L a ha
    intro x hx y hy
    by_contra! h
    exact hx.2 (hT y hy.1 x hx.1 ⟨by linarith, by linarith⟩)
  have hH : volume H ≤ ENNReal.ofReal b := by
    apply twoAnchor_short_set H b hb
    intro x hx y hy
    by_contra! h
    exact hy.2 (hT y hy.1 x hx.1 ⟨by linarith, by linarith⟩)
  have hs : T \ R ⊆ L ∪ H := by
    intro t ht
    by_cases h : t - a ∈ T
    · exact Or.inr ⟨ht.1, fun h' => ht.2 (hR t h h')⟩
    · exact Or.inl ⟨ht.1, h⟩
  calc
    volume (T \ R) ≤ volume (L ∪ H) := measure_mono hs
    _ ≤ volume L + volume H := measure_union_le _ _
    _ ≤ ENNReal.ofReal a + ENNReal.ofReal b := add_le_add hL hH
    _ = _ := (ENNReal.ofReal_add ha hb).symm

theorem twoAnchor_half_chord_core {ι : Type*}
    (l : ι → Space →ₗ[ℝ] ℝ) (h : ι → ℝ) (K : Set Space)
    (hK : IsCompact K) (hrep : ∀ z, z ∈ K ↔ ∀ i, h i ≤ l i z)
    (q₀ q₁ : Space) :
    ∃ S : Set Space, S ⊆ K ∧ MeasurableSet S ∧
      ENNReal.ofReal (3 / 4) * volume K ≤ volume S ∧
      ∀ p ∈ K, ∀ q ∈ K, (∀ i, l i p = h i ∨ l i q = h i) →
        ∀ k : ℝ, 0 ≤ k → k ≤ 1 →
          p + k • (q - p) ∈ ({q₀, q₁} : Set Space) →
          ∀ x : Space,
            volume ((fun t : ℝ => x + t • (q - p)) ⁻¹' S) ≤
              ENNReal.ofReal (1 / 2) := by
  classical
  let U (v : Space) : Set Space :=
    (fun z : Space => (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • z) '' K
  let S := K \ (U q₀ ∪ U q₁)
  have hUc (v : Space) : IsCompact (U v) :=
    hK.image (show Continuous (fun z : Space =>
      (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • z) by fun_prop)
  have hscale (r : ℝ) (hr : 0 < r) :
      volume (r • K) = ENNReal.ofReal (r ^ 3) * volume K := by
    rw [Measure.addHaar_smul]
    simp [Space, abs_pow, abs_of_pos hr, ENNReal.ofReal_pow, hr.le]
  have hU (v : Space) : volume (U v) = ENNReal.ofReal (1 / 8) * volume K := by
    have he : U v = ((1 / 2 : ℝ) • v) +ᵥ ((1 / 2 : ℝ) • K) := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨y, hy, rfl⟩
    calc
      volume (U v) = volume ((1 / 2 : ℝ) • K) := by rw [he, measure_vadd]
      _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ 3) * volume K := hscale _ (by norm_num)
      _ = _ := by rw [show (1 / 2 : ℝ) ^ 3 = 1 / 8 by norm_num]
  have hsub : S ⊆ K := fun _ hz => hz.1
  refine ⟨S, hsub, hK.isClosed.measurableSet.diff
    ((hUc q₀).isClosed.measurableSet.union (hUc q₁).isClosed.measurableSet), ?_, ?_⟩
  · have hc : K ⊆ S ∪ (U q₀ ∪ U q₁) := by
      intro z hz
      by_cases hmem : z ∈ U q₀ ∪ U q₁
      · exact Or.inr hmem
      · exact Or.inl ⟨hz, hmem⟩
    have H : volume K ≤ volume S + (volume (U q₀) + volume (U q₁)) := calc
      volume K ≤ volume (S ∪ (U q₀ ∪ U q₁)) := measure_mono hc
      _ ≤ volume S + volume (U q₀ ∪ U q₁) := measure_union_le _ _
      _ ≤ _ := add_le_add le_rfl (measure_union_le _ _)
    simp only [hU] at H
    have hf : volume K ≠ ⊤ := hK.measure_lt_top.ne
    have hs : volume S ≠ ⊤ := ne_top_of_le_ne_top hf (measure_mono hsub)
    have hd : ENNReal.ofReal (1 / 8) * volume K ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf
    have hdd := ENNReal.add_ne_top.mpr ⟨hd, hd⟩
    have H' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hs, hdd⟩) H
    simp only [ENNReal.toReal_add hs hdd, ENNReal.toReal_add hd hd, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 8)] at H'
    apply (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf) hs).mp
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    linarith only [H']
  · intro p _ q _ hfaces k hk hk' hanchor x
    let w := q - p
    let v := p + k • w
    let T := (fun t : ℝ => x + t • w) ⁻¹' K
    let R := (fun t : ℝ => x + t • w) ⁻¹' (U q₀ ∪ U q₁)
    change volume (T \ R) ≤ ENNReal.ofReal (1 / 2)
    rw [← show k / 2 + (1 - k) / 2 = 1 / 2 by ring]
    apply twoAnchor_interval_window T R (k / 2) ((1 - k) / 2)
      (by linarith only [hk]) (by linarith only [hk'])
    · intro s hs t ht r hr
      apply (hrep (x + r • w)).2
      intro i
      have h₁ := (hrep (x + s • w)).1 hs i
      have h₂ := (hrep (x + t • w)).1 ht i
      simp only [map_add, map_smul, smul_eq_mul] at h₁ h₂ ⊢
      rcases le_total 0 (l i w) with hw | hw
      · exact h₁.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hr.1 hw))
      · exact h₂.trans (add_le_add le_rfl (mul_le_mul_of_nonpos_right hr.2 hw))
    · intro t hleft hright
      have hy : (2 : ℝ) • (x + t • w) - v ∈ K := by
        apply (hrep _).2
        intro i
        have h₁ := (hrep (x + (t - k / 2) • w)).1 hleft i
        have h₂ := (hrep (x + (t + (1 - k) / 2) • w)).1 hright i
        simp only [v, w, map_sub, map_add, map_smul, smul_eq_mul] at h₁ h₂ ⊢
        rcases hfaces i with he | he
        · nlinarith only [h₁, he]
        · nlinarith only [h₂, he]
      have hv : x + t • w ∈ U v := by
        refine ⟨_, hy, ?_⟩
        change (1 / 2 : ℝ) • v +
          (1 / 2 : ℝ) • ((2 : ℝ) • (x + t • w) - v) = x + t • w
        rw [smul_sub, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
        abel
      change v ∈ ({q₀, q₁} : Set Space) at hanchor
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hanchor
      change x + t • w ∈ U q₀ ∪ U q₁
      rcases hanchor with he | he
      · exact Or.inl (he ▸ hv)
      · exact Or.inr (he ▸ hv)
```

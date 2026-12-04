```lean
open scoped ENNReal

theorem cylinder_clipped_volume_by_overlap_shadows
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) [SFinite μ] (K : Set (E × ℝ))
    (hK : IsCompact K) (hc : Convex ℝ K) (B : Set E) (hB : MeasurableSet B) :
    (μ.prod volume) (K ∩ Prod.fst ⁻¹' B) =
      ∫⁻ s : ℝ in Ici 0,
        μ (B ∩ Prod.fst '' (K ∩ {z : E × ℝ | (z.1, z.2 - s) ∈ K})) := by
  classical
  let A := (K ×ˢ K) ∩
    {p : (E × ℝ) × (E × ℝ) | p.1.1 = p.2.1}
  let G (p : (E × ℝ) × (E × ℝ)) : ℝ × E := (p.1.2 - p.2.2, p.1.1)
  let D := G '' A
  have hA : IsCompact A := (hK.prod hK).inter_right (isClosed_eq (by fun_prop) (by fun_prop))
  have hDc : IsCompact D := hA.image (show Continuous G by dsimp [G]; fun_prop)
  have hD (s : ℝ) (x : E) :
      (s, x) ∈ D ↔ ∃ y : ℝ, (x, y) ∈ K ∧ (x, y - s) ∈ K := by
    constructor
    · rintro ⟨⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩, ⟨⟨h₁, h₂⟩, he⟩, h⟩
      change x₁ = x₂ at he
      subst x₂
      change (y₁ - y₂, x₁) = (s, x) at h
      cases h
      exact ⟨y₁, h₁, by rwa [show y₁ - (y₁ - y₂) = y₂ by ring]⟩
    · rintro ⟨y, hy, hy'⟩
      refine ⟨((x, y), (x, y - s)), ⟨⟨hy, hy'⟩, rfl⟩, ?_⟩
      change (y - (y - s), x) = (s, x)
      rw [show y - (y - s) = s by ring]
  let W := D ∩ ((Ici (0 : ℝ)) ×ˢ B)
  have hW : MeasurableSet W := hDc.isClosed.measurableSet.inter (measurableSet_Ici.prod hB)
  let S (x : E) := Prod.mk x ⁻¹' K
  have hsection (x : E) :
      S x = ∅ ∨ ∃ a b : ℝ, a ≤ b ∧ S x = Icc a b := by
    rcases Set.eq_empty_or_nonempty (S x) with he | hn
    · exact Or.inl he
    right
    have him : S x = Prod.snd '' (K ∩ Prod.fst ⁻¹' ({x} : Set E)) := by
      ext y
      constructor
      · intro hy
        exact ⟨(x, y), ⟨hy, rfl⟩, rfl⟩
      · rintro ⟨⟨v, w⟩, ⟨hw, hv⟩, rfl⟩
        change v = x at hv
        subst v
        exact hw
    have hsc : IsCompact (S x) := by
      rw [him]
      exact (hK.inter_right (isClosed_singleton.preimage continuous_fst)).image continuous_snd
    have hcv : Convex ℝ (S x) := by
      intro a ha b hb r t hr ht hrt
      have hp := hc (show (x, a) ∈ K from ha) (show (x, b) ∈ K from hb) hr ht hrt
      change (r • x + t • x, r • a + t • b) ∈ K at hp
      rwa [← add_smul, hrt, one_smul] at hp
    obtain ⟨a, ha⟩ := hsc.exists_isLeast hn
    obtain ⟨b, hb⟩ := hsc.exists_isGreatest hn
    have hab := ha.2 hb.1
    refine ⟨a, b, hab, Set.Subset.antisymm (fun y hy => ⟨ha.2 hy, hb.2 hy⟩) ?_⟩
    first
    | exact hcv.ordConnected.out ha.1 hb.1
    | simpa [segment_eq_Icc hab] using hcv.segment_subset ha.1 hb.1
    | intro y hy
      rcases eq_or_lt_of_le hab with rfl | hh
      · have : y = a := le_antisymm hy.2 hy.1
        simpa [this] using ha.1
      · have hd : 0 < b - a := sub_pos.mpr hh
        have h₁ := div_nonneg (sub_nonneg.mpr hy.2) hd.le
        have h₂ := div_nonneg (sub_nonneg.mpr hy.1) hd.le
        have H := hcv ha.1 hb.1 h₁ h₂ (by field_simp; ring)
        convert H using 1 <;> simp only [smul_eq_mul] <;> field_simp <;> ring
  have hfiber (x : E) :
      volume (Prod.mk x ⁻¹' (K ∩ Prod.fst ⁻¹' B)) =
        volume ((fun s : ℝ => (s, x)) ⁻¹' W) := by
    by_cases hx : x ∈ B
    · have hleft : Prod.mk x ⁻¹' (K ∩ Prod.fst ⁻¹' B) = S x := by
        ext y
        change ((x, y) ∈ K ∧ x ∈ B) ↔ (x, y) ∈ K
        simp [hx]
      rw [hleft]
      have hright (s : ℝ) : (s, x) ∈ W ↔
          (∃ y, y ∈ S x ∧ y - s ∈ S x) ∧ 0 ≤ s := by
        change ((s, x) ∈ D ∧ 0 ≤ s ∧ x ∈ B) ↔ _
        rw [hD]
        simp [S, hx]
      rcases hsection x with he | ⟨a, b, hab, he⟩
      · have hw : (fun s : ℝ => (s, x)) ⁻¹' W = ∅ := by
          ext s
          change (s, x) ∈ W ↔ False
          simp [hright, he]
        rw [he, hw]
      · have hw : (fun s : ℝ => (s, x)) ⁻¹' W = Icc 0 (b - a) := by
          ext s
          change (s, x) ∈ W ↔ 0 ≤ s ∧ s ≤ b - a
          rw [hright, he]
          constructor
          · rintro ⟨⟨y, hy, hy'⟩, hs⟩
            exact ⟨hs, by linarith only [hy.2, hy'.1]⟩
          · rintro ⟨hs, hs'⟩
            exact ⟨⟨b, ⟨hab, le_rfl⟩, ⟨by linarith, by linarith⟩⟩, hs⟩
        simp [he, hw, Real.volume_Icc]
    · have hl : Prod.mk x ⁻¹' (K ∩ Prod.fst ⁻¹' B) = ∅ := by
        ext y
        change ((x, y) ∈ K ∧ x ∈ B) ↔ False
        simp [hx]
      have hr : (fun s : ℝ => (s, x)) ⁻¹' W = ∅ := by
        ext s
        change ((s, x) ∈ D ∧ 0 ≤ s ∧ x ∈ B) ↔ False
        simp [hx]
      rw [hl, hr]
  calc
    _ = ∫⁻ x, volume (Prod.mk x ⁻¹' (K ∩ Prod.fst ⁻¹' B)) ∂μ :=
      Measure.prod_apply (hK.isClosed.measurableSet.inter (measurable_fst hB))
    _ = ∫⁻ x, volume ((fun s : ℝ => (s, x)) ⁻¹' W) ∂μ := by
      exact lintegral_congr hfiber
    _ = (volume.prod μ) W := by
      symm
      first | exact Measure.prod_apply_symm hW | exact?
    _ = _ := by
      rw [Measure.prod_apply hW, ← lintegral_indicator measurableSet_Ici]
      apply lintegral_congr
      intro s
      by_cases hs : s ∈ Ici (0 : ℝ)
      · rw [indicator_of_mem hs]
        congr 1
        ext x
        change ((s, x) ∈ D ∧ s ∈ Ici 0 ∧ x ∈ B) ↔ _
        rw [hD]
        constructor
        · rintro ⟨⟨y, hy, hy'⟩, _, hx⟩
          exact ⟨hx, ⟨(x, y), ⟨hy, hy'⟩, rfl⟩⟩
        · rintro ⟨hx, ⟨⟨v, y⟩, ⟨hy, hy'⟩, he⟩⟩
          change v = x at he
          subst v
          exact ⟨⟨y, hy, hy'⟩, hs, hx⟩
      · rw [indicator_of_notMem hs]
        have he : Prod.mk s ⁻¹' W = ∅ := by
          ext x
          change ((s, x) ∈ D ∧ s ∈ Ici 0 ∧ x ∈ B) ↔ False
          simp [hs]
        simp [he]
```

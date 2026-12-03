```lean
def fiberBarySimplex : Set (Fin 4 → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

noncomputable def fiberBaryOffset (w : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i => max 0 (-w i)

theorem fiberBary_overlap (w : Fin 4 → ℝ) (hw : ∑ i, w i = 0)
    (hk : 0 < 1 - ∑ i, fiberBaryOffset w i) :
    fiberBarySimplex ∩ (fun x => x + w) ⁻¹' fiberBarySimplex =
      (fun y => fiberBaryOffset w + (1 - ∑ i, fiberBaryOffset w i) • y) ''
        fiberBarySimplex := by
  let b := fiberBaryOffset w
  let k := 1 - ∑ i, b i
  have hk' : 0 < k := hk
  ext x
  constructor
  · rintro ⟨⟨hx, hs⟩, hxw⟩
    have hl (i : Fin 4) : b i ≤ x i := by
      have hi : 0 ≤ x i + w i := hxw.1 i
      exact max_le (hx i) (by linarith)
    refine ⟨fun i => (x i - b i) / k, ⟨fun i => div_nonneg (sub_nonneg.mpr (hl i)) hk'.le,
      ?_⟩, ?_⟩
    · rw [← Finset.sum_div, Finset.sum_sub_distrib, hs]
      exact div_self hk'.ne'
    · funext i
      change b i + k * ((x i - b i) / k) = x i
      field_simp [hk'.ne'] <;> ring
  · rintro ⟨y, ⟨hy, hs⟩, rfl⟩
    have hsum : ∑ i, (b i + k * y i) = 1 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hs, mul_one]
      dsimp only [k]
      ring
    have hn (i : Fin 4) : 0 ≤ k * y i := mul_nonneg hk'.le (hy i)
    refine ⟨⟨fun i => add_nonneg (le_max_left _ _) (hn i), hsum⟩, ⟨?_, ?_⟩⟩
    · intro i
      change 0 ≤ b i + k * y i + w i
      have hi : -w i ≤ b i := le_max_right _ _
      linarith [hn i]
    · change ∑ i, (b i + k * y i + w i) = 1
      rw [Finset.sum_add_distrib, hsum, hw, add_zero]

theorem fiberTetra_overlap (F : (Fin 4 → ℝ) →ₗ[ℝ] Space)
    (hinj : InjOn F {x : Fin 4 → ℝ | ∑ i, x i = 1})
    (w : Fin 4 → ℝ) (hw : ∑ i, w i = 0)
    (hk : 0 < 1 - ∑ i, fiberBaryOffset w i) :
    (F '' fiberBarySimplex) ∩ (fun z => z + F w) ⁻¹' (F '' fiberBarySimplex) =
      (fun z => F (fiberBaryOffset w) + (1 - ∑ i, fiberBaryOffset w i) • z) ''
        (F '' fiberBarySimplex) := by
  have he : F '' (fiberBarySimplex ∩ (fun x => x + w) ⁻¹' fiberBarySimplex) =
      (F '' fiberBarySimplex) ∩ (fun z => z + F w) ⁻¹' (F '' fiberBarySimplex) := by
    ext z
    constructor
    · rintro ⟨x, ⟨hx, hxw⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, ⟨x + w, hxw, F.map_add x w⟩⟩
    · rintro ⟨⟨x, hx, rfl⟩, y, hy, heq⟩
      have hsum : ∑ i, (x + w) i = 1 := by
        simp only [Pi.add_apply, Finset.sum_add_distrib, hx.2, hw, add_zero]
      have heq' : F y = F x + F w := heq
      have hxy : y = x + w := hinj hy.2 hsum (heq'.trans (F.map_add x w).symm)
      exact ⟨x, ⟨hx, hxy ▸ hy⟩, rfl⟩
  rw [← he, fiberBary_overlap w hw hk, Set.image_image, Set.image_image]
  simp only [map_add, map_smul]
```

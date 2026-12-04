```lean
namespace FibreSum

noncomputable section
open Set Filter
open scoped Topology

theorem cwChord_endpoints {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : IsCompact S) {x v : E} (hx : x ∈ S) (hv0 : v ≠ 0)
    (hv : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ S) :
    ∃ (p q : E) (a b : ℝ),
      p ∈ S ∧ q ∈ S ∧ 0 < a ∧ 0 < b ∧ a + b = 1 ∧ a • p + b • q = x ∧
      (∀ t : ℝ, 0 < t → p + t • v ∉ S) ∧
      (∀ t : ℝ, 0 < t → q + t • (-v) ∉ S) := by
  let f : ℝ → E := fun t => x + t • v
  have hf : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  obtain ⟨m, _, hm⟩ := hS.exists_isMaxOn ⟨x, hx⟩ continuous_norm.continuousOn
  let L : ℝ := (‖m‖ + ‖x‖) / ‖v‖
  have hL (t : ℝ) (ht : f t ∈ S) : t ∈ Icc (-L) L := by
    apply abs_le.mp
    apply (le_div_iff₀ (norm_pos_iff.mpr hv0)).2
    calc
      |t| * ‖v‖ = ‖f t - x‖ := by simp [f, norm_smul, Real.norm_eq_abs]
      _ ≤ ‖f t‖ + ‖x‖ := norm_sub_le _ _
      _ ≤ ‖m‖ + ‖x‖ := add_le_add_right ((isMaxOn_iff.mp hm) _ ht) _
  let T : Set ℝ := Icc (-L) L ∩ f ⁻¹' S
  have hT : IsCompact T := isCompact_Icc.inter_right (hS.isClosed.preimage hf)
  have memT (t : ℝ) : t ∈ T ↔ f t ∈ S := ⟨fun h => h.2, fun h => ⟨hL t h, h⟩⟩
  have hn : T.Nonempty := ⟨0, (memT 0).2 (by simpa [f] using hx)⟩
  obtain ⟨l, hl, hmin⟩ := hT.exists_isMinOn hn (continuous_id : Continuous (id : ℝ → ℝ)).continuousOn
  obtain ⟨u, hu, hmax⟩ := hT.exists_isMaxOn hn (continuous_id : Continuous (id : ℝ → ℝ)).continuousOn
  have lo (t : ℝ) (ht : f t ∈ S) : l ≤ t := (isMinOn_iff.mp hmin) t ((memT t).2 ht)
  have hi (t : ℝ) (ht : f t ∈ S) : t ≤ u := (isMaxOn_iff.mp hmax) t ((memT t).2 ht)
  have hl0 : l < 0 := by
    have hh : ∀ᶠ t : ℝ in 𝓝[<] 0, t < 0 := self_mem_nhdsWithin
    obtain ⟨t, ht, hmem⟩ := (hh.and (hv.filter_mono nhdsWithin_le_nhds)).exists
    exact (lo t hmem).trans_lt ht
  have hu0 : 0 < u := by
    have hh : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t, ht, hmem⟩ := (hh.and (hv.filter_mono nhdsWithin_le_nhds)).exists
    exact ht.trans_le (hi t hmem)
  have hd : 0 < u-l := sub_pos.mpr (hl0.trans hu0)
  let a := -l / (u-l)
  let b := u / (u-l)
  have hab : a+b=1 := by dsimp [a,b]; field_simp [hd.ne']; <;> ring
  have hz : a*u+b*l=0 := by dsimp [a,b]; field_simp [hd.ne']; <;> ring
  refine ⟨f u, f l, a, b, (memT u).1 hu, (memT l).1 hl,
    div_pos (neg_pos.mpr hl0) hd, div_pos hu0 hd, hab, ?_, ?_, ?_⟩
  · calc
      a • f u + b • f l = (a+b) • x + (a*u+b*l) • v := by
        simp only [f, smul_add, add_smul, smul_smul]
        abel
      _ = x := by rw [hab, hz, one_smul, zero_smul, add_zero]
  · intro t ht hbad
    have hmem : f (u+t) ∈ S := by simpa only [f, add_smul, add_assoc] using hbad
    linarith only [hi (u+t) hmem, ht]
  · intro t ht hbad
    have he : f (l-t) = f l + t • (-v) := by
      simp only [f, sub_smul, smul_neg, sub_eq_add_neg, add_assoc]
    linarith only [lo (l-t) (he ▸ hbad), ht]

end
end FibreSum
```

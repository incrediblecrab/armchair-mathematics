```lean
open Filter in
theorem compact_analytic_zero_list_and_gap
    {U K : Set ℂ} {f : ℂ → ℂ} {w : ℂ}
    (hU : IsPreconnected U) (hf : AnalyticOnNhd ℂ f U)
    (hw : w ∈ U) (hnw : f w ≠ 0) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (D : Finset ℂ) (Z : Multiset ℂ),
      (∀ z, z ∈ D ↔ z ∈ K ∧ f z = 0) ∧
      (∀ z, Z.count z = if z ∈ D then (analyticOrderAt f z).toNat else 0) ∧
      ∀ c : ℝ, ∃ η : ℝ, 0 < η ∧ ∀ z ∈ D, c < z.re → c + η < z.re := by
  classical
  have nb (p : K) : ∃ V : Set ℂ, IsOpen V ∧ (p : ℂ) ∈ V ∧
      ∀ z ∈ V, f z = 0 → z = (p : ℂ) := by
    have hp : (p : ℂ) ∈ U := hKU p.property
    have ha := hf (p : ℂ) hp
    have hd : (∀ᶠ z in nhds (p : ℂ), f z = 0) ∨
        ∀ᶠ z in nhdsWithin (p : ℂ) ({(p : ℂ)}ᶜ : Set ℂ), f z ≠ 0 := by
      first | exact ha.eventually_eq_zero_or_eventually_ne_zero | exact?
    rcases hd with hflat | hiso
    · have hzero : AnalyticOnNhd ℂ (fun _ : ℂ => (0 : ℂ)) U :=
        fun _ _ => analyticAt_const
      have he : f =ᶠ[nhds (p : ℂ)] (fun _ : ℂ => (0 : ℂ)) := hflat
      have hid : Set.EqOn f (fun _ : ℂ => (0 : ℂ)) U := by
        first
        | exact hf.eqOn_of_preconnected_of_eventuallyEq hzero hU hp he
        | exact?
      exact (hnw (hid hw)).elim
    · have hev : ∀ᶠ z in nhds (p : ℂ), z ≠ (p : ℂ) → f z ≠ 0 :=
        eventually_nhdsWithin_iff.mp hiso
      obtain ⟨V, hV, hVo, hpV⟩ := mem_nhds_iff.mp hev
      refine ⟨V, hVo, hpV, ?_⟩
      intro z hz hfz
      by_contra hzp
      exact hV hz hzp hfz
  choose V hopen hmem hiso using nb
  have hcover : K ⊆ ⋃ p : K, V p := by
    intro z hz
    exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hmem ⟨z, hz⟩⟩
  obtain ⟨I, hI⟩ := hK.elim_finite_subcover V hopen hcover
  let D := (I.image (fun p : K => (p : ℂ))).filter (fun z => f z = 0)
  have hD (z : ℂ) : z ∈ D ↔ z ∈ K ∧ f z = 0 := by
    constructor
    · intro hz
      obtain ⟨him, hfz⟩ := Finset.mem_filter.mp hz
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp him
      exact ⟨p.property, hfz⟩
    · rintro ⟨hz, hfz⟩
      obtain ⟨p, h⟩ := Set.mem_iUnion.mp (hI hz)
      obtain ⟨hp, hzV⟩ := Set.mem_iUnion.mp h
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨p, hp, (hiso p z hzV hfz).symm⟩, hfz⟩
  let m (z : ℂ) := (analyticOrderAt f z).toNat
  have hcount (A : Finset ℂ) (z : ℂ) :
      (∑ p ∈ A, Multiset.replicate (m p) p).count z = if z ∈ A then m z else 0 := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert p A hp ih =>
        by_cases he : z = p
        · subst z
          simp [Finset.sum_insert, hp, ih]
        · simp [Finset.sum_insert, hp, ih, he]
          first
          | exact fun hz => he (Multiset.eq_of_mem_replicate hz)
          | exact fun hz => he (Multiset.eq_of_mem_replicate hz).symm
          | have hn (n : ℕ) : z ∉ Multiset.replicate n p := by
              induction n with
              | zero => simp
              | succ n ihn => simp [Multiset.replicate_succ, he, Ne.symm he, ihn]
            exact hn _
  refine ⟨D, ∑ p ∈ D, Multiset.replicate (m p) p, hD, hcount D, ?_⟩
  intro c
  have gap (A : Finset ℂ) :
      ∃ η : ℝ, 0 < η ∧ ∀ z ∈ A, c < z.re → c + η < z.re := by
    induction A using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert p A _ ih =>
        obtain ⟨e, he, hgap⟩ := ih
        by_cases hcp : c < p.re
        · refine ⟨min e ((p.re - c) / 2), lt_min he (by linarith), ?_⟩
          intro z hz hcz
          rcases Finset.mem_insert.mp hz with heq | hzA
          · rw [heq]
            linarith [min_le_right e ((p.re - c) / 2)]
          · linarith [min_le_left e ((p.re - c) / 2), hgap z hzA hcz]
        · refine ⟨e, he, ?_⟩
          intro z hz hcz
          rcases Finset.mem_insert.mp hz with heq | hzA
          · exact (hcp (heq ▸ hcz)).elim
          · exact hgap z hzA hcz
  exact gap D
```

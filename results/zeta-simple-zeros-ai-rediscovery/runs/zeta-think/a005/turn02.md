```lean
open Filter in
theorem finite_principal_part_remainder
    {U : Set ℂ} (P : Finset ℂ) (L a : ℂ → ℂ)
    (hregular : ∀ p ∈ U, p ∉ P → AnalyticAt ℂ L p)
    (hpole : ∀ p ∈ P, ∃ H : ℂ → ℂ, AnalyticAt ℂ H p ∧
      ∀ᶠ z in nhdsWithin p ({p}ᶜ : Set ℂ), L z = a p / (z - p) + H z) :
    ∃ R : ℂ → ℂ, AnalyticOnNhd ℂ R U ∧
      ∀ z ∉ P, L z = (∑ p ∈ P, a p / (z - p)) + R z := by
  classical
  choose H hH hlocal using
    (fun p : {p : ℂ // p ∈ P} => hpole p.val p.property)
  let pp (D : Finset ℂ) (z : ℂ) : ℂ := ∑ q ∈ D, a q / (z - q)
  have avoid (D : Finset ℂ) {p : ℂ} (hp : p ∉ D) :
      ∀ᶠ z in nhds p, z ∉ D :=
    D.finite_toSet.isClosed.isOpen_compl.mem_nhds hp
  have reg (D : Finset ℂ) (p : ℂ) : p ∉ D → AnalyticAt ℂ (pp D) p := by
    induction D using Finset.induction_on with
    | empty =>
        intro _
        simpa [pp] using
          (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) p)
    | @insert q D hq ih =>
        intro hp
        have hpq : p ≠ q := by
          rintro rfl
          exact hp (Finset.mem_insert_self _ _)
        have hpD : p ∉ D := fun h => hp (Finset.mem_insert.mpr (Or.inr h))
        have hc : AnalyticAt ℂ (fun _ : ℂ => a q) p := analyticAt_const
        have hd : AnalyticAt ℂ (fun z : ℂ => z - q) p :=
          analyticAt_id.sub analyticAt_const
        have hsplit : pp (insert q D) =
            ((fun _ : ℂ => a q) / (fun z : ℂ => z - q)) + pp D := by
          funext z
          change (∑ r ∈ insert q D, a r / (z - r)) =
            a q / (z - q) + ∑ r ∈ D, a r / (z - r)
          rw [Finset.sum_insert hq]
        rw [hsplit]
        exact (hc.div hd (sub_ne_zero.mpr hpq)).add (ih hpD)
  have transfer {p : ℂ} {g h : ℂ → ℂ}
      (hg : AnalyticAt ℂ g p) (he : g =ᶠ[nhds p] h) : AnalyticAt ℂ h p := by
    first
    | exact hg.congr he
    | exact hg.congr he.symm
    | exact he.analyticAt_iff.mp hg
    | obtain ⟨s, hs⟩ := hg
      exact ⟨s, hs.congr he⟩
    | exact?
  let R (z : ℂ) : ℂ :=
    if hz : z ∈ P then H ⟨z, hz⟩ z - pp (P.erase z) z else L z - pp P z
  refine ⟨R, ?_, ?_⟩
  · intro p hU
    by_cases hp : p ∈ P
    · have hr : AnalyticAt ℂ (fun z => H ⟨p, hp⟩ z - pp (P.erase p) z) p :=
        (hH ⟨p, hp⟩).sub (reg (P.erase p) p (by simp))
      apply transfer hr
      have he : ∀ᶠ z in nhds p, z ∈ ({p}ᶜ : Set ℂ) →
          L z = a p / (z - p) + H ⟨p, hp⟩ z :=
        eventually_nhdsWithin_iff.mp (hlocal ⟨p, hp⟩)
      filter_upwards [avoid (P.erase p) (p := p) (by simp), he] with z hz hez
      by_cases hzp : z = p
      · subst z
        simp [R, hp]
      · have hzP : z ∉ P := fun h => hz (Finset.mem_erase.mpr ⟨hzp, h⟩)
        have hsplit : pp P z = a p / (z - p) + pp (P.erase p) z := by
          exact (Finset.add_sum_erase P (fun q => a q / (z - q)) hp).symm
        change H ⟨p, hp⟩ z - pp (P.erase p) z = R z
        rw [show R z = L z - pp P z by simp [R, hzP],
          hez (by simpa using hzp), hsplit]
        ring
    · apply transfer ((hregular p hU hp).sub (reg P p hp))
      filter_upwards [avoid P hp] with z hz
      simp [R, hz, Pi.sub_apply]
  · intro z hz
    change L z = pp P z + R z
    simp [R, hz] <;> ring
```

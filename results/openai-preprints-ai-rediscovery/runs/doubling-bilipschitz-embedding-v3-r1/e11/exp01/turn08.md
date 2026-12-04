```lean
namespace DemandCuts

private theorem interpolate_last (f : ℚ → ℚ) (hf : StrictMono f)
    (s t v : ℚ) (hst : s < t) (hv : f s < v) :
    ∃ g : ℚ → ℚ, StrictMono g ∧ (∀ z ≤ s, g z = f z) ∧ g t = v := by
  let c := (v - f s) / (t - s)
  have hc : 0 < c := div_pos (sub_pos.mpr hv) (sub_pos.mpr hst)
  let g (z : ℚ) := if z ≤ s then f z else f s + c * (z - s)
  refine ⟨g, ?_, fun z hz => by simp [g, hz], ?_⟩
  · intro x y hxy
    by_cases hy : y ≤ s
    · simpa only [g, if_pos hy, if_pos (hxy.le.trans hy)] using hf hxy
    by_cases hx : x ≤ s
    · simp only [g, if_pos hx, if_neg hy]
      have hp := mul_pos hc (sub_pos.mpr (lt_of_not_ge hy))
      linarith [hf.monotone hx]
    · simp only [g, if_neg hx, if_neg hy]
      exact add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right hxy s) hc) _
  · simp only [g, if_neg (not_le_of_gt hst), c,
      div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hst))]
    ring

/-- A tuple can be moved to any other tuple with the same weak order type.
The increasing map is defined on all rationals, so it moves extra indices
of an incident demand at the same time. -/
theorem move_rational_marks {I : Type*} [Fintype I] (x y : I → ℚ)
    (ht : ∀ i j, x i ≤ x j ↔ y i ≤ y j) :
    ∃ f : ℚ → ℚ, StrictMono f ∧ ∀ i, f (x i) = y i := by
  classical
  have sync {i j} (he : x i = x j) : y i = y j :=
    le_antisymm ((ht i j).mp he.le) ((ht j i).mp he.ge)
  have aux (n : ℕ) (A : Finset I) (hA : A.card ≤ n) :
      ∃ f : ℚ → ℚ, StrictMono f ∧ ∀ i ∈ A, f (x i) = y i := by
    induction n generalizing A with
    | zero =>
      have he := Finset.card_eq_zero.mp (show A.card = 0 by omega)
      exact ⟨id, strictMono_id, by simp [he]⟩
    | succ n ih =>
      by_cases hne : A.Nonempty
      · obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image A x hne
        let B := A.erase m
        have hB : B.card ≤ n := by
          simp only [B, Finset.card_erase_of_mem hm]
          omega
        obtain ⟨f, hf, hfit⟩ := ih B hB
        have step : ∃ g : ℚ → ℚ, StrictMono g ∧ g (x m) = y m ∧
            ∀ i ∈ B, g (x i) = y i := by
          by_cases hneB : B.Nonempty
          · obtain ⟨l, hl, htop⟩ := Finset.exists_max_image B x hneB
            have hlm := hmax l (Finset.mem_of_mem_erase hl)
            rcases lt_or_eq_of_le hlm with hlt | he
            · have hyl : y l < y m :=
                lt_of_not_ge (fun h => hlt.not_ge ((ht m l).mpr h))
              obtain ⟨g, hg, hagree, hgm⟩ := interpolate_last f hf (x l) (x m) (y m)
                hlt (by rwa [hfit l hl])
              exact ⟨g, hg, hgm, fun i hi => (hagree _ (htop i hi)).trans (hfit i hi)⟩
            · exact ⟨f, hf, (congrArg f he.symm).trans ((hfit l hl).trans (sync he)), hfit⟩
          · exact ⟨fun z => y m + (z - x m), fun a b hab => by dsimp; linarith,
              by simp, fun i hi => (hneB ⟨i, hi⟩).elim⟩
        obtain ⟨g, hg, hgm, hgB⟩ := step
        refine ⟨g, hg, fun i hi => ?_⟩
        by_cases he : i = m
        · simpa only [he] using hgm
        · exact hgB i (Finset.mem_erase.mpr ⟨he, hi⟩)
      · exact ⟨id, strictMono_id, fun i hi => (hne ⟨i, hi⟩).elim⟩
  obtain ⟨f, hf, hfit⟩ := aux _ Finset.univ le_rfl
  exact ⟨f, hf, fun i => hfit i (Finset.mem_univ i)⟩

end DemandCuts
```

```lean
theorem tetrahedral_joint_translate_profile
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (e : (Fin 3 → ℝ) ≃ₗ[ℝ] Space) (o : Space) (v : ι → Space) :
    let S : Set (Fin 3 → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) ≤ 1}
    let T := (fun x => o + e x) '' S
    let d := fun j => e.symm (v j)
    ∃ b : Fin 3 → ℝ, ∃ h : ℝ,
      (∀ i, IsGreatest (Set.range (fun j => -(d j i))) (b i)) ∧
      IsGreatest (Set.range (fun j => ∑ i, d j i)) h ∧
      let ρ := h + ∑ i, b i
      0 ≤ ρ ∧ ∀ t : ℝ, 0 ≤ t →
        {z : Space | ∀ j, z + t • v j ∈ T} =
          if t * ρ ≤ 1 then
            (fun z : Space => o + e (t • b) + (1 - t * ρ) • (z - o)) '' T
          else ∅ := by
  classical
  intro S T d
  have greatest (f : ι → ℝ) : ∃ a, IsGreatest (Set.range f) a := by
    obtain ⟨j, _, hj⟩ := Finset.exists_max_image (Finset.univ : Finset ι) f
      Finset.univ_nonempty
    refine ⟨f j, ⟨j, rfl⟩, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact hj k (Finset.mem_univ k)
  choose b hb using fun i : Fin 3 => greatest (fun j : ι => -(d j i))
  obtain ⟨h, hh⟩ := greatest (fun j : ι => ∑ i, d j i)
  let ρ := h + ∑ i, b i
  have hbj (i : Fin 3) (j : ι) : -(d j i) ≤ b i := (hb i).2 ⟨j, rfl⟩
  have hhj (j : ι) : (∑ i, d j i) ≤ h := hh.2 ⟨j, rfl⟩
  refine ⟨b, h, hb, hh, ?_, ?_⟩
  · let j : ι := Classical.choice ‹Nonempty ι›
    have H := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hbj i j)
    rw [Finset.sum_neg_distrib] at H
    change 0 ≤ h + ∑ i, b i
    linarith only [H, hhj j]
  · intro t ht
    let r := 1 - t * ρ
    have coord (x : Fin 3 → ℝ) : o + e x ∈ T ↔ x ∈ S := by
      constructor
      · rintro ⟨y, hy, he⟩
        have hyx : y = x := e.injective (add_left_cancel he)
        exact hyx ▸ hy
      · intro hx
        exact ⟨x, hx, rfl⟩
    have shift (x : Fin 3 → ℝ) (j : ι) :
        (o + e x) + t • v j = o + e (x + t • d j) := by
      simp [d, add_assoc]
    have sumshift (x a : Fin 3 → ℝ) :
        (∑ i, (x + t • a) i) = (∑ i, x i) + t * ∑ i, a i := by
      simp [Finset.sum_add_distrib, Finset.mul_sum, smul_eq_mul]
    have scale (y : Fin 3 → ℝ) (hr : 0 ≤ r) :
        ((∀ i, 0 ≤ y i) ∧ (∑ i, y i) ≤ r) ↔ ∃ x ∈ S, r • x = y := by
      constructor
      · rintro ⟨hy, hs⟩
        by_cases h0 : r = 0
        · have hy0 : y = 0 := by
            funext i
            have H : y i ≤ ∑ j, y j :=
              Finset.single_le_sum (fun j _ => hy j) (Finset.mem_univ i)
            exact le_antisymm (H.trans (hs.trans h0.le)) (hy i)
          exact ⟨0, by simp [S], by simp [hy0]⟩
        · have hp : 0 < r := lt_of_le_of_ne hr h0.symm
          refine ⟨r⁻¹ • y, ⟨fun i => mul_nonneg (inv_nonneg.mpr hr) (hy i), ?_⟩, ?_⟩
          · change (∑ i, r⁻¹ * y i) ≤ 1
            rw [← Finset.mul_sum, mul_comm, ← div_eq_mul_inv]
            exact (div_le_one hp).mpr hs
          · rw [smul_smul, mul_inv_cancel₀ h0, one_smul]
      · rintro ⟨x, ⟨hx, hs⟩, rfl⟩
        refine ⟨fun i => mul_nonneg hr (hx i), ?_⟩
        change (∑ i, r * x i) ≤ r
        rw [← Finset.mul_sum]
        simpa using mul_le_mul_of_nonneg_left hs hr
    ext z
    let y := e.symm (z - o) - t • b
    have hz : o + e (y + t • b) = z := by
      calc
        _ = o + (z - o) := by simp [y]
        _ = z := by abel
    have he (j : ι) :
        z + t • v j ∈ T ↔ y + t • b + t • d j ∈ S := by
      rw [← hz, shift, coord]
    -- The four supporting walls may attain their extrema at different shifts.
    have pair : (∀ j, z + t • v j ∈ T) ↔
        ((∀ i, 0 ≤ y i) ∧ (∑ i, y i) ≤ r) := by
      constructor
      · intro H
        constructor
        · intro i
          obtain ⟨k, hk⟩ := (hb i).1
          change -(d k i) = b i at hk
          have Hy := ((he k).mp (H k)).1 i
          change 0 ≤ y i + t * b i + t * d k i at Hy
          rw [← hk] at Hy
          linarith only [Hy]
        · obtain ⟨k, hk⟩ := hh.1
          change (∑ i, d k i) = h at hk
          have Hy := ((he k).mp (H k)).2
          rw [sumshift, sumshift, hk] at Hy
          dsimp only [r, ρ]
          linarith only [Hy]
      · rintro ⟨hy, hs⟩ j
        apply (he j).mpr
        constructor
        · intro i
          change 0 ≤ y i + t * b i + t * d j i
          linarith only [hy i, mul_le_mul_of_nonneg_left (hbj i j) ht]
        · change (∑ i, (y + t • b + t • d j) i) ≤ 1
          rw [sumshift, sumshift]
          dsimp only [r, ρ] at hs
          linarith only [hs, mul_le_mul_of_nonneg_left (hhj j) ht]
    change (∀ j, z + t • v j ∈ T) ↔ z ∈
      (if t * ρ ≤ 1 then (fun q : Space => o + e (t • b) + r • (q - o)) '' T else ∅)
    rw [pair]
    by_cases ht₁ : t * ρ ≤ 1
    · rw [if_pos ht₁, scale y (sub_nonneg.mpr ht₁)]
      have comb (x : Fin 3 → ℝ) :
          o + e (t • b) + r • ((o + e x) - o) = o + e (r • x + t • b) := by
        have hx : (o + e x) - o = e x := by abel
        simp only [hx, map_add, map_smul]
        abel
      constructor
      · rintro ⟨x, hx, hxy⟩
        refine ⟨o + e x, (coord x).mpr hx, ?_⟩
        change o + e (t • b) + r • ((o + e x) - o) = z
        rw [comb, hxy, hz]
      · rintro ⟨q, ⟨x, hx, rfl⟩, hq⟩
        change o + e (t • b) + r • ((o + e x) - o) = z at hq
        rw [comb, ← hz] at hq
        have H : r • x + t • b = y + t • b := e.injective (add_left_cancel hq)
        exact ⟨x, hx, add_right_cancel H⟩
    · rw [if_neg ht₁]
      constructor
      · rintro ⟨hy, hs⟩
        have H := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hy i)
        change False
        dsimp only [r] at hs
        exact ht₁ (by linarith only [H, hs])
      · intro H
        exact False.elim H
```

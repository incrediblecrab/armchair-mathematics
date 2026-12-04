```lean
open scoped Pointwise ENNReal

theorem tetra_physical_overlap_volume
    (F : (Fin 3 → ℝ) ≃ₗ[ℝ] Space) (o w : Space) :
    let T : Set (Fin 3 → ℝ) :=
      {a | (∀ i, 0 ≤ a i) ∧ (∑ i, a i) ≤ 1}
    let K : Set Space := (fun a => o + F a) '' T
    let d := F.symm w
    let h := max (∑ i, max (d i) 0) (∑ i, max (-(d i)) 0)
    volume (K ∩ {z | z - w ∈ K}) =
      ENNReal.ofReal ((max 0 (1 - h)) ^ 3) * volume K := by
  intro T K d h
  let p : Fin 3 → ℝ := fun i => max (d i) 0
  let n : Fin 3 → ℝ := fun i => max (-(d i)) 0
  let r := 1 - h
  let R : Set (Fin 3 → ℝ) := {a | (∀ i, 0 ≤ a i) ∧ (∑ i, a i) ≤ r}
  let X (a : Fin 3 → ℝ) := o + F (p + a)
  have hd : d = p - n := by
    funext i
    change d i = max (d i) 0 - max (-(d i)) 0
    rcases le_total 0 (d i) with hi | hi
    · simp [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi)]
    · simp [max_eq_right hi, max_eq_left (neg_nonneg.mpr hi)]
  have hw : F (p - n) = w := by
    rw [← hd]
    exact F.apply_symm_apply w
  have hshift (a : Fin 3 → ℝ) : o + F (p + a) - w = o + F (n + a) := by
    rw [← hw]
    simp only [map_add, map_sub]
    abel
  have hK (a : Fin 3 → ℝ) : o + F a ∈ K ↔ a ∈ T := by
    constructor
    · rintro ⟨b, hb, he⟩
      have hba : b = a := F.injective (add_left_cancel he)
      simpa only [hba] using hb
    · exact fun ha => ⟨a, ha, rfl⟩
  have hinj : Function.Injective X := by
    intro a b he
    change o + F (p + a) = o + F (p + b) at he
    exact add_left_cancel (F.injective (add_left_cancel he))
  have hsur : Function.Surjective X := by
    intro z
    refine ⟨F.symm (z - o) - p, ?_⟩
    change o + F (p + (F.symm (z - o) - p)) = z
    rw [show p + (F.symm (z - o) - p) = F.symm (z - o) by abel,
      F.apply_symm_apply]
    abel
  have hcoord (a : Fin 3 → ℝ) : X a ∈ K ∩ {z | z - w ∈ K} ↔ a ∈ R := by
    change (o + F (p + a) ∈ K ∧ o + F (p + a) - w ∈ K) ↔ _
    simp only [hshift, hK]
    change (((∀ i, 0 ≤ p i + a i) ∧ (∑ i, (p i + a i)) ≤ 1) ∧
      ((∀ i, 0 ≤ n i + a i) ∧ (∑ i, (n i + a i)) ≤ 1)) ↔
      (∀ i, 0 ≤ a i) ∧ (∑ i, a i) ≤ 1 - max (∑ i, p i) (∑ i, n i)
    simp only [Finset.sum_add_distrib]
    constructor
    · rintro ⟨⟨hap, hP⟩, han, hN⟩
      constructor
      · intro i
        rcases le_total (d i) 0 with hi | hi
        · simpa only [p, max_eq_right hi, zero_add] using hap i
        · simpa only [n, max_eq_right (neg_nonpos.mpr hi), zero_add] using han i
      · have hm : max (∑ i, p i) (∑ i, n i) ≤ 1 - ∑ i, a i :=
          max_le (by linarith only [hP]) (by linarith only [hN])
        linarith only [hm]
    · rintro ⟨ha, hs⟩
      exact ⟨⟨fun i => add_nonneg (le_max_right _ _) (ha i),
          by linarith only [hs, le_max_left (∑ i, p i) (∑ i, n i)]⟩,
        ⟨fun i => add_nonneg (le_max_right _ _) (ha i),
          by linarith only [hs, le_max_right (∑ i, p i) (∑ i, n i)]⟩⟩
  by_cases hr : 0 < r
  · let t := o + F p - r • o
    have hhom (b : Fin 3 → ℝ) : t + r • (o + F b) = X (r • b) := by
      dsimp only [t, X]
      simp only [smul_add, map_add, map_smul]
      abel
    have heq : K ∩ {z | z - w ∈ K} = t +ᵥ (r • K) := by
      ext z
      obtain ⟨a, rfl⟩ := hsur z
      rw [hcoord]
      constructor
      · intro ha
        let b : Fin 3 → ℝ := fun i => a i / r
        have hb : b ∈ T := by
          refine ⟨fun i => div_nonneg (ha.1 i) hr.le, ?_⟩
          change (∑ i, a i / r) ≤ 1
          rw [← Finset.sum_div]
          exact (div_le_one hr).mpr ha.2
        have hba : r • b = a := by
          funext i
          change r * (a i / r) = a i
          field_simp [hr.ne'] <;> ring
        exact ⟨r • (o + F b), ⟨o + F b, (hK b).mpr hb, rfl⟩,
          (hhom b).trans (congrArg X hba)⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, hy⟩
        obtain ⟨b, hb, rfl⟩ := hz
        have he : r • b = a := hinj ((hhom b).symm.trans hy)
        rw [← he]
        refine ⟨fun i => mul_nonneg hr.le (hb.1 i), ?_⟩
        change (∑ i, r * b i) ≤ r
        rw [← Finset.mul_sum]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hb.2 hr.le
    have ht : volume (t +ᵥ (r • K)) = volume (r • K) := by
      first | exact measure_vadd _ _ _ | exact measure_vadd _ _ | simpa | exact?
    rw [heq, ht, max_eq_right (show 0 ≤ 1 - h from hr.le)]
    change volume (r • K) = ENNReal.ofReal (r ^ 3) * volume K
    rw [Measure.addHaar_smul]
    simp [Space, abs_pow, abs_of_pos hr, Real.norm_eq_abs, ENNReal.ofReal_pow, hr.le]
  · have hr' : 1 - h ≤ 0 := le_of_not_gt hr
    have hsub : K ∩ {z | z - w ∈ K} ⊆ {X 0} := by
      intro z hz
      obtain ⟨a, rfl⟩ := hsur z
      obtain ⟨ha, hs⟩ := (hcoord a).mp hz
      have he : a = 0 := by
        funext i
        have hi : a i ≤ ∑ j, a j :=
          Finset.single_le_sum (f := a) (fun j _ => ha j) (Finset.mem_univ i)
        exact le_antisymm (hi.trans (hs.trans hr')) (ha i)
      exact Set.mem_singleton_iff.mpr (congrArg X he)
    simpa [max_eq_left hr'] using
      (measure_mono_null hsub (by simp : volume ({X 0} : Set Space) = 0))
```

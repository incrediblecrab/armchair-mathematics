```lean
namespace TransportSorting

variable {X I : Type*}

noncomputable def pref [Fintype X] [LinearOrder X] (x : X) : Finset X :=
  Finset.univ.filter (fun z => z ≤ x)

noncomputable def near [Fintype X] [PseudoMetricSpace X] (A : Finset X) (r : ℝ) :
    Finset X := by
  classical
  exact Finset.univ.filter (fun y => ∃ x ∈ A, dist x y ≤ r)

theorem mem_pref [Fintype X] [LinearOrder X] {z x : X} :
    z ∈ pref x ↔ z ≤ x := by simp [pref]

theorem mem_near [Fintype X] [PseudoMetricSpace X] {A : Finset X} {r : ℝ} {y : X} :
    y ∈ near A r ↔ ∃ x ∈ A, dist x y ≤ r := by classical simp [near]

-- Harper's vertex-isoperimetric order on the cube supplies the two
-- neighborhood hypotheses, including for the square-root Hamming metric.
theorem sorted_lipschitz [Fintype X] [LinearOrder X] [PseudoMetricSpace X]
    (hinit : ∀ (x y z : X) (r : ℝ), y ∈ near (pref x) r → z ≤ y →
      z ∈ near (pref x) r)
    (hbest : ∀ (x : X) (A : Finset X) (r : ℝ), A.card = (pref x).card →
      (near (pref x) r).card ≤ (near A r).card)
    (g : X → ℝ) (hg : ∀ x y, |g x - g y| ≤ dist x y)
    (e : X ≃ X) (hs : Monotone (fun z => g (e z))) :
    ∀ x y, |g (e x) - g (e y)| ≤ dist x y := by
  classical
  have upper (x y : X) : g (e y) ≤ g (e x) + dist x y := by
    let A := (pref x).map e.toEmbedding
    have hy : y ∈ near (pref x) (dist x y) :=
      mem_near.mpr ⟨x, mem_pref.mpr le_rfl, le_rfl⟩
    have inc : pref y ⊆ near (pref x) (dist x y) :=
      fun z hz => hinit x y z _ hy (mem_pref.mp hz)
    have count := (Finset.card_le_card inc).trans (hbest x A _ (by simp [A]))
    by_contra! hbad
    have sub : near A (dist x y) ⊆ ((pref y).erase y).map e.toEmbedding := by
      intro z hz
      obtain ⟨u, hu, hd⟩ := mem_near.mp hz
      obtain ⟨v, hv, hvu⟩ := Finset.mem_map.mp hu
      change e v = u at hvu
      have hux : g u ≤ g (e x) := by
        rw [← hvu]
        exact hs (mem_pref.mp hv)
      have hzx : g z ≤ g (e x) + dist x y := by
        linarith only [(abs_le.mp (hg u z)).1, hux, hd]
      have hzy : e.symm z < y := by
        apply lt_of_not_ge
        intro H
        have K := hs H
        change g (e y) ≤ g (e (e.symm z)) at K
        rw [e.apply_symm_apply] at K
        linarith only [K, hzx, hbad]
      exact Finset.mem_map.mpr ⟨e.symm z,
        Finset.mem_erase.mpr ⟨ne_of_lt hzy, mem_pref.mpr hzy.le⟩, e.apply_symm_apply z⟩
    have K := Finset.card_le_card sub
    have hyy : y ∈ pref y := mem_pref.mpr le_rfl
    have hpos : 0 < (pref y).card := Finset.card_pos.mpr ⟨y, hyy⟩
    rw [Finset.card_map, Finset.card_erase_of_mem hyy] at K
    omega
  intro x y
  have H := upper x y
  have K := upper y x
  rw [dist_comm y x] at K
  exact abs_le.mpr ⟨by linarith only [H], by linarith only [K]⟩

-- A and C enumerate two perfect matchings. A is the demand matching;
-- C matches lower to upper ranks in the sorted order, across the median c.
theorem half_match_bound [Fintype X] [Fintype I] [PseudoMetricSpace X]
    (A C : (I ⊕ I) ≃ X) (g : X → ℝ) (e : X ≃ X) (c : ℝ)
    (hl : ∀ i, g (e (C (Sum.inl i))) ≤ c)
    (hr : ∀ i, c ≤ g (e (C (Sum.inr i))))
    (hg : ∀ x y, |g (e x) - g (e y)| ≤ dist x y) :
    (∑ i, |g (A (Sum.inl i)) - g (A (Sum.inr i))|) ≤
      ∑ i, dist (C (Sum.inl i)) (C (Sum.inr i)) := by
  classical
  have enum (D : (I ⊕ I) ≃ X) (v : X → ℝ) :
      (∑ i, (v (D (Sum.inl i)) + v (D (Sum.inr i)))) = ∑ x, v x := by
    rw [Finset.sum_add_distrib]
    simpa only [Fintype.sum_sum_type] using D.sum_comp v
  calc
    _ ≤ ∑ i, (|g (A (Sum.inl i)) - c| + |g (A (Sum.inr i)) - c|) := by
      apply Finset.sum_le_sum
      intro i _
      have H := dist_triangle (g (A (Sum.inl i))) c (g (A (Sum.inr i)))
      rw [dist_comm c (g (A (Sum.inr i)))] at H
      exact H
    _ = ∑ x, |g x - c| := enum A _
    _ = ∑ i, (|g (e (C (Sum.inl i))) - c| + |g (e (C (Sum.inr i))) - c|) :=
      (enum (C.trans e) (fun x => |g x - c|)).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_of_nonpos (sub_nonpos.mpr (hl i)), abs_of_nonneg (sub_nonneg.mpr (hr i))]
      linarith only [(abs_le.mp (hg (C (Sum.inl i)) (C (Sum.inr i)))).1]

noncomputable def signedRoot (t : ℝ) : ℝ :=
  if 0 ≤ t then Real.sqrt t / 2 else -Real.sqrt (-t) / 2

-- The majority cut has a dual potential attaining the symmetric-chain cost.
theorem signedRoot_gap {x y : ℝ} (h : x ≤ y) :
    (signedRoot y - signedRoot x)^2 ≤ (y-x)/2 := by
  by_cases hx : 0 ≤ x
  · have hy := hx.trans h
    simp only [signedRoot, if_pos hx, if_pos hy]
    nlinarith only [Real.sq_sqrt hx, Real.sq_sqrt hy, h,
      mul_nonneg (Real.sqrt_nonneg x) (sub_nonneg.mpr (Real.sqrt_le_sqrt h))]
  · have hnx : 0 ≤ -x := by linarith
    by_cases hy : 0 ≤ y
    · simp only [signedRoot, if_neg hx, if_pos hy]
      nlinarith only [Real.sq_sqrt hnx, Real.sq_sqrt hy,
        sq_nonneg (Real.sqrt y - Real.sqrt (-x))]
    · have hny : 0 ≤ -y := by linarith
      simp only [signedRoot, if_neg hx, if_neg hy]
      nlinarith only [Real.sq_sqrt hnx, Real.sq_sqrt hny, h,
        mul_nonneg (Real.sqrt_nonneg (-y))
          (sub_nonneg.mpr (Real.sqrt_le_sqrt (neg_le_neg h)))]

end TransportSorting
```

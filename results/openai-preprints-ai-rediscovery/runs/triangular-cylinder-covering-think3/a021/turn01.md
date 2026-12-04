```lean
private theorem thresholdWindow_extract {ι : Type*} [Fintype ι]
    {K : Set Space} {n : ℕ} (hn : 0 < n)
    (D : ι → Cylinder) (W : ι → Finset ℕ)
    (hW : ∀ i, W i ⊆ Finset.range n)
    (hcov : ∀ z ∈ K, ∀ t ∈ Finset.range n,
      ∃ i, t ∈ W i ∧ z ∈ (D i).carrier) :
    ∃ (m : ℕ) (c : Fin m → Cylinder), Covers K c ∧
      (n : ℝ) * totalArea c ≤ ∑ i, ((W i).card : ℝ) * area (D i).base := by
  classical
  let price (t : ℕ) : ℝ := ∑ i, if t ∈ W i then area (D i).base else 0
  have hsum : ∑ t ∈ Finset.range n, price t =
      ∑ i, ((W i).card : ℝ) * area (D i).base := by
    dsimp only [price]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    have hf : (Finset.range n).filter (fun t => t ∈ W i) = W i := by
      ext t
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun ht => ⟨hW i ht, ht⟩⟩
    calc
      _ = ∑ t ∈ (Finset.range n).filter (fun t => t ∈ W i), area (D i).base := by
        rw [Finset.sum_filter]
      _ = _ := by simp [hf, nsmul_eq_mul]
  obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image (Finset.range n) price
    ⟨0, Finset.mem_range.mpr hn⟩
  let emptyVersion (d : Cylinder) : Cylinder :=
    { d with
      base := ∅
      perpendicular := by simp
      measurable := MeasurableSet.empty
      finite_area := by simp }
  let keep (i : ι) := if t ∈ W i then D i else emptyVersion (D i)
  let e := Fintype.equivFin ι
  let c (j : Fin (Fintype.card ι)) := keep (e.symm j)
  refine ⟨_, c, ?_, ?_⟩
  · intro z hz
    obtain ⟨i, hi, hzi⟩ := hcov z hz t ht
    exact ⟨e i, by simpa [c, keep, hi] using hzi⟩
  · have hp : totalArea c = price t := by
      calc
        totalArea c = ∑ i, area (keep i).base :=
          e.symm.sum_comp (fun i => area (keep i).base)
        _ = price t := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases hi : t ∈ W i <;> simp [keep, hi, emptyVersion, area]
    calc
      (n : ℝ) * totalArea c = ∑ _k ∈ Finset.range n, price t := by
        simp [hp, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range n, price k :=
        Finset.sum_le_sum fun k hk => hmin k hk
      _ = _ := hsum

/-- Round two rail menus at complementary thresholds. A repair tile is charged
only for the union of the threshold intervals missed by its assigned rail pairs,
even when those pairs occur at different points of the body. -/
theorem thresholdWindow_repair_refutation
    {K : Set Space} (hK : IsConvexBody K) {a b d n : ℕ} (hn : 0 < n)
    (A : Fin a → Cylinder) (B : Fin b → Cylinder) (C : Fin d → Cylinder)
    (u : Fin a → ℕ) (v : Fin b → ℕ)
    (hu : ∀ i, u i ≤ n) (hv : ∀ j, v j ≤ n)
    (L : Fin d → Finset (Fin a × Fin b))
    (hgeom : ∀ z ∈ K, ∃ i j, z ∈ (A i).carrier ∧ z ∈ (B j).carrier ∧
      (n ≤ u i + v j ∨ ∃ l, (i,j) ∈ L l ∧ z ∈ (C l).carrier))
    (hprice :
      (∑ i, (u i : ℝ) * area (A i).base) +
      (∑ j, (v j : ℝ) * area (B j).base) +
      (∑ l, (((L l).biUnion fun p => Finset.Ico (u p.1) (n - v p.2)).card : ℝ) *
        area (C l).base) < (n : ℝ) * (minShadowArea K / 2)) : ¬ P := by
  classical
  let WA (i : Fin a) := Finset.range (u i)
  let WB (j : Fin b) := Finset.Ico (n - v j) n
  let WC (l : Fin d) := (L l).biUnion fun p => Finset.Ico (u p.1) (n - v p.2)
  let D : Fin a ⊕ (Fin b ⊕ Fin d) → Cylinder := Sum.elim A (Sum.elim B C)
  let W : Fin a ⊕ (Fin b ⊕ Fin d) → Finset ℕ := Sum.elim WA (Sum.elim WB WC)
  have hsub : ∀ s, W s ⊆ Finset.range n := by
    rintro (i | j | l) t ht
    · exact Finset.mem_range.mpr
        ((Finset.mem_range.mp (show t ∈ WA i from ht)).trans_le (hu i))
    · exact Finset.mem_range.mpr (Finset.mem_Ico.mp (show t ∈ WB j from ht)).2
    · obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp (show t ∈ WC l from ht)
      exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hp).2.trans_le (Nat.sub_le _ _))
  have hcov : ∀ z ∈ K, ∀ t ∈ Finset.range n,
      ∃ s, t ∈ W s ∧ z ∈ (D s).carrier := by
    intro z hz t ht
    obtain ⟨i, j, hi, hj, h⟩ := hgeom z hz
    by_cases ha : t < u i
    · exact ⟨.inl i, Finset.mem_range.mpr ha, hi⟩
    by_cases hb : n - v j ≤ t
    · exact ⟨.inr (.inl j), Finset.mem_Ico.mpr ⟨hb, Finset.mem_range.mp ht⟩, hj⟩
    rcases h with h | ⟨l, hl, hzl⟩
    · omega
    · exact ⟨.inr (.inr l), Finset.mem_biUnion.mpr
        ⟨(i,j), hl, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩, hzl⟩
  have hcard (j : Fin b) : (WB j).card = v j := by
    dsimp only [WB]
    rw [Nat.card_Ico]
    have := hv j
    omega
  obtain ⟨m, c, hc, hcost⟩ := thresholdWindow_extract hn D W hsub hcov
  have hstrict : (∑ s, ((W s).card : ℝ) * area (D s).base) <
      (n : ℝ) * (minShadowArea K / 2) := by
    simpa [Fintype.sum_sum_type, W, D, WA, hcard, WC, add_assoc] using hprice
  intro hP
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left (hP K hK m c hc)
    (Nat.cast_nonneg n : (0 : ℝ) ≤ n)).trans hcost)) hstrict
```

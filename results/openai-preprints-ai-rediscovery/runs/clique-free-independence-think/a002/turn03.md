```lean
open scoped BigOperators in
set_option maxHeartbeats 2000000 in
/-- Transfer a hereditary partition bound on the covered neighbors `H` to the
uniform independent set of the entire graph. The exceptional neighbors `L`
cost only the sum of their individual occupancies, not `2 ^ L.card`. -/
theorem exceptional_neighbors_occupancy_moment
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V) (H L : Finset V)
    (hcover : ∀ v, G.Adj x v → v ∈ H ∨ v ∈ L) (z : ℝ) :
    let F := fun U : Finset V => U.powerset.filter
      (fun s => ∀ a ∈ s, ∀ b ∈ s, ¬ G.Adj a b)
    let S := F Finset.univ
    let C := fun v : V => S.filter (fun s => v ∈ s)
    (∀ U ⊆ H, (∑ t ∈ F U, z ^ t.card) ^ 2 ≤ ((F U).card : ℝ)) →
      (∑ s ∈ S, z ^ (s ∩ H).card) ^ 2 ≤
        (S.card : ℝ) * (2 * ((C x).card : ℝ) + ∑ v ∈ L, ((C v).card : ℝ)) := by
  classical
  intro F S C hlocal
  have memF {U s : Finset V} :
      s ∈ F U ↔ s ⊆ U ∧ ∀ a ∈ s, ∀ b ∈ s, ¬ G.Adj a b := by
    simp only [F, Finset.mem_filter, Finset.mem_powerset]
  let O := F (Finset.univ \ H)
  let E := fun J : Finset V => S.filter (fun s => s \ H = J)
  let g := fun J : Finset V => ∑ s ∈ E J, z ^ (s ∩ H).card
  have fiber (J : Finset V) (hJ : J ∈ O) : (g J) ^ 2 ≤ ((E J).card : ℝ) := by
    let U := H.filter (fun v => ∀ j ∈ J, ¬ G.Adj v j)
    have jh {v : V} (hv : v ∈ J) : v ∉ H :=
      (Finset.mem_sdiff.mp ((memF.mp hJ).1 hv)).2
    have th {T : Finset V} (ht : T ∈ F U) {v : V} (hv : v ∈ T) : v ∈ H :=
      (Finset.mem_filter.mp ((memF.mp ht).1 hv)).1
    have inter (T : Finset V) (ht : T ∈ F U) : (T ∪ J) ∩ H = T := by
      ext v
      have h₁ : v ∈ T → v ∈ H := fun hv => th ht hv
      have h₂ : v ∈ J → v ∉ H := fun hv => jh hv
      simp only [Finset.mem_inter, Finset.mem_union]
      tauto
    have image_eq : E J = (F U).image (fun T => T ∪ J) := by
      ext s
      simp only [E, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hs, he⟩
        have js : J ⊆ s := by
          rw [← he]
          exact fun _ h => (Finset.mem_sdiff.mp h).1
        refine ⟨s ∩ H, memF.mpr ⟨?_, ?_⟩, ?_⟩
        · intro v hv
          obtain ⟨hvs, hvh⟩ := Finset.mem_inter.mp hv
          exact Finset.mem_filter.mpr
            ⟨hvh, fun j hj => (memF.mp hs).2 v hvs j (js hj)⟩
        · intro a ha b hb
          exact (memF.mp hs).2 a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1
        · rw [← he]
          ext v
          simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
          tauto
      · rintro ⟨T, ht, rfl⟩
        constructor
        · apply memF.mpr
          refine ⟨Finset.subset_univ _, ?_⟩
          intro a ha b hb
          rcases Finset.mem_union.mp ha with ha | ha <;>
            rcases Finset.mem_union.mp hb with hb | hb
          · exact (memF.mp ht).2 a ha b hb
          · exact (Finset.mem_filter.mp ((memF.mp ht).1 ha)).2 b hb
          · exact fun e => (Finset.mem_filter.mp ((memF.mp ht).1 hb)).2 a ha e.symm
          · exact (memF.mp hJ).2 a ha b hb
        · ext v
          have h₁ : v ∈ T → v ∈ H := fun hv => th ht hv
          have h₂ : v ∈ J → v ∉ H := fun hv => jh hv
          simp only [Finset.mem_sdiff, Finset.mem_union]
          tauto
    have sums (f : Finset V → ℝ) :
        ∑ s ∈ E J, f s = ∑ T ∈ F U, f (T ∪ J) := by
      rw [image_eq, Finset.sum_image]
      intro T ht R hr he
      simpa only [inter T ht, inter R hr] using congrArg (fun s : Finset V => s ∩ H) he
    have cards : ((E J).card : ℝ) = ((F U).card : ℝ) := by
      simpa using sums (fun _ => (1 : ℝ))
    have weights : g J = ∑ T ∈ F U, z ^ T.card := by
      change (∑ s ∈ E J, z ^ (s ∩ H).card) = _
      rw [sums]
      exact Finset.sum_congr rfl (fun T ht => by rw [inter T ht])
    rw [weights, cards]
    exact hlocal U (Finset.filter_subset _ _)
  have grouped (f : Finset V → ℝ) :
      ∑ J ∈ O, ∑ s ∈ E J, f s = ∑ s ∈ S, f s := by
    simp only [E, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s hs
    have hm : s \ H ∈ O := memF.mpr
      ⟨fun v hv => Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, (Finset.mem_sdiff.mp hv).2⟩,
       fun a ha b hb => (memF.mp hs).2 a (Finset.mem_sdiff.mp ha).1 b (Finset.mem_sdiff.mp hb).1⟩
    simp [hm]
  have total : ∑ J ∈ O, ((E J).card : ℝ) = (S.card : ℝ) := by
    simpa using grouped (fun _ => (1 : ℝ))
  have os : O ⊆ S := fun _ hs => memF.mpr ⟨Finset.subset_univ _, (memF.mp hs).2⟩
  let Q := O.filter (fun s => x ∉ s ∧ ∀ v ∈ L, v ∉ s)
  have ins (s : Finset V) (hs : s ∈ Q) : insert x s ∈ C x := by
    obtain ⟨ho, _, hl⟩ := Finset.mem_filter.mp hs
    have nonadj {w : V} (hw : w ∈ s) : ¬ G.Adj x w := by
      intro e
      rcases hcover w e with h | h
      · exact (Finset.mem_sdiff.mp ((memF.mp ho).1 hw)).2 h
      · exact hl w h hw
    apply Finset.mem_filter.mpr
    refine ⟨memF.mpr ⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self _ _⟩
    intro a ha b hb
    rcases Finset.mem_insert.mp ha with rfl | ha <;>
      rcases Finset.mem_insert.mp hb with rfl | hb
    · exact fun e => e.ne rfl
    · exact nonadj hb
    · exact fun e => nonadj ha e.symm
    · exact (memF.mp ho).2 a ha b hb
  have qc : Q.card ≤ (C x).card := calc
    _ = (Q.image (fun s => insert x s)).card := by
      symm
      apply Finset.card_image_of_injOn
      intro s hs t ht he
      have hxs : x ∉ s := (Finset.mem_filter.mp hs).2.1
      have hxt : x ∉ t := (Finset.mem_filter.mp ht).2.1
      simpa [hxs, hxt] using congrArg (fun u : Finset V => u.erase x) he
    _ ≤ _ := Finset.card_le_card (by
      intro t ht
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
      exact ins s hs)
  have cover : O ⊆ (Q ∪ C x) ∪ L.biUnion C := by
    intro s hs
    by_cases hx : x ∈ s
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inr (Finset.mem_filter.mpr ⟨os hs, hx⟩))))
    by_cases hl : ∃ v ∈ L, v ∈ s
    · obtain ⟨v, hv, hvs⟩ := hl
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
        ⟨v, hv, Finset.mem_filter.mpr ⟨os hs, hvs⟩⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inl (Finset.mem_filter.mpr ⟨hs, hx, fun v hv hvs => hl ⟨v, hv, hvs⟩⟩))))
  have oc : O.card ≤ 2 * (C x).card + ∑ v ∈ L, (C v).card := by
    have h₁ := Finset.card_le_card cover
    have h₂ := Finset.card_union_le (Q ∪ C x) (L.biUnion C)
    have h₃ := Finset.card_union_le Q (C x)
    have h₄ : (L.biUnion C).card ≤ ∑ v ∈ L, (C v).card := by
      apply Finset.card_biUnion_le
    omega
  calc
    _ = (∑ J ∈ O, g J) ^ 2 := by
      rw [show ∑ J ∈ O, g J = ∑ s ∈ S, z ^ (s ∩ H).card from
        grouped (fun s => z ^ (s ∩ H).card)]
    _ ≤ (O.card : ℝ) * ∑ J ∈ O, (g J) ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq O (fun _ => (1 : ℝ)) g
    _ ≤ (O.card : ℝ) * ∑ J ∈ O, ((E J).card : ℝ) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fiber) (by positivity)
    _ = (S.card : ℝ) * O.card := by rw [total, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast oc) (by positivity)
```

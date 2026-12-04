```lean
/-- A lower bound on simultaneous survival in an independent block `B`.
For an exposed triangle-free link, take `A` to be the link minus a center
and `B` its neighbors. Marks disjoint from `B` can accept the center; those
in `good` can alternatively accept any subset of at least `t` live neighbors.
The cost of reconstructing a mark is at most `4^s`, independent of `B.card`. -/
theorem independent_block_joint_survival {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hBA : B ⊆ A) (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (k s t : ℕ) :
    let Ω := A.powerset.filter (fun K => ∀ x ∈ K, ∀ y ∈ K, ¬ G.Adj x y)
    let live := fun J : Finset V => B.filter (fun x => ∀ y ∈ J, ¬ G.Adj x y)
    let small := Ω.filter (fun K => K.card ≤ k ∧ (K ∩ B).card ≤ s)
    let base := Ω.filter (fun J => J.card ≤ k ∧ Disjoint J B)
    let good := base.filter (fun J => t ≤ (live J).card)
    small.card ≤ (Ω.filter (fun K => s < (K ∩ B).card)).card +
      2 ^ t * base.card + 2 ^ (2 * s) * good.card := by
  classical
  let Ω := A.powerset.filter (fun K => ∀ x ∈ K, ∀ y ∈ K, ¬ G.Adj x y)
  let live := fun J : Finset V => B.filter (fun x => ∀ y ∈ J, ¬ G.Adj x y)
  let small := Ω.filter (fun K => K.card ≤ k ∧ (K ∩ B).card ≤ s)
  let big := Ω.filter (fun K => s < (K ∩ B).card)
  let base := Ω.filter (fun J => J.card ≤ k ∧ Disjoint J B)
  let good := base.filter (fun J => t ≤ (live J).card)
  change small.card ≤ big.card + 2 ^ t * base.card + 2 ^ (2 * s) * good.card
  have memΩ {K : Finset V} :
      K ∈ Ω ↔ K ⊆ A ∧ ∀ x ∈ K, ∀ y ∈ K, ¬ G.Adj x y := by
    simp only [Ω, Finset.mem_filter, Finset.mem_powerset]
  have memLive {J : Finset V} {x : V} :
      x ∈ live J ↔ x ∈ B ∧ ∀ y ∈ J, ¬ G.Adj x y := by
    simp only [live, Finset.mem_filter]
  have outSub (K : Finset V) : K \ B ⊆ K := fun _ h => (Finset.mem_sdiff.mp h).1
  have traceSub {K : Finset V} (hk : K ∈ Ω) : K ∩ B ⊆ live (K \ B) := by
    intro x hx
    obtain ⟨hxK, hxB⟩ := Finset.mem_inter.mp hx
    exact memLive.mpr ⟨hxB, fun y hy => (memΩ.mp hk).2 x hxK y (outSub K hy)⟩
  let flip := fun K : Finset V => (K \ B) ∪ (live (K \ B) \ K)
  have outside (K : Finset V) : flip K \ B = K \ B := by
    ext x
    simp only [flip, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨ha | ha, hb⟩
      · exact ha
      · exact (hb (memLive.mp ha.1).1).elim
    · intro h
      exact ⟨Or.inl h, h.2⟩
  have flipAt (K : Finset V) (x : V) (hx : x ∈ B) :
      x ∈ flip K ↔ x ∈ live (K \ B) ∧ x ∉ K := by
    simp [flip, hx]
  have invol {K : Finset V} (hk : K ∈ Ω) : flip (flip K) = K := by
    ext x
    by_cases hx : x ∈ B
    · rw [flipAt (flip K) x hx, outside K, flipAt K x hx]
      by_cases h : x ∈ K
      · have hl := traceSub hk (Finset.mem_inter.mpr ⟨h, hx⟩)
        simp [h, hl]
      · simp [h]
    · have eqv (J : Finset V) : x ∈ flip J ↔ x ∈ J := by
        have h : x ∉ live (J \ B) := fun hh => hx (memLive.mp hh).1
        simp [flip, hx, h]
      exact (eqv (flip K)).trans (eqv K)
  have flipMem {K : Finset V} (hk : K ∈ Ω) : flip K ∈ Ω := by
    obtain ⟨ha, hi⟩ := memΩ.mp hk
    apply memΩ.mpr
    constructor
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact ha (outSub K hx)
      · exact hBA (memLive.mp (Finset.mem_sdiff.mp hx).1).1
    · intro x hx y hy
      rcases Finset.mem_union.mp hx with hx | hx <;>
        rcases Finset.mem_union.mp hy with hy | hy
      · exact hi x (outSub K hx) y (outSub K hy)
      · exact fun h => (memLive.mp (Finset.mem_sdiff.mp hy).1).2 x hx (G.symm h)
      · exact (memLive.mp (Finset.mem_sdiff.mp hx).1).2 y hy
      · exact hB x (memLive.mp (Finset.mem_sdiff.mp hx).1).1
          y (memLive.mp (Finset.mem_sdiff.mp hy).1).1
  let wide := small.filter (fun K => 2 * s < (live (K \ B)).card)
  have wideBound : wide.card ≤ big.card := by
    apply Finset.card_le_card_of_injOn flip
    · intro K hK
      obtain ⟨hs, hw⟩ := Finset.mem_filter.mp hK
      obtain ⟨hk, _, htrace⟩ := Finset.mem_filter.mp hs
      have hcov : live (K \ B) ⊆ (flip K ∩ B) ∪ (K ∩ B) := by
        intro x hx
        have hb := (memLive.mp hx).1
        by_cases h : x ∈ K
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨h, hb⟩))
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr
            ⟨(flipAt K x hb).mpr ⟨hx, h⟩, hb⟩))
      have hc := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
      exact Finset.mem_filter.mpr ⟨flipMem hk, by omega⟩
    · intro K hK J hJ he
      have hk : K ∈ Ω := (Finset.mem_filter.mp (Finset.mem_filter.mp hK).1).1
      have hj : J ∈ Ω := (Finset.mem_filter.mp (Finset.mem_filter.mp hJ).1).1
      exact (invol hk).symm.trans ((congrArg flip he).trans (invol hj))
  let box := fun J : Finset V => (live J).powerset.image (fun L => J ∪ L)
  let packs := fun (U : Finset (Finset V)) (d : ℕ) =>
    (U.filter (fun J => (live J).card ≤ d)).biUnion box
  have packBound (U : Finset (Finset V)) (d : ℕ) :
      (packs U d).card ≤ 2 ^ d * U.card := by
    let U' := U.filter (fun J => (live J).card ≤ d)
    change (U'.biUnion box).card ≤ _
    calc
      _ ≤ ∑ J ∈ U', (box J).card := by apply Finset.card_biUnion_le
      _ ≤ ∑ _J ∈ U', 2 ^ d := by
        apply Finset.sum_le_sum
        intro J hJ
        have hd : (live J).card ≤ d := (Finset.mem_filter.mp hJ).2
        calc
          (box J).card ≤ (live J).powerset.card := by apply Finset.card_image_le
          _ = 2 ^ (live J).card := Finset.card_powerset _
          _ ≤ 2 ^ d := by gcongr
      _ = 2 ^ d * U'.card := by simp [Nat.mul_comm]
      _ ≤ 2 ^ d * U.card := Nat.mul_le_mul_left _ (Finset.card_filter_le _ _)
  have cover : small ⊆ (wide ∪ packs base t) ∪ packs good (2 * s) := by
    intro K hK
    obtain ⟨hk, hsize, _⟩ := Finset.mem_filter.mp hK
    let J := K \ B
    have hj : J ∈ base := by
      apply Finset.mem_filter.mpr
      refine ⟨memΩ.mpr ⟨fun _ h => (memΩ.mp hk).1 (outSub K h),
        fun x hx y hy => (memΩ.mp hk).2 x (outSub K hx) y (outSub K hy)⟩,
        (Finset.card_le_card (outSub K)).trans hsize, ?_⟩
      exact Finset.disjoint_left.mpr (fun _ hx => (Finset.mem_sdiff.mp hx).2)
    have hbox : K ∈ box J := by
      apply Finset.mem_image.mpr
      refine ⟨K ∩ B, Finset.mem_powerset.mpr (traceSub hk), ?_⟩
      ext x
      by_cases hx : x ∈ B <;> simp [J, hx]
    by_cases hw : 2 * s < (live J).card
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inl (Finset.mem_filter.mpr ⟨hK, hw⟩))))
    · by_cases ht : t ≤ (live J).card
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
          ⟨J, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hj, ht⟩, by omega⟩, hbox⟩))
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
          (Finset.mem_biUnion.mpr ⟨J, Finset.mem_filter.mpr ⟨hj, by omega⟩, hbox⟩))))
  calc
    small.card ≤ _ := Finset.card_le_card cover
    _ ≤ (wide ∪ packs base t).card + (packs good (2 * s)).card := Finset.card_union_le _ _
    _ ≤ (wide.card + (packs base t).card) + (packs good (2 * s)).card :=
      Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add wideBound (packBound base t)) (packBound good _)
```

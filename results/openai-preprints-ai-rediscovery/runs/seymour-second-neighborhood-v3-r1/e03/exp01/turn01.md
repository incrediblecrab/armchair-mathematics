```lean
namespace InversePruning

variable {V : Type} [Fintype V]

noncomputable def gap (r : V → V → Prop) (w : V → ℚ) (v : V) : ℚ :=
  (firstNeighbors r v).sum w - (secondNeighbors r v).sum w

def Obstruct (r : V → V → Prop) : Prop :=
  ∃ w : V → ℚ, (∀ v, 0 < w v) ∧ ∀ v, 0 < gap r w v

noncomputable def edges (r : V → V → Prop) : Finset (V × V) := by
  classical
  exact Finset.univ.filter fun p => r p.1 p.2

def ArcMin (r : V → V → Prop) : Prop :=
  ∀ s : V → V → Prop, IsOriented s → (edges s).card < (edges r).card → ¬ Obstruct s

def prune (r : V → V → Prop) (v : V) (U : Finset V) (a b : V) : Prop :=
  r a b ∧ (a = v → b ∈ U)

noncomputable def cover (r : V → V → Prop) (U : Finset V) : Finset V := by
  classical
  exact U ∪ U.biUnion (firstNeighbors r)

private theorem memF {r : V → V → Prop} {a b : V} :
    b ∈ firstNeighbors r a ↔ r a b := by classical simp [firstNeighbors]

private theorem memS {r : V → V → Prop} {a b : V} :
    b ∈ secondNeighbors r a ↔ b ≠ a ∧ ¬ r a b ∧ ∃ c, r a c ∧ r c b := by
  classical simp [secondNeighbors]

theorem prune_oriented {r : V → V → Prop} (h : IsOriented r) (v : V) (U : Finset V) :
    IsOriented (prune r v U) :=
  ⟨fun a ha => h.loopless a ha.1, fun {_ _} hab hba => h.asymmetric hab.1 hba.1⟩

theorem prune_lt {r : V → V → Prop} {v : V} {U : Finset V}
    (hu : U ⊆ firstNeighbors r v) (hne : U ≠ firstNeighbors r v) :
    (edges (prune r v U)).card < (edges r).card := by
  classical
  apply Finset.card_lt_card
  apply lt_of_le_of_ne
  · intro p hp
    simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp.1
  · intro he
    apply hne
    apply le_antisymm hu
    intro b hb
    have hh : (v,b) ∈ edges r := by simpa [edges] using memF.mp hb
    rw [← he] at hh
    simpa [edges, prune, memF.mp hb] using hh

theorem prune_first {r : V → V → Prop} {v : V} {U : Finset V}
    (hu : U ⊆ firstNeighbors r v) : firstNeighbors (prune r v U) v = U := by
  ext b
  rw [memF]
  exact ⟨fun h => h.2 rfl, fun hb => ⟨memF.mp (hu hb), fun _ => hb⟩⟩

theorem prune_cover {r : V → V → Prop} (hr : IsOriented r) {v : V} {U : Finset V}
    (hu : U ⊆ firstNeighbors r v) :
    cover r U = U ∪ secondNeighbors (prune r v U) v := by
  classical
  ext b
  simp only [cover, Finset.mem_union, Finset.mem_biUnion, memF, memS]
  constructor
  · rintro (hb | ⟨a, ha, hab⟩)
    · exact Or.inl hb
    · by_cases hb : b ∈ U
      · exact Or.inl hb
      · have hva := memF.mp (hu ha)
        refine Or.inr ⟨?_, fun hp => hb (hp.2 rfl), a, ⟨hva, fun _ => ha⟩, hab, ?_⟩
        · rintro rfl
          exact hr.asymmetric hva hab
        · rintro rfl
          exact (hr.loopless _ hva).elim
  · rintro (hb | ⟨_, _, a, hva, hab⟩)
    · exact Or.inl hb
    · exact Or.inr ⟨a, hva.2 rfl, hab.1⟩

theorem prune_gap {r : V → V → Prop} (hr : IsOriented r) {v : V} {U : Finset V}
    (hu : U ⊆ firstNeighbors r v) (w : V → ℚ) :
    gap (prune r v U) w v = 2 * U.sum w - (cover r U).sum w := by
  classical
  have hd : Disjoint U (secondNeighbors (prune r v U) v) := by
    refine Finset.disjoint_left.mpr fun b hb hs => (memS.mp hs).2.1 ?_
    exact ⟨memF.mp (hu hb), fun _ => hb⟩
  rw [gap, prune_first hu, prune_cover hr hu, Finset.sum_union hd]
  ring

theorem prune_other {r : V → V → Prop} {v a : V} (ha : a ≠ v) (U : Finset V)
    {w : V → ℚ} (hw : ∀ b, 0 ≤ w b) :
    gap r w a ≤ gap (prune r v U) w a := by
  classical
  have hf : firstNeighbors (prune r v U) a = firstNeighbors r a := by
    ext b
    simp [memF, prune, ha]
  have hs : secondNeighbors (prune r v U) a ⊆ secondNeighbors r a := by
    intro b hb
    obtain ⟨hne, hn, c, hac, hcb⟩ := memS.mp hb
    exact memS.mpr ⟨hne, fun hab => hn ⟨hab, fun he => (ha he).elim⟩, c, hac.1, hcb.1⟩
  unfold gap
  rw [hf]
  exact sub_le_sub_left (Finset.sum_le_sum_of_subset_of_nonneg hs (fun b _ _ => hw b)) _

theorem gap_comb (r : V → V → Prop) (p q : ℚ) (x y : V → ℚ) (v : V) :
    gap r (fun i => p * x i + q * y i) v = p * gap r x v + q * gap r y v := by
  simp only [gap, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem cone_cut {r : V → V → Prop} (hr : IsOriented r) (ho : Obstruct r) (hm : ArcMin r)
    {z : V → ℚ} (hz : ∀ i, 0 ≤ z i) (hg : ∀ i, 0 ≤ gap r z i)
    {v : V} {U : Finset V} (hu : U ⊆ firstNeighbors r v) (hne : U ≠ firstNeighbors r v) :
    2 * U.sum z ≤ (cover r U).sum z := by
  classical
  by_contra! h
  obtain ⟨w, hw, hgw⟩ := ho
  let s := prune r v U
  have hp : 0 < gap s z v := by
    change 0 < gap (prune r v U) z v
    rw [prune_gap hr hu]
    linarith
  let q := |gap s w v| + 1
  have hq : 0 ≤ q := by dsimp [q]; positivity
  let x := fun i => gap s z v * w i + q * z i
  have hx (i : V) : 0 < x i :=
    add_pos_of_pos_of_nonneg (mul_pos hp (hw i)) (mul_nonneg hq (hz i))
  apply hm s (prune_oriented hr v U) (prune_lt hu hne)
  refine ⟨x, hx, fun i => ?_⟩
  by_cases he : i = v
  · subst i
    dsimp only [x]
    rw [gap_comb, mul_comm q, ← mul_add]
    apply mul_pos hp
    dsimp only [q]
    linarith [neg_abs_le (gap s w v)]
  · apply lt_of_lt_of_le _ (prune_other he U fun b => (hx b).le)
    dsimp only [x]
    rw [gap_comb]
    exact add_pos_of_pos_of_nonneg (mul_pos hp (hgw i)) (mul_nonneg hq (hg i))

end InversePruning
```

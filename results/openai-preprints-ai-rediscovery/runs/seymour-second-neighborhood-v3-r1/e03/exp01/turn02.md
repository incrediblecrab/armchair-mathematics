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

private theorem memE {r : V → V → Prop} {p : V × V} :
    p ∈ edges r ↔ r p.1 p.2 := by
  classical
  exact ⟨fun h => (Finset.mem_filter.mp h).2,
    fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩

theorem prune_oriented {r : V → V → Prop} (h : IsOriented r) (v : V) (U : Finset V) :
    IsOriented (prune r v U) :=
  ⟨fun a ha => h.loopless a ha.1, fun {_ _} hab hba => h.asymmetric hab.1 hba.1⟩

theorem prune_lt {r : V → V → Prop} {v : V} {U : Finset V}
    (hu : U ⊆ firstNeighbors r v) (hne : U ≠ firstNeighbors r v) :
    (edges (prune r v U)).card < (edges r).card := by
  classical
  apply Finset.card_lt_card
  apply lt_of_le_of_ne
  · exact fun p hp => memE.mpr (memE.mp hp).1
  · intro he
    apply hne
    apply le_antisymm hu
    intro b hb
    have hh : (v,b) ∈ edges r := memE.mpr (memF.mp hb)
    rw [← he] at hh
    exact (memE.mp hh).2 rfl

theorem prune_first {r : V → V → Prop} {v : V} {U : Finset V}
    (hu : U ⊆ firstNeighbors r v) : firstNeighbors (prune r v U) v = U := by
  ext b
  rw [memF]
  exact ⟨fun h => h.2 rfl, fun hb => ⟨memF.mp (hu hb), fun _ => hb⟩⟩

theorem prune_cover [DecidableEq V] {r : V → V → Prop} (hr : IsOriented r)
    {v : V} {U : Finset V} (hu : U ⊆ firstNeighbors r v) :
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

theorem full_gap {r : V → V → Prop} (hr : IsOriented r) (z : V → ℚ) (v : V) :
    gap r z v = 2 * (firstNeighbors r v).sum z - (cover r (firstNeighbors r v)).sum z := by
  have he : prune r v (firstNeighbors r v) = r := by
    funext a b
    apply propext
    refine ⟨fun h => h.1, fun hab => ⟨hab, ?_⟩⟩
    rintro rfl
    exact memF.mpr hab
  simpa only [he] using prune_gap hr (v := v) (U := firstNeighbors r v) (fun _ ha => ha) z

theorem cover_mono (r : V → V → Prop) {s t : Finset V} (hst : s ⊆ t) :
    cover r s ⊆ cover r t := by
  classical
  intro b hb
  simp only [cover, Finset.mem_union, Finset.mem_biUnion] at hb ⊢
  rcases hb with hb | ⟨a, ha, hab⟩
  · exact Or.inl (hst hb)
  · exact Or.inr ⟨a, hst ha, hab⟩

theorem omission [DecidableEq V] {r : V → V → Prop}
    (hr : IsOriented r) (ho : Obstruct r) (hm : ArcMin r)
    {z : V → ℚ} (hz : ∀ i, 0 ≤ z i) (hg : ∀ i, 0 ≤ gap r z i)
    {v u : V} (harc : r v u) :
    gap r z v + (cover r (firstNeighbors r v) \
      cover r ((firstNeighbors r v).erase u)).sum z ≤ 2 * z u := by
  let F := firstNeighbors r v
  have hu : u ∈ F := memF.mpr harc
  have he : F.erase u ≠ F := by
    intro he
    have h' : u ∈ F.erase u := he.symm ▸ hu
    simpa using h'
  have hc := cone_cut hr ho hm hz hg (v := v) (Finset.erase_subset u F) he
  have hs : (F.erase u).sum z + z u = F.sum z := Finset.sum_erase_add F z hu
  have hd : (cover r F \ cover r (F.erase u)).sum z + (cover r (F.erase u)).sum z =
      (cover r F).sum z := Finset.sum_sdiff (cover_mono r (Finset.erase_subset u F))
  have hf : gap r z v = 2 * F.sum z - (cover r F).sum z := full_gap hr z v
  change gap r z v + (cover r F \ cover r (F.erase u)).sum z ≤ 2 * z u
  linarith

noncomputable def mat (r : V → V → Prop) : Matrix V V ℚ := by
  classical
  exact fun i j => (if j ∈ firstNeighbors r i then 1 else 0) -
    (if j ∈ secondNeighbors r i then 1 else 0)

theorem mat_gap (r : V → V → Prop) (z : V → ℚ) (v : V) :
    (mat r).mulVec z v = gap r z v := by
  classical
  have hf (s : Finset V) : Finset.univ.filter (fun j => j ∈ s) = s := by ext; simp
  simp only [Matrix.mulVec, dotProduct, mat, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, ← Finset.sum_filter, hf, gap]

def rev (r : V → V → Prop) (i j : V) : Prop := r j i

theorem rev_mat (r : V → V → Prop) : mat (rev r) = (mat r).transpose := by
  classical
  ext a b
  have hs : b ∈ secondNeighbors (rev r) a ↔ a ∈ secondNeighbors r b := by
    rw [memS, memS]
    constructor <;> rintro ⟨hne, hn, c, h₁, h₂⟩ <;> exact ⟨hne.symm, hn, c, h₂, h₁⟩
  simp only [mat, Matrix.transpose_apply, memF, rev, hs]

theorem rev_arcMin {r : V → V → Prop} (hm : ArcMin r) : ArcMin (rev r) := by
  have hc : (edges (rev r)).card = (edges r).card := by
    apply Finset.card_bij (fun p _ => p.swap)
    · exact fun _ hp => memE.mpr (memE.mp hp)
    · exact fun _ _ _ _ he => congrArg Prod.swap he
    · exact fun p hp => ⟨p.swap, memE.mpr (memE.mp hp), rfl⟩
  intro s hs hlt
  exact hm s hs (hlt.trans_eq hc)

theorem right_obstruct [DecidableEq V] {r : V → V → Prop} {B : Matrix V V ℚ}
    (hB : ∀ i j, 0 ≤ B i j) (hMB : mat r * B = 1) : Obstruct r := by
  classical
  let e : V → ℚ := fun _ => 1
  let f : V → ℚ := fun i => |gap r e i| + 1
  have hf (i : V) : 0 ≤ f i := by dsimp [f]; positivity
  have he : (mat r).mulVec (B.mulVec f) = f := by
    rw [Matrix.mulVec_mulVec, hMB, Matrix.one_mulVec]
  refine ⟨B.mulVec f + e, fun i => ?_, fun i => ?_⟩
  · have hn : 0 ≤ B.mulVec f i :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hB i j) (hf j)
    change 0 < B.mulVec f i + 1
    linarith
  · rw [← mat_gap, Matrix.mulVec_add, he]
    change 0 < |gap r e i| + 1 + (mat r).mulVec e i
    rw [mat_gap]
    linarith [neg_abs_le (gap r e i)]

theorem column_gap [DecidableEq V] {r : V → V → Prop} {B : Matrix V V ℚ}
    (hMB : mat r * B = 1) (v j : V) :
    gap r (fun i => B i j) v = if v = j then 1 else 0 := by
  rw [← mat_gap]
  change (mat r * B) v j = _
  rw [hMB, Matrix.one_apply]

def Cuts (r : V → V → Prop) (B : Matrix V V ℚ) : Prop :=
  ∀ (v j : V) (U : Finset V), U ⊆ firstNeighbors r v → U ≠ firstNeighbors r v →
    2 * U.sum (fun i => B i j) ≤ (cover r U).sum (fun i => B i j)

theorem column_cuts [DecidableEq V] {r : V → V → Prop} (hr : IsOriented r) (hm : ArcMin r)
    {B : Matrix V V ℚ} (hB : ∀ i j, 0 ≤ B i j) (hMB : mat r * B = 1) : Cuts r B := by
  intro v j U hu hn
  apply cone_cut hr (right_obstruct hB hMB) hm (fun i => hB i j) _ hu hn
  intro i
  rw [column_gap hMB]
  split <;> norm_num

theorem two_sided_cuts [DecidableEq V] {r : V → V → Prop} (hr : IsOriented r) (hm : ArcMin r)
    {B : Matrix V V ℚ} (hB : ∀ i j, 0 ≤ B i j)
    (hMB : mat r * B = 1) (hBM : B * mat r = 1) :
    Cuts r B ∧ Cuts (rev r) B.transpose := by
  refine ⟨column_cuts hr hm hB hMB, column_cuts ?_ (rev_arcMin hm) (fun i j => hB j i) ?_⟩
  · exact ⟨hr.loopless, fun {_ _} hij => hr.asymmetric hij⟩
  · rw [rev_mat, ← Matrix.transpose_mul, hBM, Matrix.transpose_one]

theorem arc_half [DecidableEq V] {r : V → V → Prop} (hr : IsOriented r) (hm : ArcMin r)
    {B : Matrix V V ℚ} (hB : ∀ i j, 0 ≤ B i j) (hMB : mat r * B = 1)
    {v u : V} (hvu : r v u) : (1 : ℚ) / 2 ≤ B u v := by
  have hg (i : V) : 0 ≤ gap r (fun a => B a v) i := by
    rw [column_gap hMB]
    split <;> norm_num
  have h := omission hr (right_obstruct hB hMB) hm (fun a => hB a v) hg hvu
  rw [column_gap hMB, if_pos rfl] at h
  have hn (s : Finset V) : 0 ≤ s.sum (fun a => B a v) :=
    Finset.sum_nonneg fun a _ => hB a v
  linarith [hn (cover r (firstNeighbors r v) \ cover r ((firstNeighbors r v).erase u))]

end InversePruning
```

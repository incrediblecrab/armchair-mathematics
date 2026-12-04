```lean
namespace NineLayerBarrier

abbrev X := Fin 22

-- The layers have sizes 9, 8, 5. Each vertex of the first layer
-- misses one vertex of the middle layer; the reverse arc is present.
def slot (a : ℕ) : ℕ := if a = 8 then 3 else a

def edge (a b : X) : Bool :=
  if a.val < 9 then
    if b.val < 9 then
      let k := (b.val + 9 - a.val) % 9
      decide (0 < k ∧ k ≤ 4)
    else decide (b.val < 17 ∧ b.val - 9 ≠ slot a.val)
  else if a.val < 17 then
    if b.val < 9 then decide (slot b.val = a.val - 9)
    else if b.val < 17 then
      let k := (b.val + 8 - a.val) % 8
      decide (0 < k ∧ k ≤ 3)
    else true
  else decide (b.val < 9)

def arc (a b : X) : Prop := edge a b = true

instance (a b : X) : Decidable (arc a b) :=
  inferInstanceAs (Decidable (edge a b = true))

def F (v : X) : Finset X := Finset.univ.filter (arc v)

def T (v : X) : Finset X :=
  Finset.univ.filter fun b => b ≠ v ∧ ¬ arc v b ∧ ∃ a, arc v a ∧ arc a b

private def vx (n : ℕ) : X := ⟨n % 22, Nat.mod_lt _ (by decide)⟩
private def mate (a : ℕ) : ℕ := (a + 4) % 9
private def below (x j : ℕ) : ℕ := if x < j then 1 else 0

-- With h omitted, assign every remaining child a distinct second neighbor.
-- In the middle layer, five unreserved children use the five last-layer
-- targets in order. The other assignments avoid the one duplicated slot.
private def label (v h a : X) : X :=
  if 17 ≤ v.val then
    vx (9 + (a.val - below h.val a.val + 2) % 8)
  else
    let m := slot v.val
    let k := if slot (mate h.val) = m then mate v.val else h.val
    let reserved := if h.val < 9 then slot (mate k) else h.val - 9
    let p := if (m + 7) % 8 = reserved then (m + 6) % 8 else (m + 7) % 8
    if a.val < 9 then
      vx (if h.val < 9 ∧ a.val = k then mate h.val else mate a.val)
    else
      let j := a.val - 9
      if h.val < 9 ∧ j = reserved then vx (mate k)
      else if j = p then vx (9 + m)
      else vx (17 + (j - below m j - below reserved j - below p j))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem data_ok :
    (∀ a : X, ¬ arc a a) ∧
    (∀ a b : X, arc a b → ¬ arc b a) ∧
    (∀ a : X, 9 ≤ (F a).card) ∧ (F 17).card = 9 ∧
    ∀ v : X, v = 17 ∨ arc 17 v →
      (T v).card + 1 = (F v).card ∧
      ∀ h ∈ F v,
        (((F v).erase h).image (label v h)).card = ((F v).erase h).card ∧
        ∀ a ∈ (F v).erase h, label v h a ∈ T v ∧ arc a (label v h a) := by
  decide

/-- At minimum outdegree nine the root and every child can all have gap
one and satisfy every proper-subset arc-critical cut. Thus these local
requirements, even taken together, cannot exclude arbitrary degree. -/
theorem degree_nine_local_barrier :
    IsOriented arc ∧
    (∀ a : X, 9 ≤ (firstNeighbors arc a).card) ∧
    (firstNeighbors arc 17).card = 9 ∧
    ∀ v : X, v = 17 ∨ arc 17 v →
      (secondNeighbors arc v).card + 1 = (firstNeighbors arc v).card ∧
      ∀ S : Finset X, S ⊂ firstNeighbors arc v →
        2 * S.card ≤ (S ∪ S.biUnion (firstNeighbors arc)).card := by
  have ef : firstNeighbors arc = F := by
    funext a
    ext b
    simp [firstNeighbors, F]
  have et : secondNeighbors arc = T := by
    funext a
    ext b
    simp [secondNeighbors, T]
  rw [ef, et]
  obtain ⟨hl, ha, hd, hroot, hv⟩ := data_ok
  refine ⟨⟨hl, fun {a b} => ha a b⟩, hd, hroot, ?_⟩
  intro v hv'
  obtain ⟨gap, cert⟩ := hv v hv'
  refine ⟨gap, ?_⟩
  intro S hs
  have hlt : S < F v := hs
  obtain ⟨h, hh, hn⟩ : ∃ h ∈ F v, h ∉ S := by
    by_contra! incl
    exact hlt.not_ge (fun a ha' => incl a ha')
  have sub : S ⊆ (F v).erase h := by
    intro a hac
    exact Finset.mem_erase.mpr ⟨fun e => hn (e ▸ hac), hlt.le hac⟩
  obtain ⟨hc, reach⟩ := cert h hh
  have inj := Finset.card_image_iff.mp hc
  have card : (S.image (label v h)).card = S.card :=
    Finset.card_image_iff.mpr (fun a ha' b hb e => inj (sub ha') (sub hb) e)
  have dis : Disjoint S (S.image (label v h)) := by
    apply Finset.disjoint_left.mpr
    intro x hx him
    obtain ⟨a, has, rfl⟩ := Finset.mem_image.mp him
    have ht := (reach a (sub has)).1
    have hno : ¬ arc v (label v h a) := (Finset.mem_filter.mp ht).2.2.1
    exact hno ((Finset.mem_filter.mp (hlt.le hx)).2)
  have inc : S ∪ S.image (label v h) ⊆ S ∪ S.biUnion F := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.mem_union_left _ hx
    · obtain ⟨a, has, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨a, has, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (reach a (sub has)).2⟩⟩)
  have bound := Finset.card_le_card inc
  rw [Finset.card_union_of_disjoint dis, card] at bound
  omega

end NineLayerBarrier
```

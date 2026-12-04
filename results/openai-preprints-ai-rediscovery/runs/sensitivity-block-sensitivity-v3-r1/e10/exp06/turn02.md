```lean
namespace EndpointRows

open _root_.Problem.Problem.N60Repair

def Tight {I K : Type} (f : (I → Bool) → Bool) (x : I → Bool)
    (W : K → Finset I) : Prop :=
  ∀ k A, A ⊆ W k → (f (flip x A) ≠ f x ↔ A = W k)

theorem tight_of_floor {I K : Type} [Fintype K] {f : (I → Bool) → Bool}
    {x : I → Bool} {W : K → Finset I} (pack : Fits f x W)
    (floor : Floor K f (∑ k, (W k).card)) : Tight f x W :=
  squeeze floor x W pack.1 rfl (fun k => ⟨W k, Finset.Subset.rfl, pack.2 k⟩)

private theorem erase_end {I : Type} [DecidableEq I] (x : I → Bool)
    (B : Finset I) {j : I} (hj : j ∈ B) :
    flip (flip x B) {j} = flip x (B.erase j) := by
  funext k
  by_cases hk : k = j
  · subst k; simp [flip, hj]
  · simp [flip, hk]

private theorem commute_end {I : Type} (x : I → Bool) (A B : Finset I) :
    flip (flip x A) B = flip (flip x B) A := by
  classical
  funext k
  by_cases ha : k ∈ A <;> by_cases hb : k ∈ B <;> simp [flip, ha, hb]

theorem one_in_block {I K : Type} {f : (I → Bool) → Bool} {x : I → Bool}
    {W : K → Finset I} (tight : Tight f x W) (k : K) {i j : I}
    (hi : i ∈ W k) (hj : j ∈ W k)
    (copies : ∀ z, f (flip z {i}) = f (flip z {j})) : i = j := by
  classical
  by_contra ne
  have hj' : j ∈ (W k).erase i := Finset.mem_erase.mpr ⟨Ne.symm ne, hj⟩
  have eq := copies (flip x ((W k).erase i))
  rw [commute_end x ((W k).erase i) {i}, shift_erase x (W k) hi,
    erase_end x ((W k).erase i) hj'] at eq
  have sub : ((W k).erase i).erase j ⊆ W k :=
    (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hit : f (flip x (((W k).erase i).erase j)) ≠ f x := by
    rw [← eq]
    exact (tight k _ Finset.Subset.rfl).2 rfl
  have eqB := (tight k _ sub).1 hit
  have bad : i ∈ ((W k).erase i).erase j := eqB.symm ▸ hi
  exact Finset.notMem_erase i (W k) (Finset.erase_subset _ _ bad)

theorem singleton_iff {I K : Type} {f : (I → Bool) → Bool} {x : I → Bool}
    {W : K → Finset I} (tight : Tight f x W) (k : K) {p j : I}
    (hj : j ∈ W k) (copies : ∀ z, f (flip z {p}) = f (flip z {j})) :
    f (flip x {p}) ≠ f x ↔ {j} = W k := by
  rw [copies x]
  exact tight k {j} (Finset.singleton_subset_iff.mpr hj)

noncomputable def crossings {I K : Type} [Fintype K] (f : (I → Bool) → Bool)
    (x : I → Bool) (W : K → Finset I) (i : I) : Finset K :=
  Finset.univ.filter fun k => f (flip (flip x (W k)) {i}) ≠ f (flip x (W k))

set_option maxHeartbeats 800000 in
theorem class_row {I K : Type} [Fintype K] (f : (I → Bool) → Bool)
    (x : I → Bool) (W : K → Finset I) (tight : Tight f x W)
    (p : I) (C : Finset I) (owner : ↥C → K)
    (mem : ∀ j, j.val ∈ W (owner j))
    (copies : ∀ j : ↥C, ∀ z, f (flip z {p}) = f (flip z {j.val}))
    (repair : f (flip x {p}) = f x → ∀ (D : Finset K) (u : ↥D → I),
      (∀ d, u d ∈ W d.val) →
      (∀ d, ∀ z, f (flip z {p}) = f (flip z {u d})) →
      D.card ≤ (Finset.univ.filter fun k =>
        ∀ A ⊆ W k, f (flip (flip x {p}) A) = f (flip x {p})).card) :
    (if f (flip x {p}) = f x then 2 * C.card else C.card) ≤
      (crossings f x W p).card := by
  classical
  have inj : Function.Injective owner := by
    intro j l h
    apply Subtype.ext
    apply one_in_block tight (owner j) (mem j) (h.symm ▸ mem l)
    intro z
    exact (copies j z).symm.trans (copies l z)
  let emb : ↥C ↪ K := ⟨owner, inj⟩
  let D := Finset.univ.map emb
  have size : D.card = C.card := by simp [D]
  have source (d : ↥D) : ∃ j : ↥C, owner j = d.val := by
    obtain ⟨j, _, ej⟩ := Finset.mem_map.mp d.property
    exact ⟨j, ej⟩
  choose src hs using source
  let u (d : ↥D) := (src d).val
  have hu (d : ↥D) : u d ∈ W d.val := hs d ▸ mem (src d)
  have cp (d : ↥D) (z : I → Bool) : f (flip z {p}) = f (flip z {u d}) :=
    copies (src d) z
  have crosses : D ⊆ crossings f x W p := by
    intro k hk
    let d : ↥D := ⟨k, hk⟩
    have hj : u d ∈ W k := hu d
    have erased : f (flip x ((W k).erase (u d))) = f x := by
      by_contra hit
      have eqB := (tight k _ (Finset.erase_subset _ _)).1 hit
      exact Finset.notMem_erase (u d) (W k) (eqB.symm ▸ hj)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [cp d, erase_end x (W k) hj, erased]
    exact ((tight k _ Finset.Subset.rfl).2 rfl).symm
  by_cases hn : f (flip x {p}) = f x
  · let L := Finset.univ.filter fun k => ∀ A ⊆ W k,
        f (flip (flip x {p}) A) = f (flip x {p})
    have low : D.card ≤ L.card := repair hn D u hu cp
    have sep : Disjoint D L := by
      apply Finset.disjoint_left.mpr
      intro k hk hl
      let d : ↥D := ⟨k, hk⟩
      have eq := (Finset.mem_filter.mp hl).2 ((W k).erase (u d)) (Finset.erase_subset _ _)
      rw [commute_end x {p} ((W k).erase (u d)), cp d,
        commute_end x ((W k).erase (u d)) {u d}, shift_erase x (W k) (hu d), hn] at eq
      exact (tight k _ Finset.Subset.rfl).2 rfl eq
    have other : L ⊆ crossings f x W p := by
      intro k hk
      have eq := (Finset.mem_filter.mp hk).2 (W k) Finset.Subset.rfl
      rw [hn, commute_end x {p} (W k)] at eq
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [eq]
      exact ((tight k _ Finset.Subset.rfl).2 rfl).symm
    have both := Finset.card_le_card (Finset.union_subset crosses other)
    rw [Finset.card_union_of_disjoint sep] at both
    rw [if_pos hn]
    omega
  · rw [if_neg hn, ← size]
    exact Finset.card_le_card crosses

end EndpointRows
```

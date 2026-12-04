```lean
namespace SaturatedCorner

private noncomputable def mark (p : Prop) : ℕ := if p then 1 else 0

private theorem mark_mono {p q : Prop} (h : p → q) : mark p ≤ mark q := by
  classical
  by_cases hp : p
  · simp [mark, hp, h hp]
  · simp [mark, hp]

private theorem adjacent_spoil {J : Type} [Fintype J]
    (p : (J → Bool) → Prop) (hit : ∃ z, p z)
    (one : ∀ z, p z → ∀ i j : J,
      ¬ p (flip z {i}) → ¬ p (flip z {j}) → i = j)
    (x : J → Bool) (hx : ¬ p x) : ∃ i : J, p (flip x {i}) := by
  classical
  obtain ⟨y, hy⟩ := hit
  let T : Finset J := Finset.univ.filter fun i => y i ≠ x i
  have hT : flip x T = y := by
    funext i
    cases h₁ : x i <;> cases h₂ : y i <;> simp [flip, T, h₁, h₂]
  let F : Finset (Finset J) := Finset.univ.filter fun S => p (flip x S)
  have hTF : T ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by simpa only [hT] using hy⟩
  obtain ⟨S, hSF, hmin⟩ := F.exists_min_image (fun U => U.card) ⟨T, hTF⟩
  have hs : p (flip x S) := (Finset.mem_filter.mp hSF).2
  have shorter (i : J) (hi : i ∈ S) : ¬ p (flip (flip x S) {i}) := by
    have eqn : flip (flip x S) {i} = flip x (S.erase i) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [flip, hi]
      · simp [flip, hj]
    rw [eqn]
    intro h
    have hm : S.card ≤ (S.erase i).card :=
      hmin (S.erase i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨i, hi⟩
    rw [Finset.card_erase_of_mem hi] at hm
    omega
  by_cases he : S = ∅
  · have emp : flip x (∅ : Finset J) = x := by
      funext i
      simp [flip]
    rw [he, emp] at hs
    exact (hx hs).elim
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr he
    have eqn : S = {i} := Finset.Subset.antisymm
      (fun j hj => Finset.mem_singleton.mpr (one _ hs j i (shorter j hj) (shorter i hi)))
      (Finset.singleton_subset_iff.mpr hi)
    exact ⟨i, by simpa only [eqn] using hs⟩

private theorem slice_charge {J : Type} [Fintype J]
    (p : (J → Bool) → Prop) (hit : ∃ z, p z)
    (one : ∀ z, p z → ∀ i j : J,
      ¬ p (flip z {i}) → ¬ p (flip z {j}) → i = j) :
    Fintype.card (J → Bool) ≤ ∑ x : J → Bool,
      (mark (p x) + mark (p x ∧ ∃ i : J, ¬ p (flip x {i}))) := by
  classical
  let cells (q : (J → Bool) → Prop) : Finset (J → Bool) := Finset.univ.filter q
  have memCells (q : (J → Bool) → Prop) (z : J → Bool) : z ∈ cells q ↔ q z := by
    simp [cells]
  let clean := cells fun x => ¬ p x
  let active := cells fun x => p x ∧ ∃ i : J, ¬ p (flip x {i})
  have neg (x : ↥clean) : ¬ p x.val := (memCells (fun z => ¬ p z) _).mp x.property
  let dir (x : ↥clean) : J := Classical.choose (adjacent_spoil p hit one x.val (neg x))
  have hd (x : ↥clean) : p (flip x.val {dir x}) :=
    Classical.choose_spec (adjacent_spoil p hit one x.val (neg x))
  have undo (x : J → Bool) (i : J) : flip (flip x {i}) {i} = x := by
    funext j
    by_cases h : j = i <;> simp [flip, h]
  let g (x : ↥clean) : ↥active :=
    ⟨flip x.val {dir x}, (memCells (fun z => p z ∧ ∃ i : J, ¬ p (flip z {i})) _).mpr
      ⟨hd x, dir x, by simpa only [undo] using neg x⟩⟩
  have inj : Function.Injective g := by
    intro x y e
    have ez : flip x.val {dir x} = flip y.val {dir y} :=
      congrArg (fun z : ↥active => z.val) e
    have nx : ¬ p (flip (flip x.val {dir x}) {dir x}) := by
      simpa only [undo] using neg x
    have ny : ¬ p (flip (flip x.val {dir x}) {dir y}) := by
      simpa only [ez, undo] using neg y
    have ei := one _ (hd x) (dir x) (dir y) nx ny
    apply Subtype.ext
    calc
      x.val = flip (flip x.val {dir x}) {dir x} := (undo _ _).symm
      _ = flip (flip y.val {dir y}) {dir y} := by rw [ez, ei]
      _ = y.val := undo _ _
  have hc : clean.card ≤ active.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g inj
  have count (q : (J → Bool) → Prop) :
      (cells q).card = ∑ x : J → Bool, mark (q x) := by
    calc
      _ = ∑ _x ∈ cells q, (1 : ℕ) := by simp
      _ = _ := by simp only [cells, Finset.sum_filter, mark]
  have cc : (∑ x : J → Bool, mark (¬ p x)) ≤
      ∑ x : J → Bool, mark (p x ∧ ∃ i : J, ¬ p (flip x {i})) := by
    calc
      _ = clean.card := (count (fun z => ¬ p z)).symm
      _ ≤ active.card := hc
      _ = _ := count (fun z => p z ∧ ∃ i : J, ¬ p (flip z {i}))
  have unitCost (x : J → Bool) : mark (p x) + mark (¬ p x) = 1 := by
    by_cases h : p x <;> simp [mark, h]
  calc
    Fintype.card (J → Bool) =
        ∑ x : J → Bool, (mark (p x) + mark (¬ p x)) := by simp [unitCost]
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib]
      exact Nat.add_le_add_left cc _

theorem exterior_corner_budget {J E : Type} [Fintype J] [Fintype E]
    (v : ℕ) (spoil : Bool → E → (J → Bool) → Prop) (corner : (J → Bool) → Bool)
    (somewhere : ∀ k, ∃ t x, spoil t k x)
    (one : ∀ t k x, spoil t k x → ∀ i j : J,
      ¬ spoil t k (flip x {i}) → ¬ spoil t k (flip x {j}) → i = j)
    (sheetCap : ∀ t x,
      (∑ k : E, if spoil t k x then (1 : ℕ) else 0) +
        (if corner x = true then 1 else 2) ≤ v)
    (cornerCap : ∀ x, corner x = true →
      (∑ k : E, if (∃ t, spoil t k x ∧ ∃ i : J, ¬ spoil t k (flip x {i}))
        then (1 : ℕ) else 0) ≤ v) :
    Fintype.card E ≤ max (4 * v - 8) (3 * v - 2) := by
  classical
  choose side witness hit using somewhere
  let p (k : E) (x : J → Bool) := spoil (side k) k x
  let a (k : E) (x : J → Bool) := p k x ∧ ∃ i : J, ¬ p k (flip x {i})
  have col (k : E) : Fintype.card (J → Bool) ≤
      ∑ x : J → Bool, (mark (p k x) + mark (a k x)) :=
    slice_charge (p k) ⟨witness k, hit k⟩ (one (side k) k)
  have row (x : J → Bool) :
      (∑ k : E, (mark (p k x) + mark (a k x))) ≤ max (4 * v - 8) (3 * v - 2) := by
    rw [Finset.sum_add_distrib]
    have both : (∑ k : E, mark (p k x)) ≤
        (∑ k : E, mark (spoil false k x)) + ∑ k : E, mark (spoil true k x) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro k _
      cases e : side k <;> simp only [p, e] <;> omega
    have cf : (∑ k : E, mark (spoil false k x)) +
        (if corner x = true then 1 else 2) ≤ v := sheetCap false x
    have ct : (∑ k : E, mark (spoil true k x)) +
        (if corner x = true then 1 else 2) ≤ v := sheetCap true x
    cases e : corner x with
    | false =>
      have aa : (∑ k : E, mark (a k x)) ≤ ∑ k : E, mark (p k x) :=
        Finset.sum_le_sum fun k _ => mark_mono (fun h : a k x => h.1)
      simp [e] at cf ct
      refine le_trans ?_ (Nat.le_max_left _ _)
      omega
    | true =>
      have aa : (∑ k : E, mark (a k x)) ≤
          ∑ k : E, mark (∃ t, spoil t k x ∧ ∃ i : J, ¬ spoil t k (flip x {i})) :=
        Finset.sum_le_sum fun k _ => mark_mono (fun h : a k x => ⟨side k, h⟩)
      have ac : (∑ k : E, mark (a k x)) ≤ v := by
        apply aa.trans
        refine le_trans ?_ (cornerCap x e)
        apply Finset.sum_le_sum
        intro k _
        by_cases h : ∃ t, spoil t k x ∧ ∃ i : J, ¬ spoil t k (flip x {i}) <;>
          simp [mark, h]
      simp [e] at cf ct
      refine le_trans ?_ (Nat.le_max_right _ _)
      omega
  have constSum {α : Type} [Fintype α] (b : ℕ) :
      (∑ _i : α, b) = Fintype.card α * b := by simp [nsmul_eq_mul]
  have H : Fintype.card E * Fintype.card (J → Bool) ≤
      ∑ k : E, ∑ x : J → Bool, (mark (p k x) + mark (a k x)) := by
    calc
      _ = ∑ _k : E, Fintype.card (J → Bool) := (constSum (α := E) _).symm
      _ ≤ _ := Finset.sum_le_sum fun k _ => col k
  rw [Finset.sum_comm] at H
  have H' : Fintype.card E * Fintype.card (J → Bool) ≤
      Fintype.card (J → Bool) * max (4 * v - 8) (3 * v - 2) := by
    calc
      _ ≤ ∑ x : J → Bool, ∑ k : E, (mark (p k x) + mark (a k x)) := H
      _ ≤ ∑ _x : J → Bool, max (4 * v - 8) (3 * v - 2) :=
        Finset.sum_le_sum fun x _ => row x
      _ = _ := constSum (α := J → Bool) _
  rw [Nat.mul_comm (Fintype.card (J → Bool)) (max _ _)] at H'
  by_contra! h
  have pos : 0 < Fintype.card (J → Bool) := Fintype.card_pos
  exact (not_lt_of_ge H') (Nat.mul_lt_mul_of_pos_right h pos)

end SaturatedCorner
```

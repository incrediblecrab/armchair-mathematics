```lean
def dxCut {V : Type} (r : V → V → Prop) (z x y : V) : Prop :=
  x ≠ z ∧ y ≠ z ∧ r x y

noncomputable def dxPrivate {V : Type} [Fintype V] (r : V → V → Prop)
    (z x : V) : Finset V := by
  classical
  exact (secondNeighbors r x).filter (fun w =>
    w ≠ z ∧ ¬ ∃ t, t ≠ z ∧ r x t ∧ r t w)

noncomputable def dxBit (p : Prop) : ℕ := by
  classical
  exact if p then 1 else 0

theorem dx_surviving_second {V : Type} [Fintype V] (r : V → V → Prop)
    {z x : V} (hx : x ≠ z) (w : V) :
    w ∈ secondNeighbors (dxCut r z) x ↔
      w ≠ z ∧ w ∈ secondNeighbors r x ∧ ∃ t, t ≠ z ∧ r x t ∧ r t w := by
  rw [template_mem_secondNeighbors, template_mem_secondNeighbors]
  constructor
  · rintro ⟨hne, hn, t, hxt, htw⟩
    exact ⟨htw.2.1,
      ⟨hne, fun h => hn ⟨hx, htw.2.1, h⟩, t, hxt.2.2, htw.2.2⟩,
      t, hxt.2.1, hxt.2.2, htw.2.2⟩
  · rintro ⟨hw, ⟨hne, hn, _⟩, t, ht, hxt, htw⟩
    exact ⟨hne, fun h => hn h.2.2, t, ⟨hx, ht, hxt⟩, ⟨ht, hw, htw⟩⟩

theorem dx_card_loss {V : Type} [Fintype V] (r : V → V → Prop)
    {z x : V} (hx : x ≠ z) :
    (firstNeighbors r x).card =
      (firstNeighbors (dxCut r z) x).card + dxBit (r x z) ∧
    (secondNeighbors r x).card =
      (secondNeighbors (dxCut r z) x).card + (dxPrivate r z x).card +
        dxBit (z ∈ secondNeighbors r x) := by
  classical
  have erase (s : Finset V) : s.card = (s.erase z).card + dxBit (z ∈ s) := by
    by_cases h : z ∈ s
    · simpa [dxBit, h] using (Finset.card_erase_add_one h).symm
    · simp [dxBit, h]
  have hf : (firstNeighbors r x).erase z = firstNeighbors (dxCut r z) x := by
    ext w
    simp [firstNeighbors, dxCut, hx]
  have hz : (z ∈ firstNeighbors r x) = r x z := propext (by simp [firstNeighbors])
  have hs : (secondNeighbors r x).erase z =
      secondNeighbors (dxCut r z) x ∪ dxPrivate r z x := by
    ext w
    simp only [Finset.mem_erase, Finset.mem_union, dx_surviving_second r hx,
      dxPrivate, Finset.mem_filter]
    constructor
    · rintro ⟨hw, hm⟩
      by_cases h : ∃ t, t ≠ z ∧ r x t ∧ r t w
      · exact Or.inl ⟨hw, hm, h⟩
      · exact Or.inr ⟨hm, hw, h⟩
    · rintro (⟨hw, hm, _⟩ | ⟨hm, hw, _⟩) <;> exact ⟨hw, hm⟩
  have hd : Disjoint (secondNeighbors (dxCut r z) x) (dxPrivate r z x) := by
    apply Finset.disjoint_left.mpr
    intro w hw hp
    exact (Finset.mem_filter.mp hp).2.2 ((dx_surviving_second r hx w).mp hw).2.2
  exact ⟨by simpa only [hf, hz] using erase (firstNeighbors r x),
    by simpa only [hs, Finset.card_union_of_disjoint hd] using erase (secondNeighbors r x)⟩

private theorem dx_no_private {V : Type} [Fintype V] (r : V → V → Prop)
    {z x : V} (ha : ¬ r x z) : (dxPrivate r z x).card = 0 := by
  classical
  by_contra hn
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hn)
  obtain ⟨hs, _, hpriv⟩ := Finset.mem_filter.mp hw
  obtain ⟨_, _, t, hxt, htw⟩ := (template_mem_secondNeighbors r x w).mp hs
  exact hpriv ⟨t, fun e => ha (e ▸ hxt), hxt, htw⟩

def dxZero {V : Type} [Fintype V] (r : V → V → Prop) (z x : V) : Prop :=
  r x z ∧ (firstNeighbors r x).card = (secondNeighbors r x).card + 1 ∧
    (dxPrivate r z x).card = 0

def dxOne {V : Type} [Fintype V] (r : V → V → Prop) (z x : V) : Prop :=
  (r x z ∧
    (((firstNeighbors r x).card = (secondNeighbors r x).card + 2 ∧
       (dxPrivate r z x).card = 0) ∨
     ((firstNeighbors r x).card = (secondNeighbors r x).card + 1 ∧
       (dxPrivate r z x).card = 1))) ∨
  (¬ r x z ∧ z ∉ secondNeighbors r x ∧
    (firstNeighbors r x).card = (secondNeighbors r x).card + 1)

theorem dx_zero_iff {V : Type} [Fintype V] (r : V → V → Prop)
    {z x : V} (hx : x ≠ z)
    (hb : (secondNeighbors r x).card < (firstNeighbors r x).card) :
    (firstNeighbors (dxCut r z) x).card = (secondNeighbors (dxCut r z) x).card ↔
      dxZero r z x := by
  obtain ⟨hf, hs⟩ := dx_card_loss r hx
  unfold dxZero
  by_cases ha : r x z
  · have hz : z ∉ secondNeighbors r x :=
      fun h => ((template_mem_secondNeighbors r x z).mp h).2.1 ha
    simp only [dxBit, if_pos ha] at hf
    simp only [dxBit, if_neg hz, Nat.add_zero] at hs
    simp only [ha, true_and]
    omega
  · simp only [dxBit, if_neg ha, Nat.add_zero] at hf
    simp only [ha, false_and, iff_false]
    omega

theorem dx_one_iff {V : Type} [Fintype V] (r : V → V → Prop)
    {z x : V} (hx : x ≠ z)
    (hb : (secondNeighbors r x).card < (firstNeighbors r x).card) :
    (firstNeighbors (dxCut r z) x).card = (secondNeighbors (dxCut r z) x).card + 1 ↔
      dxOne r z x := by
  obtain ⟨hf, hs⟩ := dx_card_loss r hx
  unfold dxOne
  by_cases ha : r x z
  · have hz : z ∉ secondNeighbors r x :=
      fun h => ((template_mem_secondNeighbors r x z).mp h).2.1 ha
    simp only [dxBit, if_pos ha] at hf
    simp only [dxBit, if_neg hz, Nat.add_zero] at hs
    simp only [ha, true_and, not_true_eq_false, false_and, or_false]
    constructor
    · intro he
      by_cases hp : (dxPrivate r z x).card = 0
      · exact Or.inl ⟨by omega, hp⟩
      · exact Or.inr ⟨by omega, by omega⟩
    · rintro (⟨hg, hp⟩ | ⟨hg, hp⟩) <;> omega
  · have hp := dx_no_private r ha
    simp only [dxBit, if_neg ha, Nat.add_zero] at hf
    by_cases hz : z ∈ secondNeighbors r x
    · simp only [dxBit, if_pos hz, hp, Nat.add_zero] at hs
      simp only [ha, hz, false_and, false_or, not_false_eq_true,
        not_true_eq_false, true_and, iff_false]
      omega
    · simp only [dxBit, if_neg hz, hp, Nat.add_zero] at hs
      simp only [ha, hz, false_and, false_or, not_false_eq_true, true_and]
      omega

def dxFullTest {V : Type} [Fintype V] (r : V → V → Prop) (z u : V) : Prop :=
  (∀ x, x ≠ z → dxZero r z x → r x u) ∧
  (∀ x, x ≠ z → dxOne r z x → u ∈ secondNeighbors r x →
    ¬ ∃ t, t ≠ z ∧ r x t ∧ r t u)

theorem dx_option_test {V : Type} [Fintype V] (r : Option V → Option V → Prop)
    (hb : ∀ x, (secondNeighbors r x).card < (firstNeighbors r x).card) (u : V) :
    let s := fun x y : V => r (some x) (some y)
    ((∀ x, (firstNeighbors s x).card = (secondNeighbors s x).card → s x u) ∧
     (∀ x, (firstNeighbors s x).card = (secondNeighbors s x).card + 1 →
       u ∉ secondNeighbors s x)) ↔ dxFullTest r none (some u) := by
  classical
  dsimp only
  let s := fun x y : V => r (some x) (some y)
  let d := dxCut r none
  let e : V ↪ Option V := ⟨some, fun _ _ h => Option.some.inj h⟩
  have sf (x y : V) : some y ∈ firstNeighbors d (some x) ↔ y ∈ firstNeighbors s x := by
    simp [firstNeighbors, d, dxCut, s]
  have ss (x y : V) : some y ∈ secondNeighbors d (some x) ↔ y ∈ secondNeighbors s x := by
    rw [template_mem_secondNeighbors, template_mem_secondNeighbors]
    constructor
    · rintro ⟨hn, ha, t, hxt, hty⟩
      cases t with
      | none => exact (hxt.2.1 rfl).elim
      | some t =>
        exact ⟨fun h => hn (congrArg some h), fun h => ha ⟨by simp, by simp, h⟩,
          t, hxt.2.2, hty.2.2⟩
    · rintro ⟨hn, ha, t, hxt, hty⟩
      exact ⟨fun h => hn (Option.some.inj h), fun h => ha h.2.2,
        some t, ⟨by simp, by simp, hxt⟩, ⟨by simp, by simp, hty⟩⟩
  have count (a : Finset (Option V)) (b : Finset V) (hn : none ∉ a)
      (hm : ∀ t : V, some t ∈ a ↔ t ∈ b) : a.card = b.card := by
    have eq : a = b.map e := by
      ext w
      rw [Finset.mem_map]
      cases w with
      | none =>
        constructor
        · intro h
          exact (hn h).elim
        · rintro ⟨t, _, ht⟩
          exact (Option.some_ne_none t (show some t = none from ht)).elim
      | some w =>
        constructor
        · intro h
          exact ⟨w, (hm w).mp h, rfl⟩
        · rintro ⟨t, ht, he⟩
          obtain rfl := Option.some.inj (show some t = some w from he)
          exact (hm t).mpr ht
    rw [eq, Finset.card_map]
  have cf (x : V) : (firstNeighbors d (some x)).card = (firstNeighbors s x).card :=
    count _ _ (by simp [firstNeighbors, d, dxCut]) (sf x)
  have cs (x : V) : (secondNeighbors d (some x)).card = (secondNeighbors s x).card :=
    count _ _ (fun h => ((dx_surviving_second r (Option.some_ne_none x) none).mp h).1 rfl)
      (ss x)
  have zero (x : V) : dxZero r none (some x) ↔
      (firstNeighbors s x).card = (secondNeighbors s x).card := by
    rw [← cf x, ← cs x]
    exact (dx_zero_iff r (Option.some_ne_none x) (hb _)).symm
  have one (x : V) : dxOne r none (some x) ↔
      (firstNeighbors s x).card = (secondNeighbors s x).card + 1 := by
    rw [← cf x, ← cs x]
    exact (dx_one_iff r (Option.some_ne_none x) (hb _)).symm
  have surv (x : V) : u ∈ secondNeighbors s x ↔ some u ∈ secondNeighbors r (some x) ∧
      ∃ t, t ≠ none ∧ r (some x) t ∧ r t (some u) := by
    rw [← ss x u]
    exact (dx_surviving_second r (Option.some_ne_none x) (some u)).trans
      ⟨And.right, fun h => ⟨Option.some_ne_none u, h⟩⟩
  constructor
  · rintro ⟨h0, h1⟩
    constructor
    · intro x hx hz
      cases x with
      | none => exact (hx rfl).elim
      | some x => exact h0 x ((zero x).mp hz)
    · intro x hx ho hu hp
      cases x with
      | none => exact (hx rfl).elim
      | some x => exact h1 x ((one x).mp ho) ((surv x).mpr ⟨hu, hp⟩)
  · rintro ⟨h0, h1⟩
    constructor
    · intro x hz
      exact h0 (some x) (Option.some_ne_none x) ((zero x).mpr hz)
    · intro x ho hu
      obtain ⟨hm, hp⟩ := (surv x).mp hu
      exact h1 (some x) (Option.some_ne_none x) ((one x).mpr ho) hm hp

theorem dx_nested_rejection {V : Type} [Fintype V] (r : V → V → Prop)
    {z u : V} (hin : ∀ t, t ≠ z → r t z → r t u) :
    ¬ dxFullTest r z u ↔
      ∃ x t, x ≠ z ∧ t ≠ z ∧
        (firstNeighbors r x).card = (secondNeighbors r x).card + 1 ∧
        ¬ r x z ∧ z ∉ secondNeighbors r x ∧ u ∈ secondNeighbors r x ∧
        r x t ∧ r t u ∧ ¬ r t z := by
  constructor
  · intro hfail
    by_contra hnone
    apply hfail
    constructor
    · intro x hx h0
      exact hin x hx h0.1
    · intro x hx h1 hu hpath
      obtain ⟨t, ht, hxt, htu⟩ := hpath
      rcases h1 with ⟨hxz, _⟩ | ⟨hn, hs, hg⟩
      · exact ((template_mem_secondNeighbors r x u).mp hu).2.1 (hin x hx hxz)
      · exact hnone ⟨x, t, hx, ht, hg, hn, hs, hu, hxt, htu, fun htz =>
          hs ((template_mem_secondNeighbors r x z).mpr ⟨hx.symm, hn, t, hxt, htz⟩)⟩
  · rintro ⟨x, t, hx, ht, hg, hn, hs, hu, hxt, htu, _⟩ hpass
    exact hpass.2 x hx (Or.inr ⟨hn, hs, hg⟩) hu ⟨t, ht, hxt, htu⟩

theorem dx_identical_surviving_columns_pass {V : Type} [Fintype V]
    (r : V → V → Prop) {z u : V} (hin : ∀ t, t ≠ z → (r t z ↔ r t u)) :
    dxFullTest r z u := by
  by_contra hfail
  obtain ⟨_, t, _, ht, _, _, _, _, _, htu, hnz⟩ :=
    (dx_nested_rejection r (fun i hi => (hin i hi).mp)).mp hfail
  exact hnz ((hin t ht).mpr htu)
```

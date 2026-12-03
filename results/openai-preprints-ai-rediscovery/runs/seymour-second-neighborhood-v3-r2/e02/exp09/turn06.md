```lean
noncomputable def cxBit (p : Prop) : ℕ := by
  classical
  exact if p then 1 else 0

private theorem cxMono {p q : Prop} (h : p → q) : cxBit p ≤ cxBit q := by
  classical
  by_cases hp : p
  · simp [cxBit, hp, h hp]
  · simp [cxBit, hp]

def cxTwin {V : Type} (r : V → V → Prop) (x y : V) : Prop :=
  (∀ t, r x t ↔ r y t) ∧ (∀ t, r t x ↔ r t y)

private theorem cxSym {V : Type} (r : V → V → Prop) (x y : V) :
    cxTwin r x y ↔ cxTwin r y x := by
  constructor <;> intro h <;> exact ⟨fun t => (h.1 t).symm, fun t => (h.2 t).symm⟩

private theorem cxDiag {V : Type} (r : V → V → Prop) (x : V) :
    cxBit (cxTwin r x x) = 1 := by
  have h : cxTwin r x x := ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩
  simp [cxBit, h]

noncomputable def cxSize {V : Type} [Fintype V] (r : V → V → Prop) (x : V) : ℕ :=
  ∑ y, cxBit (cxTwin r x y)

noncomputable def cxScore {V : Type} [Fintype V] (r : V → V → Prop) : ℕ :=
  ∑ x, cxSize r x

noncomputable def cxArcs {V : Type} [Fintype V] (r : V → V → Prop) : ℕ :=
  ∑ x, ∑ y, cxBit (r x y)

noncomputable def cxDeg {V : Type} [Fintype V] (r : V → V → Prop) (x : V) : ℕ :=
  ∑ y, (cxBit (r x y) + cxBit (r y x))

def cxBad {V : Type} [Fintype V] (r : V → V → Prop) : Prop :=
  ∀ x, (secondNeighbors r x).card < (firstNeighbors r x).card

def cxOptimal {V : Type} [Fintype V] (r : V → V → Prop) : Prop :=
  ∀ q : V → V → Prop, IsOriented q → cxBad q →
    cxArcs r < cxArcs q ∨ (cxArcs r = cxArcs q ∧ cxScore q ≤ cxScore r)

noncomputable def cxMove {V : Type} (z u x : V) : V := by
  classical
  exact if x = z then u else x

def cxClone {V : Type} (r : V → V → Prop) (z u x y : V) : Prop :=
  r (cxMove z u x) (cxMove z u y)

private theorem cxSplit {V : Type} [Fintype V] [DecidableEq V] (z : V) (f : V → ℕ) :
    (∑ i, f i) = (∑ i ∈ Finset.univ.erase z, f i) + f z :=
  (Finset.sum_erase_add _ _ (Finset.mem_univ z)).symm

private theorem cxSquare {V : Type} [Fintype V] [DecidableEq V]
    (z : V) (f : V → V → ℕ) :
    (∑ i, ∑ j, f i j) =
      (∑ i ∈ Finset.univ.erase z, ∑ j ∈ Finset.univ.erase z, f i j) +
      (∑ i ∈ Finset.univ.erase z, (f z i + f i z)) + f z z := by
  have row (i : V) := cxSplit z (f i)
  rw [cxSplit z (fun x => ∑ j, f x j)]
  simp_rw [row]
  simp only [Finset.sum_add_distrib]
  omega

private theorem cxArcId {V : Type} [Fintype V] [DecidableEq V]
    (r : V → V → Prop) (hr : IsOriented r) (z : V) :
    cxArcs r = (∑ i ∈ Finset.univ.erase z, ∑ j ∈ Finset.univ.erase z, cxBit (r i j)) +
      cxDeg r z := by
  have hz : cxBit (r z z) = 0 := by simp [cxBit, hr.loopless]
  unfold cxArcs cxDeg
  rw [cxSquare z (fun i j => cxBit (r i j)), cxSplit z (fun i => cxBit (r z i) + cxBit (r i z))]
  simp only [hz, Nat.add_zero]

private theorem cxScoreId {V : Type} [Fintype V] [DecidableEq V]
    (r : V → V → Prop) (z : V) :
    cxScore r + 1 =
      (∑ i ∈ Finset.univ.erase z, ∑ j ∈ Finset.univ.erase z, cxBit (cxTwin r i j)) +
      2 * cxSize r z := by
  have hs (i : V) : cxBit (cxTwin r i z) = cxBit (cxTwin r z i) :=
    congrArg cxBit (propext (cxSym r i z))
  unfold cxScore cxSize
  rw [cxSquare z (fun i j => cxBit (cxTwin r i j)), cxSplit z (fun i => cxBit (cxTwin r z i))]
  simp only [hs, Finset.sum_add_distrib, cxDiag]
  omega

theorem cx_exchange_potential {V : Type} [Fintype V]
    (r : V → V → Prop) (hr : IsOriented r) (ho : cxOptimal r) (z u : V)
    (hb : cxBad (cxClone r z u)) (hn : ¬ cxTwin r z u) :
    cxDeg r z < cxDeg r u ∨
      (cxDeg r z = cxDeg r u ∧ ¬ r z u ∧ ¬ r u z ∧ cxSize r u < cxSize r z) := by
  classical
  let B := Finset.univ.erase z
  let m := cxMove z u
  let q := cxClone r z u
  have mz : m z = u := by simp [m, cxMove]
  have keep (i : V) (hi : i ∈ B) : m i = i := by
    have h : i ≠ z := (Finset.mem_erase.mp hi).1
    simp [m, cxMove, h]
  have hqo : IsOriented q :=
    ⟨fun i => hr.loopless (m i), fun {_ _} h => hr.asymmetric h⟩
  have same (i j : V) (hi : i ∈ B) (hj : j ∈ B) : q i j = r i j := by
    change r (m i) (m j) = _
    rw [keep i hi, keep j hj]
  have hinner :
      (∑ i ∈ B, ∑ j ∈ B, cxBit (q i j)) = ∑ i ∈ B, ∑ j ∈ B, cxBit (r i j) :=
    Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj =>
      congrArg cxBit (same i j hi hj)
  have aq := cxArcId q hqo z
  have ar := cxArcId r hr z
  have arc : cxArcs q + cxDeg r z = cxArcs r + cxDeg q z := by
    rw [aq, ar, show (∑ i ∈ Finset.univ.erase z, ∑ j ∈ Finset.univ.erase z, cxBit (q i j)) =
      (∑ i ∈ Finset.univ.erase z, ∑ j ∈ Finset.univ.erase z, cxBit (r i j)) from hinner]
    omega
  have dkeep :
      (∑ i ∈ B, (cxBit (q z i) + cxBit (q i z))) =
      ∑ i ∈ B, (cxBit (r u i) + cxBit (r i u)) := by
    apply Finset.sum_congr rfl
    intro i hi
    change cxBit (r (m z) (m i)) + cxBit (r (m i) (m z)) = _
    rw [mz, keep i hi]
  have deg : cxDeg q z + cxBit (r u z) + cxBit (r z u) = cxDeg r u := by
    have hzz : cxBit (q z z) = 0 := by simp [cxBit, hqo.loopless]
    unfold cxDeg
    rw [cxSplit z (fun i => cxBit (q z i) + cxBit (q i z)),
      cxSplit z (fun i => cxBit (r u i) + cxBit (r i u))]
    change ((∑ i ∈ B, (cxBit (q z i) + cxBit (q i z))) + _) + _ + _ =
      (∑ i ∈ B, (cxBit (r u i) + cxBit (r i u))) + _
    rw [dkeep, hzz]
    omega
  have e := ho q hqo hb
  have hle : cxArcs r ≤ cxArcs q := e.elim Nat.le_of_lt (fun h => h.1.le)
  by_cases lt : cxDeg r z < cxDeg r u
  · exact Or.inl lt
  have he : cxDeg r z = cxDeg r u := by omega
  have es : cxScore q ≤ cxScore r := by rcases e with h | h <;> omega
  have nzu : ¬ r z u := by
    intro h
    have hh : cxBit (r z u) = 1 := by simp [cxBit, h]
    omega
  have nuz : ¬ r u z := by
    intro h
    have hh : cxBit (r u z) = 1 := by simp [cxBit, h]
    omega
  refine Or.inr ⟨he, nzu, nuz, ?_⟩
  have lift (i j : V) (h : cxTwin r (m i) (m j)) : cxTwin q i j :=
    ⟨fun t => h.1 (m t), fun t => h.2 (m t)⟩
  have ins :
      (∑ i ∈ B, ∑ j ∈ B, cxBit (cxTwin r i j)) ≤
      ∑ i ∈ B, ∑ j ∈ B, cxBit (cxTwin q i j) := by
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    exact cxMono fun h => lift i j (by simpa only [keep i hi, keep j hj] using h)
  have col : (∑ j ∈ B, cxBit (cxTwin r u j)) ≤ ∑ j ∈ B, cxBit (cxTwin q z j) := by
    apply Finset.sum_le_sum
    intro j hj
    exact cxMono fun h => lift z j (by simpa only [mz, keep j hj] using h)
  have hnot : ¬ cxTwin r u z := fun h => hn ((cxSym r u z).mp h)
  have hz : cxBit (cxTwin r u z) = 0 := by simp [cxBit, hnot]
  have sz : cxSize r u + 1 ≤ cxSize q z := by
    unfold cxSize
    rw [cxSplit z (fun j => cxBit (cxTwin r u j)), cxSplit z (fun j => cxBit (cxTwin q z j)),
      hz, cxDiag]
    change ((∑ j ∈ B, cxBit (cxTwin r u j)) + 0) + 1 ≤ (∑ j ∈ B, cxBit (cxTwin q z j)) + 1
    omega
  have sr := cxScoreId r z
  have sq := cxScoreId q z
  change cxScore r + 1 = (∑ i ∈ B, ∑ j ∈ B, cxBit (cxTwin r i j)) + 2 * cxSize r z at sr
  change cxScore q + 1 = (∑ i ∈ B, ∑ j ∈ B, cxBit (cxTwin q i j)) + 2 * cxSize q z at sq
  omega

theorem cx_no_exchange_cycle {V : Type} [Fintype V]
    (r : V → V → Prop) (hr : IsOriented r) (ho : cxOptimal r) (x : V) :
    ¬ Relation.TransGen (fun z u => cxBad (cxClone r z u) ∧ ¬ cxTwin r z u) x x := by
  have path {a b : V}
      (h : Relation.TransGen (fun z u => cxBad (cxClone r z u) ∧ ¬ cxTwin r z u) a b) :
      cxDeg r a < cxDeg r b ∨ (cxDeg r a = cxDeg r b ∧ cxSize r b < cxSize r a) := by
    induction h with
    | single e =>
      have hh := cx_exchange_potential r hr ho _ _ e.1 e.2
      rcases hh with hh | ⟨hd, _, _, hs⟩
      · exact Or.inl hh
      · exact Or.inr ⟨hd, hs⟩
    | tail _ e ih =>
      have hh := cx_exchange_potential r hr ho _ _ e.1 e.2
      rcases hh with hh | ⟨hd, _, _, hs⟩ <;> rcases ih with ih | ⟨ie, is⟩ <;> omega
  intro h
  have := path h
  omega
```

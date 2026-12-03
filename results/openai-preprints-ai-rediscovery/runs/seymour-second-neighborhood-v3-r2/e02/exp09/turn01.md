```lean
noncomputable def exBit (p : Prop) : ℕ := by
  classical
  exact if p then 1 else 0

private theorem exBit_mono {p q : Prop} (h : p → q) : exBit p ≤ exBit q := by
  classical
  by_cases hp : p
  · simp [exBit, hp, h hp]
  · simp [exBit, hp]

def exTwin {W : Type} (r : W → W → Prop) (x y : W) : Prop :=
  (∀ t, r x t ↔ r y t) ∧ (∀ t, r t x ↔ r t y)

private theorem exTwin_refl {W : Type} (r : W → W → Prop) (x : W) :
    exTwin r x x := ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩

private theorem exTwin_comm {W : Type} (r : W → W → Prop) (x y : W) :
    exTwin r x y ↔ exTwin r y x := by
  constructor <;> intro h <;> exact ⟨fun t => (h.1 t).symm, fun t => (h.2 t).symm⟩

noncomputable def exClass {W : Type} [Fintype W] (r : W → W → Prop) (x : W) : ℕ :=
  ∑ y, exBit (exTwin r x y)

noncomputable def exScore {W : Type} [Fintype W] (r : W → W → Prop) : ℕ :=
  ∑ x, exClass r x

noncomputable def exArcs {W : Type} [Fintype W] (r : W → W → Prop) : ℕ :=
  ∑ x, ∑ y, exBit (r x y)

noncomputable def exDegree {W : Type} [Fintype W] (r : W → W → Prop) (x : W) : ℕ :=
  ∑ y, (exBit (r x y) + exBit (r y x))

def exBad {W : Type} [Fintype W] (r : W → W → Prop) : Prop :=
  ∀ x, (secondNeighbors r x).card < (firstNeighbors r x).card

def exBase {V : Type} (r : Option V → Option V → Prop) (x y : V) : Prop :=
  r (some x) (some y)

def exClone {V : Type} (r : Option V → Option V → Prop) (u : V)
    (x y : Option V) : Prop :=
  exBase r (x.getD u) (y.getD u)

private theorem exClone_oriented {V : Type} {r : Option V → Option V → Prop}
    (hr : IsOriented r) (u : V) : IsOriented (exClone r u) :=
  ⟨fun x => hr.loopless (some (x.getD u)), fun {_ _} h => hr.asymmetric h⟩

private theorem exArcs_split {V : Type} [Fintype V] (r : Option V → Option V → Prop)
    (hr : IsOriented r) :
    exArcs r = exArcs (exBase r) + exDegree r none := by
  have h : exBit (r none none) = 0 := by simp [exBit, hr.loopless]
  simp only [exArcs, exDegree, exBase, Fintype.sum_option, Finset.sum_add_distrib, h]
  omega

private theorem exClone_degree {V : Type} [Fintype V] (r : Option V → Option V → Prop)
    (hr : IsOriented r) (u : V) :
    exDegree (exClone r u) none = exDegree (exBase r) u := by
  simp [exDegree, Fintype.sum_option, exClone, exBase, exBit, hr.loopless]

theorem exchange_degree_needed {V : Type} [Fintype V] (r : Option V → Option V → Prop)
    (hr : IsOriented r) (u : V) (hm : exArcs r ≤ exArcs (exClone r u)) :
    exDegree r none ≤ exDegree (exBase r) u := by
  rw [exArcs_split r hr, exArcs_split _ (exClone_oriented hr u), exClone_degree r hr u] at hm
  change exArcs (exBase r) + exDegree r none ≤
    exArcs (exBase r) + exDegree (exBase r) u at hm
  omega

private theorem exDegree_some {V : Type} [Fintype V] (r : Option V → Option V → Prop)
    (u : V) :
    exDegree r (some u) = exDegree (exBase r) u +
      exBit (r (some u) none) + exBit (r none (some u)) := by
  simp only [exDegree, exBase, Fintype.sum_option]
  omega

private noncomputable def exInner {V : Type} [Fintype V]
    (r : Option V → Option V → Prop) : ℕ :=
  ∑ x : V, ∑ y : V, exBit (exTwin r (some x) (some y))

private theorem exScore_split {V : Type} [Fintype V] (r : Option V → Option V → Prop) :
    exScore r + 1 = exInner r + 2 * exClass r none := by
  have h (x : V) : exBit (exTwin r (some x) none) = exBit (exTwin r none (some x)) :=
    congrArg exBit (propext (exTwin_comm r _ _))
  have hone : exBit (exTwin r none none) = 1 := by simp [exBit, exTwin_refl]
  simp only [exScore, exClass, exInner, Fintype.sum_option, Finset.sum_add_distrib, h, hone]
  omega

theorem extremal_exchange_iff_twin {V : Type} [Fintype V]
    (r : Option V → Option V → Prop) (hr : IsOriented r) (hb : exBad r)
    (hopt : ∀ q : Option V → Option V → Prop, IsOriented q → exBad q →
      exArcs r < exArcs q ∨ (exArcs r = exArcs q ∧ exScore q ≤ exScore r))
    (hmax : ∀ x, exDegree r x ≤ exDegree r none)
    (hsmall : ∀ x, exDegree r x = exDegree r none → exClass r none ≤ exClass r x)
    (u : V) : exBad (exClone r u) ↔ exTwin r none (some u) := by
  let q := exClone r u
  change exBad q ↔ _
  constructor
  · intro hq
    have ho := hopt q (exClone_oriented hr u) hq
    have hm : exArcs r ≤ exArcs q := ho.elim Nat.le_of_lt (fun h => h.1.le)
    have hd := exchange_degree_needed r hr u hm
    have hs := exDegree_some r u
    have hx := hmax (some u)
    have he : exDegree (exBase r) u = exDegree r none := by omega
    have hc := hsmall (some u) (by omega)
    have hcount : exArcs r = exArcs q := by
      rw [exArcs_split r hr, exArcs_split q (exClone_oriented hr u)]
      change exArcs (exBase r) + exDegree r none =
        exArcs (exBase r) + exDegree (exClone r u) none
      rw [exClone_degree r hr u, he]
    have hscore : exScore q ≤ exScore r := by
      rcases ho with h | h
      · omega
      · exact h.2
    by_contra hn
    have lift {x y : V} (h : exTwin r (some x) (some y)) :
        exTwin q (some x) (some y) :=
      ⟨fun t => h.1 (some (t.getD u)), fun t => h.2 (some (t.getD u))⟩
    have hi : exInner r ≤ exInner q :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => exBit_mono lift
    have hsu : (∑ y : V, exBit (exTwin r (some u) (some y))) ≤
        ∑ y : V, exBit (exTwin q none (some y)) := by
      apply Finset.sum_le_sum
      intro y _
      apply exBit_mono
      intro h
      exact lift h
    have hzero : exBit (exTwin r (some u) none) = 0 := by
      have hh : ¬ exTwin r (some u) none := fun h => hn ((exTwin_comm r _ _).mp h)
      simp [exBit, hh]
    have hone : exBit (exTwin q none none) = 1 := by simp [exBit, exTwin_refl]
    have hgain : exClass r (some u) + 1 ≤ exClass q none := by
      simp only [exClass, Fintype.sum_option, hzero, hone]
      omega
    have h1 := exScore_split r
    have h2 := exScore_split q
    omega
  · intro h
    have htw (x : Option V) : exTwin r (some (x.getD u)) x := by
      cases x with
      | none => exact (exTwin_comm r _ _).mp h
      | some a => exact exTwin_refl r (some a)
    have he : q = r := by
      funext x y
      exact propext (((htw x).1 _).trans ((htw y).2 x))
    rwa [he]
```

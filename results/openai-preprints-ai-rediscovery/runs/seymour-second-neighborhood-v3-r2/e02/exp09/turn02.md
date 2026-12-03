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
  have h : exBit (exBase r u u) = 0 := by simp [exBase, exBit, hr.loopless]
  simp only [exDegree, Fintype.sum_option, exClone, Option.getD, h, Nat.zero_add,
    Nat.add_zero] <;> rfl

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

private theorem exSum_mem {W : Type} [Fintype W] (s : Finset W) :
    (∑ x : W, exBit (x ∈ s)) = s.card := by
  classical
  have he : Finset.univ.filter (fun x => x ∈ s) = s := by ext x; simp
  calc
    _ = ∑ x ∈ Finset.univ.filter (fun x => x ∈ s), (1 : ℕ) := by
      simp only [Finset.sum_filter, exBit] <;> apply Finset.sum_congr rfl <;>
        intro x hx <;> by_cases h : x ∈ s <;> simp [h]
    _ = _ := by rw [he]; simp

private theorem exPull_card {V : Type} [Fintype V] (u : V)
    (s : Finset (Option V)) (a : Finset V) (h : ∀ b, b ∈ s ↔ b.getD u ∈ a) :
    s.card = a.card + exBit (u ∈ a) := by
  calc
    _ = ∑ x : Option V, exBit (x.getD u ∈ a) := by
      rw [← exSum_mem s]
      exact Finset.sum_congr rfl (fun x _ => congrArg exBit (propext (h x)))
    _ = _ := by
      rw [Fintype.sum_option, ← exSum_mem a] <;> first | rfl | apply Nat.add_comm

private theorem exClone_second {V : Type} [Fintype V]
    (r : Option V → Option V → Prop) (hr : IsOriented r) (u : V) (a b : Option V) :
    b ∈ secondNeighbors (exClone r u) a ↔
    b.getD u ∈ secondNeighbors (exBase r) (a.getD u) := by
  rw [template_mem_secondNeighbors, template_mem_secondNeighbors]
  constructor
  · rintro ⟨_, hn, t, hat, htb⟩
    refine ⟨?_, hn, t.getD u, hat, htb⟩
    intro he
    change r (some (t.getD u)) (some (b.getD u)) at htb
    rw [he] at htb
    exact hr.asymmetric hat htb
  · rintro ⟨hne, hn, t, hat, htb⟩
    exact ⟨fun h => hne (congrArg (fun x : Option V => x.getD u) h), hn, some t, hat, htb⟩

private theorem exClone_cards {V : Type} [Fintype V]
    (r : Option V → Option V → Prop) (hr : IsOriented r) (u : V) (a : Option V) :
    (firstNeighbors (exClone r u) a).card =
      (firstNeighbors (exBase r) (a.getD u)).card +
        exBit (u ∈ firstNeighbors (exBase r) (a.getD u)) ∧
    (secondNeighbors (exClone r u) a).card =
      (secondNeighbors (exBase r) (a.getD u)).card +
        exBit (u ∈ secondNeighbors (exBase r) (a.getD u)) := by
  exact ⟨exPull_card u _ _ (fun b => by simp [firstNeighbors, exClone]),
    exPull_card u _ _ (exClone_second r hr u a)⟩

theorem exchange_delete_nonneg {V : Type} [Fintype V]
    (r : Option V → Option V → Prop) (hb : exBad r) (x : V) :
    (secondNeighbors (exBase r) x).card ≤ (firstNeighbors (exBase r) x).card := by
  let e : V ↪ Option V := ⟨some, fun _ _ h => Option.some.inj h⟩
  have sub : (secondNeighbors (exBase r) x).map e ⊆ secondNeighbors r (some x) := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨hn, ha, t, ht, htz⟩ := (template_mem_secondNeighbors _ _ _).mp hz
    exact (template_mem_secondNeighbors _ _ _).mpr
      ⟨fun h => hn (Option.some.inj h), ha, some t, ht, htz⟩
  have hl := Finset.card_le_card sub
  rw [Finset.card_map] at hl
  have hf : (firstNeighbors r (some x)).card =
      (firstNeighbors (exBase r) x).card + exBit (none ∈ firstNeighbors r (some x)) := by
    rw [← exSum_mem (firstNeighbors r (some x)), Fintype.sum_option,
      ← exSum_mem (firstNeighbors (exBase r) x)]
    have he (y : V) : exBit (some y ∈ firstNeighbors r (some x)) =
        exBit (y ∈ firstNeighbors (exBase r) x) := by simp [exBase, firstNeighbors]
    simp only [he]
    omega
  have hbit : exBit (none ∈ firstNeighbors r (some x)) ≤ 1 := by
    classical
    unfold exBit
    split <;> decide
  have hbad := hb (some x)
  omega

def exTests {V : Type} [Fintype V] (s : V → V → Prop) (u : V) : Prop :=
  (∀ x, (firstNeighbors s x).card = (secondNeighbors s x).card → s x u) ∧
  (∀ x, (firstNeighbors s x).card = (secondNeighbors s x).card + 1 →
    u ∉ secondNeighbors s x)

theorem exchange_repair_test {V : Type} [Fintype V]
    (r : Option V → Option V → Prop) (hr : IsOriented r) (hb : exBad r) (u : V) :
    exBad (exClone r u) ↔ exTests (exBase r) u := by
  let F := firstNeighbors (exBase r)
  let S := secondNeighbors (exBase r)
  have cal (a : Option V) :
      (secondNeighbors (exClone r u) a).card < (firstNeighbors (exClone r u) a).card ↔
      (S (a.getD u)).card + exBit (u ∈ S (a.getD u)) <
      (F (a.getD u)).card + exBit (u ∈ F (a.getD u)) := by
    obtain ⟨hf, hs⟩ := exClone_cards r hr u a
    rw [hf, hs]
  have proj : exBad (exClone r u) ↔ ∀ x, (S x).card + exBit (u ∈ S x) <
      (F x).card + exBit (u ∈ F x) :=
    ⟨fun h x => (cal (some x)).mp (h _), fun h a => (cal a).mpr (h _)⟩
  have fm (x : V) : u ∈ F x ↔ exBase r x u := by simp [F, firstNeighbors]
  have sm (x : V) (hs : u ∈ S x) : u ∉ F x :=
    fun hf => ((template_mem_secondNeighbors _ _ _).mp hs).2.1 ((fm x).mp hf)
  rw [proj]
  change _ ↔ (∀ x, (F x).card = (S x).card → exBase r x u) ∧
    (∀ x, (F x).card = (S x).card + 1 → u ∉ S x)
  constructor
  · intro h
    constructor
    · intro x he
      apply (fm x).mp
      by_contra hn
      have hh := h x
      simp only [exBit, if_neg hn, Nat.add_zero] at hh
      omega
    · intro x he hs
      have hn := sm x hs
      have hh := h x
      simp [exBit, hs, hn] at hh
      omega
  · rintro ⟨h0, h1⟩ x
    have hl := exchange_delete_nonneg r hb x
    change (S x).card ≤ (F x).card at hl
    by_cases hf : u ∈ F x
    · have hs : u ∉ S x := fun h => sm x h hf
      simp [exBit, hf, hs] <;> omega
    · have hh0 : (F x).card ≠ (S x).card := fun he => hf ((fm x).mpr (h0 x he))
      by_cases hs : u ∈ S x
      · have hh1 : (F x).card ≠ (S x).card + 1 := fun he => h1 x he hs
        simp [exBit, hf, hs] <;> omega
      · simp [exBit, hf, hs] <;> omega

theorem extremal_rejection_test {V : Type} [Fintype V]
    (r : Option V → Option V → Prop) (hr : IsOriented r) (hb : exBad r)
    (hopt : ∀ q : Option V → Option V → Prop, IsOriented q → exBad q →
      exArcs r < exArcs q ∨ (exArcs r = exArcs q ∧ exScore q ≤ exScore r))
    (hmax : ∀ x, exDegree r x ≤ exDegree r none)
    (hsmall : ∀ x, exDegree r x = exDegree r none → exClass r none ≤ exClass r x)
    (u : V) : exTests (exBase r) u ↔ exTwin r none (some u) :=
  (exchange_repair_test r hr hb u).symm.trans
    (extremal_exchange_iff_twin r hr hb hopt hmax hsmall u)
```

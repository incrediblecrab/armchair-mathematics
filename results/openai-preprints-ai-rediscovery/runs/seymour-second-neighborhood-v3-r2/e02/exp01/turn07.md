```lean
def gapOneDrop {V : Type} (r : V → V → Prop) (a c : V) (i j : V) : Prop :=
  r i j ∧ ¬ (i = a ∧ j = c)

def gapOneThin {V : Type} (r : V → V → Prop) (A : Finset V) (x : V) : Prop :=
  ∃! y, y ∈ A ∧ r x y

private theorem gapOneMem {V : Type} [Fintype V] (r : V → V → Prop) (x y : V) :
    y ∈ firstNeighbors r x ↔ r x y := by
  classical
  simp [firstNeighbors]

private theorem gapOneChildLoc {V : Type} [Fintype V] {r : V → V → Prop}
    (hr : IsOriented r) {v x w : V} (hx : x ∈ firstNeighbors r v) (e : r x w) :
    w ∈ firstNeighbors r v ∨ w ∈ secondNeighbors r v := by
  classical
  by_cases hw : w ∈ firstNeighbors r v
  · exact Or.inl hw
  · have evx := (gapOneMem r v x).mp hx
    refine Or.inr ((template_mem_secondNeighbors r v w).mpr
      ⟨?_, fun ew => hw ((gapOneMem r v w).mpr ew), x, evx, e⟩)
    rintro rfl
    exact hr.asymmetric evx e

theorem thin_path_preserves_badness_on_deletion {V : Type} [Fintype V]
    (r : V → V → Prop) (hr : IsOriented r)
    (hbad : ∀ x, (secondNeighbors r x).card < (firstNeighbors r x).card)
    (v : V) (hdeg : ∀ x ∈ firstNeighbors r v,
      (secondNeighbors r v).card < (firstNeighbors r x).card)
    {a c z : V} (ha : a ∈ firstNeighbors r v) (hc : c ∈ firstNeighbors r v)
    (hz : z ∈ firstNeighbors r v) (hac : r a c) (hcz : r c z)
    (ta : gapOneThin r (firstNeighbors r v) a)
    (tc : gapOneThin r (firstNeighbors r v) c)
    (tz : gapOneThin r (firstNeighbors r v) z) :
    ∀ x, (secondNeighbors (gapOneDrop r a c) x).card <
      (firstNeighbors (gapOneDrop r a c) x).card := by
  classical
  let A := firstNeighbors r v
  let B := secondNeighbors r v
  let d := gapOneDrop r a c
  have eqrow {x y : V} (hx : x ∈ A) (hy : y ∈ A) (exy : r x y)
      (thin : gapOneThin r A x) : firstNeighbors r x = insert y B := by
    obtain ⟨j, _, unique⟩ := thin
    have sub : firstNeighbors r x ⊆ insert y B := by
      intro w hw
      have e := (gapOneMem r x w).mp hw
      rcases gapOneChildLoc hr hx e with h | h
      · exact Finset.mem_insert.mpr (Or.inl
          ((unique w ⟨h, e⟩).trans (unique y ⟨hy, exy⟩).symm))
      · exact Finset.mem_insert.mpr (Or.inr h)
    apply Finset.eq_of_subset_of_card_le sub
    have cap := Finset.card_insert_le y B
    have lb : B.card < (firstNeighbors r x).card := hdeg x hx
    omega
  have full {x : V} (hx : x ∈ A) (thin : gapOneThin r A x) :
      ∀ b ∈ B, r x b := by
    obtain ⟨y, hy, e⟩ := thin.exists
    have row := eqrow hx hy e thin
    intro b hb
    apply (gapOneMem r x b).mp
    rw [row]
    exact Finset.mem_insert_of_mem hb
  have ra := eqrow ha hc hac ta
  have never {w : V} (fw : ∀ b ∈ B, r w b) : ¬ ∃ u, d a u ∧ d u w := by
    rintro ⟨u, au, uw⟩
    have hu := (gapOneMem r a u).mpr au.1
    rw [ra] at hu
    have ub := (Finset.mem_insert.mp hu).resolve_left (fun h => au.2 ⟨rfl, h⟩)
    exact hr.asymmetric (fw u ub) uw.1
  have znc : z ≠ c := by
    rintro rfl
    exact hr.loopless _ hcz
  have znb : z ∉ B := fun h =>
    ((template_mem_secondNeighbors r v z).mp h).2.1 ((gapOneMem r v z).mp hz)
  have zs : z ∈ secondNeighbors r a := by
    apply (template_mem_secondNeighbors r a z).mpr
    refine ⟨?_, ?_, c, hac, hcz⟩
    · rintro rfl
      exact hr.asymmetric hac hcz
    · intro e
      have h := (gapOneMem r a z).mpr e
      rw [ra] at h
      exact (Finset.mem_insert.mp h).elim znc znb
  have suba : secondNeighbors d a ⊆ (secondNeighbors r a).erase z := by
    intro w hw
    obtain ⟨wne, no, path⟩ := (template_mem_secondNeighbors d a w).mp hw
    have wc : w ≠ c := fun eq => never (full hc tc) (eq ▸ path)
    have wz : w ≠ z := fun eq => never (full hz tz) (eq ▸ path)
    refine Finset.mem_erase.mpr ⟨wz, (template_mem_secondNeighbors r a w).mpr
      ⟨wne, fun h => no ⟨h, fun p => wc p.2⟩, ?_⟩⟩
    obtain ⟨u, p, q⟩ := path
    exact ⟨u, p.1, q.1⟩
  change ∀ x, (secondNeighbors d x).card < (firstNeighbors d x).card
  intro x
  by_cases ex : x = a
  · subst x
    have row : firstNeighbors d a = (firstNeighbors r a).erase c := by
      ext j
      simp only [gapOneMem, Finset.mem_erase, d, gapOneDrop, true_and, eq_self]
      exact and_comm
    have upper := Finset.card_le_card suba
    rw [Finset.card_erase_of_mem zs] at upper
    rw [row, Finset.card_erase_of_mem ((gapOneMem r a c).mpr hac)]
    have pos := Finset.card_pos.mpr (show (secondNeighbors r a).Nonempty from ⟨z, zs⟩)
    have := hbad a
    omega
  · have keep (j : V) : d x j ↔ r x j :=
      ⟨fun h => h.1, fun h => ⟨h, fun p => ex p.1⟩⟩
    have row : firstNeighbors d x = firstNeighbors r x := by
      ext j
      exact (gapOneMem d x j).trans ((keep j).trans (gapOneMem r x j).symm)
    have sub : secondNeighbors d x ⊆ secondNeighbors r x := by
      intro w hw
      obtain ⟨hne, hn, u, p, q⟩ := (template_mem_secondNeighbors d x w).mp hw
      exact (template_mem_secondNeighbors r x w).mpr
        ⟨hne, fun e => hn ((keep w).mpr e), u, p.1, q.1⟩
    rw [row]
    exact lt_of_le_of_lt (Finset.card_le_card sub) (hbad x)

theorem gap_one_internal_fork_within_two {V : Type} [Fintype V]
    (r : V → V → Prop) (hr : IsOriented r)
    (hmin : ∀ x, 6 ≤ (firstNeighbors r x).card)
    (hbad : ∀ x, (secondNeighbors r x).card < (firstNeighbors r x).card)
    (hdel : ∀ i j, r i j → ∃ x, (firstNeighbors (gapOneDrop r i j) x).card ≤
      (secondNeighbors (gapOneDrop r i j) x).card)
    (v : V) (hb : (secondNeighbors r v).card = 5)
    (a : V) (ha : a ∈ firstNeighbors r v) :
    ∃ b ∈ firstNeighbors r v,
      (b = a ∨ r a b ∨ ∃ c ∈ firstNeighbors r v, r a c ∧ r c b) ∧
      ∃ y ∈ firstNeighbors r v, ∃ z ∈ firstNeighbors r v, r b y ∧ r b z ∧ y ≠ z := by
  classical
  let A := firstNeighbors r v
  let fork (x : V) := ∃ y ∈ A, ∃ z ∈ A, r x y ∧ r x z ∧ y ≠ z
  have deg (x : V) (_ : x ∈ A) :
      (secondNeighbors r v).card < (firstNeighbors r x).card := by
    have := hmin x
    omega
  have child (x : V) (hx : x ∈ A) : ∃ y ∈ A, r x y := by
    by_contra no
    have sub : firstNeighbors r x ⊆ secondNeighbors r v := by
      intro j hj
      have e := (gapOneMem r x j).mp hj
      exact (gapOneChildLoc hr hx e).resolve_left (fun h => no ⟨j, h, e⟩)
    exact (not_le_of_gt (deg x hx)) (Finset.card_le_card sub)
  have thin {x y : V} (hy : y ∈ A) (e : r x y) (no : ¬ fork x) :
      gapOneThin r A x := by
    refine ⟨y, ⟨hy, e⟩, ?_⟩
    intro z hz
    by_contra ne
    exact no ⟨z, hz.1, y, hy, hz.2, e, ne⟩
  by_cases fa : fork a
  · exact ⟨a, ha, Or.inl rfl, fa⟩
  obtain ⟨c, hc, hac⟩ := child a ha
  by_cases fc : fork c
  · exact ⟨c, hc, Or.inr (Or.inl hac), fc⟩
  obtain ⟨z, hz, hcz⟩ := child c hc
  refine ⟨z, hz, Or.inr (Or.inr ⟨c, hc, hac, hcz⟩), ?_⟩
  by_contra fz
  obtain ⟨w, hw, hzw⟩ := child z hz
  obtain ⟨x, good⟩ := hdel a c hac
  exact (not_le_of_gt (thin_path_preserves_badness_on_deletion r hr hbad v deg
    ha hc hz hac hcz (thin hc hac fa) (thin hz hcz fc) (thin hw hzw fz) x)) good
```

```lean
def pcBad {V : Type} [Fintype V] (r : V → V → Prop) : Prop :=
  ∀ x, (secondNeighbors r x).card < (firstNeighbors r x).card

theorem pc_min_order_of_not_P (hn : ¬ P) :
    ∃ (V : Type) (f : Fintype V), Nonempty V ∧
      (∃ r : V → V → Prop, IsOriented r ∧ @pcBad V f r) ∧
      ∀ (W : Type) (g : Fintype W), Nonempty W →
        (∃ s : W → W → Prop, IsOriented s ∧ @pcBad W g s) →
        @Fintype.card V f ≤ @Fintype.card W g := by
  classical
  let B (n : ℕ) := ∃ (V : Type) (f : Fintype V), Nonempty V ∧
    @Fintype.card V f = n ∧ ∃ r : V → V → Prop, IsOriented r ∧ @pcBad V f r
  have hex : ∃ n, B n := by
    by_contra h
    apply hn
    intro V f ne r hr
    by_contra hgood
    exact h ⟨@Fintype.card V f, V, f, ne, rfl, r, hr,
      fun x => lt_of_not_ge (fun hx => hgood ⟨x, hx⟩)⟩
  obtain ⟨V, f, ne, hc, hb⟩ := Nat.find_spec hex
  refine ⟨V, f, ne, hb, ?_⟩
  intro W g nW hW
  rw [hc]
  exact Nat.find_min' hex ⟨W, g, nW, rfl, hW⟩

private theorem pc_minmax {A : Type} (s : Finset A) (hs : s.Nonempty) (a b : A → ℕ) :
    ∃ x ∈ s, ∀ y ∈ s, a x < a y ∨ (a x = a y ∧ b y ≤ b x) := by
  classical
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image s a hs
  let t := s.filter (fun y => a y = a m)
  have hm' : m ∈ t := Finset.mem_filter.mpr ⟨hm, rfl⟩
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image t b ⟨m, hm'⟩
  have hx' : x ∈ s ∧ a x = a m := Finset.mem_filter.mp hx
  refine ⟨x, hx'.1, ?_⟩
  intro y hy
  by_cases e : a x = a y
  · exact Or.inr ⟨e, hmax y (Finset.mem_filter.mpr ⟨hy, e.symm.trans hx'.2⟩)⟩
  · have h := hmin y hy
    exact Or.inl (lt_of_le_of_ne (hx'.2 ▸ h) e)

theorem pc_select_fixed_order {V : Type} [Fintype V] [Nonempty V]
    (r₀ : V → V → Prop) (hr₀ : IsOriented r₀) (hb₀ : pcBad r₀)
    (arcs twins : (V → V → Prop) → ℕ)
    (degree size : (V → V → Prop) → V → ℕ) :
    ∃ (r : V → V → Prop) (z : V), IsOriented r ∧ pcBad r ∧
      (∀ q : V → V → Prop, IsOriented q → pcBad q →
        arcs r < arcs q ∨ (arcs r = arcs q ∧ twins q ≤ twins r)) ∧
      (∀ x, degree r x ≤ degree r z) ∧
      (∀ x, degree r x = degree r z → size r z ≤ size r x) := by
  classical
  let rel (e : Finset (V × V)) (x y : V) := (x, y) ∈ e
  let enc (q : V → V → Prop) := (Finset.univ : Finset (V × V)).filter (fun p => q p.1 p.2)
  have re (q : V → V → Prop) : rel (enc q) = q := by
    funext x y
    simp [rel, enc]
  let S := (Finset.univ : Finset (Finset (V × V))).filter
    (fun e => IsOriented (rel e) ∧ pcBad (rel e))
  have mem (q : V → V → Prop) (ho : IsOriented q) (hb : pcBad q) : enc q ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [re]; exact ⟨ho, hb⟩⟩
  obtain ⟨e, he, best⟩ := pc_minmax S ⟨_, mem r₀ hr₀ hb₀⟩
    (fun t => arcs (rel t)) (fun t => twins (rel t))
  let r := rel e
  have hr : IsOriented r ∧ pcBad r := (Finset.mem_filter.mp he).2
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image (Finset.univ : Finset V) (degree r)
    Finset.univ_nonempty
  let T := (Finset.univ : Finset V).filter (fun x => degree r x = degree r m)
  have hmt : m ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image T (size r) ⟨m, hmt⟩
  have hzm : degree r z = degree r m := (Finset.mem_filter.mp hz).2
  refine ⟨r, z, hr.1, hr.2, ?_, ?_, ?_⟩
  · intro q ho hb
    simpa only [re] using best (enc q) (mem q ho hb)
  · intro x
    rw [hzm]
    exact hm x (Finset.mem_univ _)
  · intro x hx
    exact hmin x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.trans hzm⟩)

noncomputable def pcMove {V : Type} (z u x : V) : V := by
  classical
  exact if x = z then u else x

def pcClone {V : Type} (r : V → V → Prop) (z u x y : V) : Prop :=
  r (pcMove z u x) (pcMove z u y)

private theorem pc_second {V : Type} [Fintype V] (r : V → V → Prop)
    (hr : IsOriented r) (x w : V) :
    w ∈ secondNeighbors r x ↔ ¬ r x w ∧ ∃ t, r x t ∧ r t w := by
  rw [template_mem_secondNeighbors]
  constructor
  · exact And.right
  · rintro ⟨hn, t, hxt, htw⟩
    refine ⟨?_, hn, t, hxt, htw⟩
    rintro rfl
    exact hr.asymmetric hxt htw

theorem pc_pair_obstruction {V : Type} [Fintype V] (r : V → V → Prop)
    (hr : IsOriented r) (hb : pcBad r) {z u : V} (hzu : z ≠ u)
    (hp : ∀ t, t ≠ z → t ≠ u → (r t z ↔ r t u)) :
    pcBad (pcClone r z u) ↔
      ¬ (r u z ∧ (firstNeighbors r u).card = (secondNeighbors r u).card + 1 ∧
        ∀ w ∈ secondNeighbors r u, ∃ t, t ≠ z ∧ r u t ∧ r t w) := by
  classical
  let m := pcMove z u
  let q := pcClone r z u
  have mz : m z = u := by simp [m, pcMove]
  have keep (t : V) (ht : t ≠ z) : m t = t := by simp [m, pcMove, ht]
  have mu := keep u hzu.symm
  have nm (t : V) : m t ≠ z := by
    by_cases ht : t = z
    · simpa only [ht, mz] using hzu.symm
    · simpa only [keep t ht] using ht
  have hq : IsOriented q :=
    ⟨fun i => hr.loopless (m i), fun {_ _} h => hr.asymmetric h⟩
  have target {t w : V} (h : q t w) : r (m t) w := by
    change r (m t) (m w) at h
    by_cases hw : w = z
    · subst w
      rw [mz] at h
      have htu : m t ≠ u := fun he => hr.loopless u (by simpa only [he] using h)
      exact (hp (m t) (nm t) htu).mpr h
    · simpa only [keep w hw] using h
  have row {x : V} (hx : x ≠ z) (hu : x ≠ u) (w : V) : q x w ↔ r x w := by
    change r (m x) (m w) ↔ r x w
    rw [keep x hx]
    by_cases hw : w = z
    · subst w
      rw [mz]
      exact (hp x hx hu).symm
    · rw [keep w hw]
  have external (x : V) (hx : x ≠ z) (hu : x ≠ u) :
      (secondNeighbors q x).card < (firstNeighbors q x).card := by
    have hf : firstNeighbors q x = firstNeighbors r x := by
      ext w
      simpa only [firstNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] using row hx hu w
    have hs : secondNeighbors q x ⊆ secondNeighbors r x := by
      intro w hw
      obtain ⟨hn, t, ht, hw'⟩ := (pc_second q hq x w).mp hw
      apply (pc_second r hr x w).mpr
      refine ⟨fun h => hn ((row hx hu w).mpr h), m t, ?_, target hw'⟩
      change r (m x) (m t) at ht
      simpa only [keep x hx] using ht
    rw [hf]
    exact lt_of_le_of_lt (Finset.card_le_card hs) (hb x)
  have copy (w : V) : q z w = q u w := by
    change r (m z) (m w) = r (m u) (m w)
    rw [mz, mu]
  have fc : firstNeighbors q z = firstNeighbors q u := by
    ext w
    simp only [firstNeighbors, Finset.mem_filter, Finset.mem_univ, true_and, copy]
  have sc : secondNeighbors q z = secondNeighbors q u := by
    ext w
    simp only [pc_second q hq, copy]
  have onlyU : pcBad q ↔ (secondNeighbors q u).card < (firstNeighbors q u).card := by
    refine ⟨fun h => h u, ?_⟩
    intro h x
    by_cases hx : x = z
    · simpa only [hx, sc, fc] using h
    by_cases he : x = u
    · simpa only [he] using h
    exact external x hx he
  have sec (w : V) : w ∈ secondNeighbors q u ↔
      w ≠ z ∧ w ∈ secondNeighbors r u ∧ ∃ t, t ≠ z ∧ r u t ∧ r t w := by
    constructor
    · intro hw
      obtain ⟨hn, t, h₁, h₂⟩ := (pc_second q hq u w).mp hw
      change r (m u) (m t) at h₁
      change r (m t) (m w) at h₂
      rw [mu] at h₁
      have hwz : w ≠ z := by
        rintro rfl
        rw [mz] at h₂
        exact hr.asymmetric h₁ h₂
      rw [keep w hwz] at h₂
      have non : ¬ r u w := by
        intro h
        apply hn
        change r (m u) (m w)
        simpa only [mu, keep w hwz] using h
      exact ⟨hwz, (pc_second r hr u w).mpr ⟨non, m t, h₁, h₂⟩, m t, nm t, h₁, h₂⟩
    · rintro ⟨hwz, hw, t, ht, h₁, h₂⟩
      have hn := ((pc_second r hr u w).mp hw).1
      apply (pc_second q hq u w).mpr
      change (¬ r (m u) (m w)) ∧ ∃ j, r (m u) (m j) ∧ r (m j) (m w)
      rw [mu, keep w hwz]
      exact ⟨hn, t, by simpa only [keep t ht] using h₁, by simpa only [keep t ht] using h₂⟩
  have sub : secondNeighbors q u ⊆ secondNeighbors r u := fun w hw => ((sec w).mp hw).2.1
  have leC := Finset.card_le_card sub
  have fe : firstNeighbors q u = (firstNeighbors r u).erase z := by
    ext w
    simp only [firstNeighbors, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    change r (m u) (m w) ↔ w ≠ z ∧ r u w
    rw [mu]
    by_cases hw : w = z
    · subst w
      simp [mz, hr.loopless]
    · simp [keep w hw, hw]
  change pcBad q ↔ _
  rw [onlyU]
  by_cases ha : r u z
  · have hz : z ∈ firstNeighbors r u := by simpa [firstNeighbors] using ha
    have hnum : (firstNeighbors q u).card + 1 = (firstNeighbors r u).card := by
      rw [fe]
      exact Finset.card_erase_add_one hz
    have hns : z ∉ secondNeighbors r u := fun h => ((pc_second r hr u z).mp h).1 ha
    have eqCrit : (secondNeighbors q u).card = (secondNeighbors r u).card ↔
        ∀ w ∈ secondNeighbors r u, ∃ t, t ≠ z ∧ r u t ∧ r t w := by
      constructor
      · intro he w hw
        have eq := Finset.eq_of_subset_of_card_le sub he.ge
        exact ((sec w).mp (by rwa [eq])).2.2
      · intro h
        have eq : secondNeighbors q u = secondNeighbors r u := by
          ext w
          exact ⟨fun hq' => sub hq', fun hw =>
            (sec w).mpr ⟨fun e => hns (e ▸ hw), hw, h w hw⟩⟩
        rw [eq]
    have bad := hb u
    constructor
    · rintro h ⟨_, hg, hall⟩
      have := eqCrit.mpr hall
      omega
    · intro h
      by_contra hle
      exact h ⟨ha, by omega, eqCrit.mp (by omega)⟩
  · have hz : z ∉ firstNeighbors r u := by simpa [firstNeighbors] using ha
    constructor
    · intro _ h
      exact ha h.1
    · intro _
      rw [fe]
      simpa [hz] using lt_of_le_of_lt leC (hb u)

theorem pc_identical_columns_repair {V : Type} [Fintype V] (r : V → V → Prop)
    (hr : IsOriented r) (hb : pcBad r) {z u : V} (hzu : z ≠ u)
    (hin : ∀ t, t ≠ z → (r t z ↔ r t u)) : pcBad (pcClone r z u) := by
  apply (pc_pair_obstruction r hr hb hzu (fun t ht _ => hin t ht)).mpr
  rintro ⟨h, _, _⟩
  exact hr.loopless u ((hin u hzu.symm).mp h)
```

```lean
namespace ForcedAttachment

variable {V : Type} [Fintype V] [DecidableEq V]
attribute [local instance] Classical.propDecidable

def attach (r : V → V → Prop) (I C : Finset V) : Option V → Option V → Prop
  | none, none => False
  | none, some b => b ∈ C
  | some a, none => a ∈ I
  | some a, some b => r a b

def weight (w : V → ℕ) (t : ℕ) : Option V → ℕ
  | none => t
  | some a => w a

def Strict {W : Type} [Fintype W] (R : W → W → Prop) (x : W → ℕ) : Prop :=
  ∀ a, (secondNeighbors R a).sum x < (firstNeighbors R a).sum x

noncomputable def direct (r : V → V → Prop) (w : V → ℕ) (a : V) : ℕ :=
  (firstNeighbors r a).sum w

noncomputable def old (r : V → V → Prop) (w : V → ℕ) (a : V) : ℕ :=
  (secondNeighbors r a).sum w

noncomputable def enlarged (r : V → V → Prop) (w : V → ℕ) (C : Finset V) (a : V) : ℕ :=
  (secondNeighbors r a ∪ (C \ firstNeighbors r a)).sum w

noncomputable def price (r : V → V → Prop) (w : V → ℕ) (C : Finset V) (a : V) : ℕ :=
  enlarged r w C a + 1 - direct r w a

def Closed (r : V → V → Prop) (w : V → ℕ) (C I : Finset V) : Prop :=
  (∀ a, direct r w a ≤ old r w a → a ∈ I) ∧
  (∀ a b, r a b → b ∈ I → direct r w a ≤ old r w a + 1 → a ∈ I) ∧
  (∀ a b c, r a b → b ∈ I → c ∈ I →
    direct r w a ≤ old r w a + price r w C c → a ∈ I)

noncomputable def required (r : V → V → Prop) (w : V → ℕ) (C : Finset V) : Finset V :=
  Finset.univ.filter fun a => ∀ I : Finset V, Closed r w C I → a ∈ I

private theorem split_sum (Y : Finset (Option V)) (Z : Finset V) (w : V → ℕ) (t : ℕ)
    (hm : ∀ b : V, some b ∈ Y ↔ b ∈ Z) :
    Y.sum (weight w t) = Z.sum w + (if none ∈ Y then t else 0) := by
  classical
  let e : V ↪ Option V := ⟨some, fun _ _ h => Option.some.inj h⟩
  have em (a : V) : some a ∈ Z.map e ↔ a ∈ Z := by
    constructor
    · intro h
      obtain ⟨b, hb, he⟩ := Finset.mem_map.mp h
      exact (Option.some.inj (show some b = some a from he)) ▸ hb
    · intro h
      exact Finset.mem_map.mpr ⟨a, h, rfl⟩
  have ne : none ∉ Z.map e := by
    intro h
    obtain ⟨b, _, he⟩ := Finset.mem_map.mp h
    cases (show some b = none from he)
  have sm : (Z.map e).sum (weight w t) = Z.sum w := by
    simp only [Finset.sum_map] <;> rfl
  by_cases hn : none ∈ Y
  · have eq : Y = insert none (Z.map e) := by
      ext o
      cases o with
      | none => simp [hn]
      | some a => simp [hm, em]
    rw [if_pos hn, eq, Finset.sum_insert ne, sm]
    exact Nat.add_comm _ _
  · have eq : Y = Z.map e := by
      ext o
      cases o with
      | none => simp [hn, ne]
      | some a => simp [hm, em]
    rw [if_neg hn, eq, sm, Nat.add_zero]

private theorem tables (r : V → V → Prop) (w : V → ℕ) (C I : Finset V) (t : ℕ)
    (dis : Disjoint I C) :
    Strict (attach r I C) (weight w t) ↔
      (C.biUnion (firstNeighbors r) \ C).sum w < C.sum w ∧
      ∀ a, if a ∈ I then enlarged r w C a < direct r w a + t
        else old r w a + (if ∃ b, r a b ∧ b ∈ I then t else 0) < direct r w a := by
  classical
  let R := attach r I C
  have oe (p : Option V → Prop) :
      (∃ o, p o) ↔ p none ∨ ∃ a : V, p (some a) := by
    constructor
    · rintro ⟨o, ho⟩
      cases o with
      | none => exact Or.inl ho
      | some a => exact Or.inr ⟨a, ho⟩
    · rintro (h | ⟨a, h⟩)
      · exact ⟨none, h⟩
      · exact ⟨some a, h⟩
  have f0 := split_sum (firstNeighbors R none) C w t
    (fun b => by simp [firstNeighbors, R, attach])
  have s0 := split_sum (secondNeighbors R none) (C.biUnion (firstNeighbors r) \ C) w t
    (fun b => by
      simp [secondNeighbors, firstNeighbors, R, attach, oe, Finset.mem_biUnion] <;> tauto)
  have nf0 : none ∉ firstNeighbors R none := by simp [firstNeighbors, R, attach]
  have ns0 : none ∉ secondNeighbors R none := by simp [secondNeighbors]
  rw [if_neg nf0, add_zero] at f0
  rw [if_neg ns0, add_zero] at s0
  have row (a : V) :
      ((secondNeighbors R (some a)).sum (weight w t) <
        (firstNeighbors R (some a)).sum (weight w t)) ↔
      if a ∈ I then enlarged r w C a < direct r w a + t
      else old r w a + (if ∃ b, r a b ∧ b ∈ I then t else 0) < direct r w a := by
    have ff := split_sum (firstNeighbors R (some a)) (firstNeighbors r a) w t
      (fun b => by simp [firstNeighbors, R, attach])
    have nf : none ∈ firstNeighbors R (some a) ↔ a ∈ I := by
      simp [firstNeighbors, R, attach]
    have ns : none ∈ secondNeighbors R (some a) ↔ a ∉ I ∧ ∃ b, r a b ∧ b ∈ I := by
      simp [secondNeighbors, R, attach, oe]
    by_cases ha : a ∈ I
    · have hac : a ∉ C := Finset.disjoint_left.mp dis ha
      have ss := split_sum (secondNeighbors R (some a))
        (secondNeighbors r a ∪ (C \ firstNeighbors r a)) w t (fun b => by
          by_cases eq : b = a
          · subst b
            simp [secondNeighbors, firstNeighbors, hac]
          · simp [secondNeighbors, firstNeighbors, R, attach, oe, ha, eq]
            constructor
            · rintro ⟨hn, hc | hp⟩
              · exact Or.inr ⟨hc, hn⟩
              · exact Or.inl ⟨hn, hp⟩
            · rintro (⟨hn, hp⟩ | ⟨hc, hn⟩)
              · exact ⟨hn, Or.inr hp⟩
              · exact ⟨hn, Or.inl hc⟩)
      simp [ff, ss, nf, ns, ha, enlarged, direct]
    · have ss := split_sum (secondNeighbors R (some a)) (secondNeighbors r a) w t
        (fun b => by simp [secondNeighbors, R, attach, oe, ha])
      simp [ff, ss, nf, ns, ha, old, direct]
  change (∀ o, (secondNeighbors R o).sum (weight w t) <
    (firstNeighbors R o).sum (weight w t)) ↔ _
  constructor
  · intro h
    exact ⟨by simpa only [s0, f0] using h none, fun a => (row a).mp (h _)⟩
  · rintro ⟨h0, h⟩ o
    cases o with
    | none => simpa only [s0, f0] using h0
    | some a => exact (row a).mpr (h a)

theorem weight_exists_iff (r : V → V → Prop) (w : V → ℕ) (C I : Finset V)
    (dis : Disjoint I C) :
    (∃ t : ℕ, 0 < t ∧ Strict (attach r I C) (weight w t)) ↔
      (C.biUnion (firstNeighbors r) \ C).sum w < C.sum w ∧ Closed r w C I := by
  classical
  constructor
  · rintro ⟨t, ht, h⟩
    obtain ⟨profit, rows⟩ := (tables r w C I t dis).mp h
    have bound {c : V} (hc : c ∈ I) : price r w C c ≤ t := by
      have hh := rows c
      rw [if_pos hc] at hh
      unfold price
      omega
    have exposed {a b : V} (ha : a ∉ I) (hab : r a b) (hb : b ∈ I) :
        old r w a + t < direct r w a := by
      have ex : ∃ j, r a j ∧ j ∈ I := ⟨b, hab, hb⟩
      simpa only [if_neg ha, if_pos ex] using rows a
    refine ⟨profit, ?_, ?_, ?_⟩
    · intro a hle
      by_contra hn
      have hh := rows a
      rw [if_neg hn] at hh
      omega
    · intro a b hab hb hle
      by_contra hn
      have hh := exposed hn hab hb
      omega
    · intro a b c hab hb hc hle
      by_contra hn
      have hh := exposed hn hab hb
      have hl := bound hc
      omega
  · rintro ⟨profit, seed, unit, carry⟩
    let B : Finset ℕ := insert 1 (I.image (price r w C))
    have h1 : 1 ∈ B := Finset.mem_insert_self _ _
    obtain ⟨t, htB, hm⟩ := Finset.exists_max_image B (fun n => n) ⟨1, h1⟩
    have ht : 1 ≤ t := hm 1 h1
    have bound {c : V} (hc : c ∈ I) : price r w C c ≤ t :=
      hm _ (Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨c, hc, rfl⟩)))
    refine ⟨t, by omega, (tables r w C I t dis).mpr ⟨profit, fun a => ?_⟩⟩
    by_cases ha : a ∈ I
    · rw [if_pos ha]
      have hh := bound ha
      unfold price at hh
      omega
    · rw [if_neg ha]
      by_cases he : ∃ b, r a b ∧ b ∈ I
      · rw [if_pos he]
        obtain ⟨b, hab, hb⟩ := he
        by_contra! hle
        rcases Finset.mem_insert.mp htB with eq | him
        · exact ha (unit a b hab hb (by simpa only [eq] using hle))
        · obtain ⟨c, hc, ec⟩ := Finset.mem_image.mp him
          exact ha (carry a b c hab hb hc (by simpa only [ec] using hle))
      · rw [if_neg he, add_zero]
        exact lt_of_not_ge fun h => ha (seed a h)

private theorem mem_required (r : V → V → Prop) (w : V → ℕ) (C : Finset V) (a : V) :
    a ∈ required r w C ↔ ∀ I : Finset V, Closed r w C I → a ∈ I := by
  simp [required]

private theorem required_closed (r : V → V → Prop) (w : V → ℕ) (C : Finset V) :
    Closed r w C (required r w C) := by
  let m := mem_required r w C
  refine ⟨fun a h => (m a).mpr fun I hi => hi.1 a h, ?_, ?_⟩
  · intro a b hab hb h
    exact (m a).mpr fun I hi => hi.2.1 a b hab ((m b).mp hb I hi) h
  · intro a b c hab hb hc h
    exact (m a).mpr fun I hi =>
      hi.2.2 a b c hab ((m b).mp hb I hi) ((m c).mp hc I hi) h

theorem extension_iff (r : V → V → Prop) (w : V → ℕ) (C : Finset V) :
    (∃ I : Finset V, Disjoint I C ∧ ∃ t : ℕ, 0 < t ∧ Strict (attach r I C) (weight w t)) ↔
      (C.biUnion (firstNeighbors r) \ C).sum w < C.sum w ∧ Disjoint (required r w C) C := by
  constructor
  · rintro ⟨I, dis, h⟩
    obtain ⟨profit, closed⟩ := (weight_exists_iff r w C I dis).mp h
    exact ⟨profit, Finset.disjoint_left.mpr fun a ha =>
      Finset.disjoint_left.mp dis ((mem_required r w C a).mp ha I closed)⟩
  · rintro ⟨profit, dis⟩
    exact ⟨required r w C, dis, (weight_exists_iff r w C _ dis).mpr
      ⟨profit, required_closed r w C⟩⟩

theorem notP_of_children {r : V → V → Prop} (hr : IsOriented r) (w : V → ℕ)
    (hw : ∀ a, 0 < w a) (C : Finset V)
    (profit : (C.biUnion (firstNeighbors r) \ C).sum w < C.sum w)
    (dis : Disjoint (required r w C) C) : ¬ P := by
  obtain ⟨I, hd, t, ht, bad⟩ := (extension_iff r w C).mpr ⟨profit, dis⟩
  have ori : IsOriented (attach r I C) := by
    constructor
    · intro a
      cases a with
      | none => simp [attach]
      | some a => exact hr.loopless a
    · intro a b
      cases a <;> cases b
      · simp [attach]
      · exact fun hc hi => Finset.disjoint_left.mp hd hi hc
      · exact fun hi hc => Finset.disjoint_left.mp hd hi hc
      · exact fun hab => hr.asymmetric hab
  have pos (a : Option V) : 0 < weight w t a := by
    cases a with
    | none => exact ht
    | some a => exact hw a
  exact Problem.notP_of_weighted_gap ori (weight w t) pos bad

end ForcedAttachment
```

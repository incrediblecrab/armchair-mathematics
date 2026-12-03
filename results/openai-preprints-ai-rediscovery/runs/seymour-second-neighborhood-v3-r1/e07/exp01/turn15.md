```lean
namespace Problem
namespace LinkedInsertions

def reaches {V : Type} (r : V → V → Prop) (i j : V) : Prop :=
  r i j ∨ ∃ k, r i k ∧ r k j

def missing {V : Type} (r : V → V → Prop) (u v : V) : Prop :=
  u ≠ v ∧ ¬ r u v ∧ ¬ r v u

theorem missing_swap {V : Type} {r : V → V → Prop} {u v : V}
    (h : missing r u v) : missing r v u := ⟨h.1.symm, h.2.2, h.2.1⟩

abbrev Pair {V : Type} (r : V → V → Prop) :=
  {p : V × V // missing r p.1 p.2}

def K {V : Type} (r : V → V → Prop) (u v k : V) : Prop :=
  r v k ∧ ¬ reaches r u k

def L {V : Type} (r : V → V → Prop) (u v l : V) : Prop :=
  r l u ∧ ¬ reaches r l v

-- A choice from each of the two K sets is itself a missing pair.
-- The analogous choices from the two L sets give a predecessor pair.
theorem next_missing {V : Type} {r : V → V → Prop} {u v a b : V}
    (ha : K r v u a) (hb : K r u v b) : missing r a b := by
  refine ⟨?_, fun hab => hb.2 (Or.inr ⟨a, ha.1, hab⟩),
    fun hba => ha.2 (Or.inr ⟨b, hb.1, hba⟩)⟩
  rintro rfl
  exact hb.2 (Or.inl ha.1)

theorem prev_missing {V : Type} {r : V → V → Prop} {u v a b : V}
    (ha : L r u v a) (hb : L r v u b) : missing r a b := by
  refine ⟨?_, fun hab => ha.2 (Or.inr ⟨b, hab, hb.1⟩),
    fun hba => hb.2 (Or.inr ⟨a, hba, ha.1⟩)⟩
  rintro rfl
  exact ha.2 (Or.inl hb.1)

section
variable {V : Type} {r : V → V → Prop}
variable (k : V → V → V)
variable (hk : ∀ u v, missing r u v → ∀ z, K r u v z ↔ z = k u v)

def next (e : Pair r) : Pair r :=
  ⟨(k e.val.2 e.val.1, k e.val.1 e.val.2),
    next_missing ((hk _ _ (missing_swap e.property) _).mpr rfl)
      ((hk _ _ e.property _).mpr rfl)⟩

theorem next_eq_iff (d e : Pair r) :
    next k hk d = e ↔ L r e.val.1 e.val.2 d.val.1 ∧ L r e.val.2 e.val.1 d.val.2 := by
  constructor
  · rintro rfl
    have ha := (hk _ _ (missing_swap d.property) _).mpr (Eq.refl (k d.val.2 d.val.1))
    have hb := (hk _ _ d.property _).mpr (Eq.refl (k d.val.1 d.val.2))
    exact ⟨⟨ha.1, hb.2⟩, ⟨hb.1, ha.2⟩⟩
  · rintro ⟨ha, hb⟩
    apply Subtype.ext
    apply Prod.ext
    · exact ((hk _ _ (missing_swap d.property) _).mp ⟨ha.1, hb.2⟩).symm
    · exact ((hk _ _ d.property _).mp ⟨hb.1, ha.2⟩).symm

-- No singleton assumption on L: nonemptiness alone forces singleton L
-- globally when K is singleton. Every ordered pair then lies on a cycle.
theorem permutation_of_nonempty_L [Fintype V]
    (hl : ∀ u v, missing r u v → ∃ z, L r u v z) :
    Function.Bijective (next k hk) ∧
      ∀ u v, missing r u v → ∃! z, L r u v z := by
  classical
  have hs : Function.Surjective (next k hk) := by
    intro e
    obtain ⟨a, ha⟩ := hl _ _ e.property
    obtain ⟨b, hb⟩ := hl _ _ (missing_swap e.property)
    exact ⟨⟨(a,b), prev_missing ha hb⟩, (next_eq_iff k hk _ e).mpr ⟨ha,hb⟩⟩
  have hi : Function.Injective (next k hk) := Finite.injective_iff_surjective.mpr hs
  refine ⟨⟨hi,hs⟩, ?_⟩
  intro u v huv
  obtain ⟨a, ha⟩ := hl u v huv
  obtain ⟨b, hb⟩ := hl v u (missing_swap huv)
  refine ⟨a, ha, fun z hz => ?_⟩
  let e : Pair r := ⟨(u,v), huv⟩
  let p : Pair r := ⟨(a,b), prev_missing ha hb⟩
  let q : Pair r := ⟨(z,b), prev_missing hz hb⟩
  have hp : next k hk p = e := (next_eq_iff k hk p e).mpr ⟨ha,hb⟩
  have hq : next k hk q = e := (next_eq_iff k hk q e).mpr ⟨hz,hb⟩
  exact congrArg (fun d : Pair r => d.val.1) (hi (hq.trans hp.symm))

-- The two refit denominators at consecutive missing pairs share a factor
-- parameter: B[K_e,u_e] is exactly B[v_next,L_next], for the SAME B.
theorem shared_entry (l : V → V → V)
    (hl : ∀ u v, missing r u v → ∀ z, L r u v z ↔ z = l u v)
    (B : V → V → ℚ) (e : Pair r) :
    let d := next k hk e
    B (k e.val.1 e.val.2) e.val.1 = B d.val.2 (l d.val.1 d.val.2) := by
  let d := next k hk e
  have h := ((next_eq_iff k hk e d).mp rfl).1
  have he := (hl _ _ d.property _).mp h
  change B d.val.2 e.val.1 = B d.val.2 (l d.val.1 d.val.2)
  exact congrArg (B d.val.2) he

end
end LinkedInsertions
end Problem
```

import Mathlib

namespace Problem

structure IsOriented {V : Type} (r : V → V → Prop) : Prop where
  loopless : ∀ v, ¬ r v v
  asymmetric : ∀ {u v}, r u v → ¬ r v u

noncomputable def firstNeighbors {V : Type} [Fintype V] (r : V → V → Prop) (v : V) :
    Finset V := by
  classical
  exact Finset.univ.filter (r v)

noncomputable def secondNeighbors {V : Type} [Fintype V] (r : V → V → Prop) (v : V) :
    Finset V := by
  classical
  exact Finset.univ.filter (fun w =>
    w ≠ v ∧ ¬ r v w ∧ ∃ u, r v u ∧ r u w)

def P : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (r : V → V → Prop), IsOriented r →
    ∃ v, (firstNeighbors r v).card ≤ (secondNeighbors r v).card


namespace VertexDeletion

attribute [local instance] Classical.propDecidable

abbrev Rest {V : Type} (x : V) := {u : V // u ≠ x}

abbrev restrict {V : Type} (r : V → V → Prop) (x : V)
    (u w : Rest x) : Prop := r u.val w.val

def incl {V : Type} (x : V) : Rest x ↪ V :=
  ⟨Subtype.val, Subtype.val_injective⟩

theorem mem_first {V : Type} [Fintype V] {r : V → V → Prop} {v w : V} :
    w ∈ firstNeighbors r v ↔ r v w := by
  simp [firstNeighbors]

theorem mem_second {V : Type} [Fintype V] {r : V → V → Prop} {v w : V} :
    w ∈ secondNeighbors r v ↔ w ≠ v ∧ ¬ r v w ∧ ∃ u, r v u ∧ r u w := by
  simp [secondNeighbors]

theorem map_first {V : Type} [Fintype V] (r : V → V → Prop) (x : V) (v : Rest x) :
    (firstNeighbors (restrict r x) v).map (incl x) = (firstNeighbors r v.val).erase x := by
  ext w
  constructor
  · intro hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hw
    have he := (mem_first (r := restrict r x) (v := v) (w := u)).mp hu
    exact Finset.mem_erase.mpr ⟨u.property, mem_first.mpr he⟩
  · intro hw
    obtain ⟨hne, hu⟩ := Finset.mem_erase.mp hw
    have he := (mem_first (r := r) (v := v.val) (w := w)).mp hu
    exact Finset.mem_map.mpr ⟨⟨w, hne⟩, mem_first.mpr he, rfl⟩

theorem map_second_subset {V : Type} [Fintype V] (r : V → V → Prop) (x : V)
    (v : Rest x) :
    (secondNeighbors (restrict r x) v).map (incl x) ⊆ secondNeighbors r v.val := by
  intro w hw
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hw
  obtain ⟨hne, hn, z, hvz, hzu⟩ := mem_second.mp hu
  exact mem_second.mpr ⟨fun e => hne (Subtype.ext e), hn, z.val, hvz, hzu⟩

structure Marked {V : Type} [Fintype V] (r : V → V → Prop) (v x : V) : Prop where
  edge : r v x
  tight : (firstNeighbors r v).card = (secondNeighbors r v).card + 1
  keeps : ∀ w ∈ secondNeighbors r v, ∃ u, u ≠ x ∧ r v u ∧ r u w

theorem deletion_rigidity {V : Type} [Fintype V] (r : V → V → Prop) (x : V)
    (v : Rest x) (hb : (secondNeighbors r v.val).card < (firstNeighbors r v.val).card)
    (hg : (firstNeighbors (restrict r x) v).card ≤ (secondNeighbors (restrict r x) v).card) :
    Marked r v.val x ∧
      (secondNeighbors (restrict r x) v).map (incl x) = secondNeighbors r v.val := by
  have hf := congrArg Finset.card (map_first r x v)
  rw [Finset.card_map] at hf
  have hsub := map_second_subset r x v
  have hs := Finset.card_le_card hsub
  rw [Finset.card_map] at hs
  have hx : x ∈ firstNeighbors r v.val := by
    by_contra hn
    have he : (firstNeighbors (restrict r x) v).card = (firstNeighbors r v.val).card := by
      simpa [hn] using hf
    omega
  have hsucc := Finset.card_erase_add_one hx
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_map]; omega)
  refine ⟨⟨mem_first.mp hx, by omega, ?_⟩, heq⟩
  intro w hw
  rw [← heq] at hw
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hw
  obtain ⟨_, _, z, hvz, hzu⟩ := mem_second.mp hu
  exact ⟨z.val, z.property, hvz, hzu⟩

theorem marked_incoming {V : Type} [Fintype V] (r : V → V → Prop) (hr : IsOriented r)
    (hbad : ∀ v, (secondNeighbors r v).card < (firstNeighbors r v).card)
    (hmin : ∀ (W : Type) [Fintype W] [Nonempty W], Fintype.card W < Fintype.card V →
      ∀ s : W → W → Prop, IsOriented s →
        ∃ w, (firstNeighbors s w).card ≤ (secondNeighbors s w).card)
    (x : V) : ∃ v, Marked r v x := by
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (hbad x))
  have hne : y ≠ x := by
    intro e
    have he : r x y := mem_first.mp hy
    rw [e] at he
    exact hr.loopless x he
  let _ : Nonempty (Rest x) := ⟨⟨y, hne⟩⟩
  have hlt : Fintype.card (Rest x) < Fintype.card V := by
    calc
      Fintype.card (Rest x) = ((Finset.univ : Finset (Rest x)).map (incl x)).card := by simp
      _ < (Finset.univ : Finset V).card := by
        apply Finset.card_lt_card
        apply lt_of_le_of_ne (Finset.subset_univ _)
        intro e
        have hx : x ∈ (Finset.univ : Finset (Rest x)).map (incl x) := e.symm ▸ Finset.mem_univ x
        obtain ⟨u, _, hu⟩ := Finset.mem_map.mp hx
        exact u.property hu
      _ = Fintype.card V := rfl
  have ho : IsOriented (restrict r x) :=
    ⟨fun u => hr.loopless u.val, fun {_ _} h => hr.asymmetric h⟩
  obtain ⟨v, hg⟩ := hmin (Rest x) hlt (restrict r x) ho
  exact ⟨v.val, (deletion_rigidity r x v (hbad v.val) hg).1⟩

theorem marked_cycle {V : Type} [Fintype V] [Nonempty V]
    (r : V → V → Prop) (hr : IsOriented r) (incoming : ∀ x, ∃ v, Marked r v x) :
    ∃ (k : ℕ) (c : ℕ → V), 3 ≤ k ∧ c k = c 0 ∧
      (∀ a b, a < b → b < k → c a ≠ c b) ∧
      ∀ t, t < k → Marked r (c (t + 1)) (c t) := by
  classical
  choose p hp using incoming
  let o : ℕ → V := Nat.rec (motive := fun _ => V) (Classical.choice ‹Nonempty V›)
    (fun _ v => p v)
  have ho (n : ℕ) : Marked r (o (n + 1)) (o n) := hp (o n)
  let repeats (j : ℕ) : Prop := ∃ i : ℕ, i < j ∧ o j = o i
  have hd : ∃ j : ℕ, repeats j := by
    by_contra hn
    have hinj : Function.Injective (fun a : Fin (Fintype.card V + 1) => o a.val) := by
      intro a b hab
      apply Fin.ext
      rcases lt_trichotomy a.val b.val with h | h | h
      · exact False.elim (hn ⟨_, _, h, hab.symm⟩)
      · exact h
      · exact False.elim (hn ⟨_, _, h, hab⟩)
    have hcard := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_fin] at hcard
    omega
  have least (n : ℕ) : repeats n → ∃ j : ℕ, repeats j ∧ ∀ b < j, ¬ repeats b := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      rcases Classical.em (∃ b : ℕ, b < n ∧ repeats b) with hex | hnone
      · obtain ⟨b, hb, hrep⟩ := hex
        exact ih b hb hrep
      · exact ⟨n, hn, fun b hb hrep => hnone ⟨b, hb, hrep⟩⟩
  obtain ⟨n, hn⟩ := hd
  obtain ⟨j, ⟨i, hij, heq⟩, hleast⟩ := least n hn
  let k := j - i
  have hpos : 0 < k := by dsimp [k]; omega
  have hj : i + k = j := by dsimp [k]; omega
  let c : ℕ → V := fun t => o (i + t)
  have hc (t : ℕ) : Marked r (c (t + 1)) (c t) := ho (i + t)
  have hclose : c k = c 0 := by
    change o (i + k) = o i
    rw [hj]
    exact heq
  have hlen : 3 ≤ k := by
    by_contra h
    have he0 : r (c 1) (c 0) := (hc 0).edge
    rcases (show k = 1 ∨ k = 2 by omega) with hk | hk
    · rw [hk] at hclose
      rw [hclose] at he0
      exact hr.loopless (c 0) he0
    · rw [hk] at hclose
      have he1 : r (c 2) (c 1) := (hc 1).edge
      rw [hclose] at he1
      exact hr.asymmetric he0 he1
  refine ⟨k, c, hlen, hclose, ?_, fun t _ => hc t⟩
  intro a b hab hbk he
  exact hleast (i + b) (by omega) ⟨i + a, by omega, he.symm⟩

theorem marked_branches {V : Type} [Fintype V] {r : V → V → Prop}
    (hr : IsOriented r) {v x : V} (hm : Marked r v x)
    (hd : (firstNeighbors r v).card ≤ (firstNeighbors r x).card) :
    ∃ y, y ≠ x ∧ Marked r v y := by
  classical
  have hx : x ∈ firstNeighbors r v := mem_first.mpr hm.edge
  have hsize := Finset.card_erase_add_one hx
  have hout : ∃ w ∈ firstNeighbors r x, w ∉ (firstNeighbors r v).erase x := by
    by_contra hn
    have hsub : firstNeighbors r x ⊆ (firstNeighbors r v).erase x := by
      intro w hw
      by_contra he
      exact hn ⟨w, hw, he⟩
    have h := Finset.card_le_card hsub
    omega
  obtain ⟨w, hwx, hwn⟩ := hout
  have hxw : r x w := mem_first.mp hwx
  have hne : w ≠ x := by
    intro he
    rw [he] at hxw
    exact hr.loopless x hxw
  have hw : w ∈ secondNeighbors r v := by
    apply mem_second.mpr
    refine ⟨?_, fun he => hwn (Finset.mem_erase.mpr ⟨hne, mem_first.mpr he⟩), x, hm.edge, hxw⟩
    intro he
    rw [he] at hxw
    exact hr.asymmetric hm.edge hxw
  by_contra hn
  let A := (firstNeighbors r v).erase x
  let B := (secondNeighbors r v).erase w
  have priv (y : A) : ∃ t : B, ∀ z, r v z → r z t.val → z = y.val := by
    have hy : y.val ≠ x ∧ y.val ∈ firstNeighbors r v := Finset.mem_erase.mp y.property
    have hp : ∃ t ∈ secondNeighbors r v, ¬ ∃ z, z ≠ y.val ∧ r v z ∧ r z t := by
      by_contra none
      apply hn
      refine ⟨y.val, hy.1, mem_first.mp hy.2, hm.tight, ?_⟩
      intro t ht
      by_contra noWitness
      exact none ⟨t, ht, noWitness⟩
    obtain ⟨t, ht, hu⟩ := hp
    have htne : t ≠ w := by
      intro et
      apply hu
      exact ⟨x, Ne.symm hy.1, hm.edge, et.symm ▸ hxw⟩
    refine ⟨⟨t, Finset.mem_erase.mpr ⟨htne, ht⟩⟩, ?_⟩
    intro z hvz hzt
    by_contra he
    exact hu ⟨z, he, hvz, hzt⟩
  choose f hf using priv
  have hinj : Function.Injective f := by
    intro a b hab
    have ht : (f a).val ∈ secondNeighbors r v := (Finset.mem_erase.mp (f a).property).2
    obtain ⟨_, _, z, hvz, hzt⟩ := mem_second.mp ht
    have hzt' : r z (f b).val := by rw [← hab]; exact hzt
    exact Subtype.ext ((hf a z hvz hzt).symm.trans (hf b z hvz hzt'))
  have hc := Fintype.card_le_of_injective f hinj
  have hc' : A.card ≤ B.card := by simpa only [Fintype.card_coe] using hc
  change ((firstNeighbors r v).erase x).card ≤ ((secondNeighbors r v).erase w).card at hc'
  have hs := Finset.card_erase_add_one hw
  have hg := hm.tight
  omega

theorem cycle_branches {V : Type} [Fintype V] {r : V → V → Prop}
    (hr : IsOriented r) (k : ℕ) (c : ℕ → V) (hk : 0 < k) (hclose : c k = c 0)
    (hc : ∀ t, t < k → Marked r (c (t + 1)) (c t)) :
    ∃ t < k, ∃ y, y ≠ c t ∧ Marked r (c (t + 1)) y := by
  classical
  by_contra hn
  let d (t : ℕ) := (firstNeighbors r (c t)).card
  have hs (t : ℕ) (ht : t < k) : d t < d (t + 1) := by
    apply lt_of_not_ge
    intro h
    exact hn ⟨t, ht, marked_branches hr (hc t ht) h⟩
  have hg (t : ℕ) : t ≤ k → d 0 + t ≤ d t := by
    induction t with
    | zero => intro _; omega
    | succ t ih =>
      intro ht
      have h := hs t (by omega)
      have h' := ih (by omega)
      omega
  have h := hg k (by omega)
  have he : d k = d 0 := by dsimp [d]; rw [hclose]
  omega

end VertexDeletion



end Problem

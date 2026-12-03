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


open scoped Pointwise

namespace TwoOrbit

noncomputable def fiber {G : Type} [Fintype G] (T : Finset (Bool × G)) (i : Bool) :
    Finset G := by
  classical
  exact Finset.univ.filter fun a => (i, a) ∈ T

@[simp] theorem mem_fiber {G : Type} [Fintype G] {T : Finset (Bool × G)}
    {i : Bool} {a : G} : a ∈ fiber T i ↔ (i, a) ∈ T := by
  classical
  simp [fiber]

theorem card_layers {G : Type} [Fintype G] (T : Finset (Bool × G)) (i : Bool) :
    T.card = (fiber T i).card + (fiber T (!i)).card := by
  classical
  let e (j : Bool) : G ↪ Bool × G := ⟨Prod.mk j, fun _ _ h => congrArg Prod.snd h⟩
  have heval (j : Bool) (a : G) : e j a = (j, a) := rfl
  have hd : Disjoint ((fiber T i).map (e i)) ((fiber T (!i)).map (e (!i))) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨v, _, eq⟩ := Finset.mem_map.mp hz'
    have h := congrArg Prod.fst eq
    change (!i) = i at h
    cases i <;> contradiction
  have he : T = ((fiber T i).map (e i)) ∪ ((fiber T (!i)).map (e (!i))) := by
    ext ⟨j, a⟩
    cases i <;> cases j <;> simp [Finset.mem_map, heval]
  simpa only [Finset.card_union_of_disjoint hd, Finset.card_map] using
    congrArg Finset.card he

theorem opposite_bound {p : ℕ} [Fact p.Prime] (U W : Finset (ZMod p))
    (h : ∀ a ∈ U, -a ∉ W) : U.card + W.card ≤ p := by
  classical
  have hd : Disjoint U (-W) :=
    Finset.disjoint_left.mpr fun a ha hb => h a ha (by simpa using hb)
  simpa [Finset.card_union_of_disjoint hd, ZMod.card] using
    (Finset.card_le_univ (U ∪ -W))

set_option maxHeartbeats 800000 in
theorem count_layers {p : ℕ} [Fact p.Prime] (S X Y H K : Finset (ZMod p))
    (h0 : 0 ∉ S) (hs : ∀ a ∈ S, -a ∉ S) (hc : ∀ a ∈ X, -a ∉ Y)
    (hxy : X.card ≤ Y.card)
    (hhome : (insert 0 S) + (insert 0 S) ⊆ H)
    (hreturn : insert 0 (X + Y) ⊆ H)
    (hmixed : (insert 0 S) + X ⊆ K) :
    1 + 2 * (S.card + X.card) ≤ H.card + K.card := by
  classical
  let A := insert (0 : ZMod p) S
  have hA : A.card = S.card + 1 := Finset.card_insert_of_notMem h0
  have hAn : A.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  have hsp : S.card + A.card ≤ p := by
    apply opposite_bound
    intro a ha hn
    rcases Finset.mem_insert.mp hn with he | he
    · have he' : a = 0 := by simpa using he
      exact h0 (he' ▸ ha)
    · exact hs a ha he
  have hxp := opposite_bound X Y hc
  have hp : p.Prime := Fact.out
  have hHH : min p (A.card + A.card - 1) ≤ H.card :=
    (ZMod.cauchy_davenport hp hAn hAn).trans (Finset.card_le_card hhome)
  rw [min_eq_right (by omega : A.card + A.card - 1 ≤ p)] at hHH
  by_cases hx : X.Nonempty
  · have hxpos := Finset.card_pos.mpr hx
    have hy : Y.Nonempty := Finset.card_pos.mp (by omega)
    have hz : (0 : ZMod p) ∉ X + Y := by
      intro h
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.mp h
      have he : b = -a := calc
        b = -a + (a + b) := by abel
        _ = -a := by rw [hab, add_zero]
      exact hc a ha (he ▸ hb)
    have hret := Finset.card_le_card hreturn
    rw [Finset.card_insert_of_notMem hz] at hret
    have hsum := ZMod.cauchy_davenport hp hx hy
    rw [min_eq_right (by omega : X.card + Y.card - 1 ≤ p)] at hsum
    have hK : min p (A.card + X.card - 1) ≤ K.card :=
      (ZMod.cauchy_davenport hp hAn hx).trans (Finset.card_le_card hmixed)
    rw [min_eq_right (by omega : A.card + X.card - 1 ≤ p)] at hK
    by_cases h : X.card ≤ S.card <;> omega
  · have hxzero : X.card = 0 := by
      by_contra h
      exact hx (Finset.card_pos.mp (by omega))
    omega

noncomputable def ball {V : Type} [Fintype V] (r : V → V → Prop) (v : V) :
    Finset V := by
  classical
  exact ({v} ∪ firstNeighbors r v) ∪ secondNeighbors r v

theorem mem_ball {V : Type} [Fintype V] {r : V → V → Prop} {v w : V} :
    w ∈ ball r v ↔ w = v ∨ r v w ∨ ∃ u, r v u ∧ r u w := by
  classical
  simp only [ball, Finset.mem_union, Finset.mem_singleton, firstNeighbors, secondNeighbors,
    Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

theorem in_ball_via {V : Type} [Fintype V] {r : V → V → Prop} {v u w : V}
    (hu : u = v ∨ r v u) (hw : w = u ∨ r u w) : w ∈ ball r v := by
  apply mem_ball.mpr
  rcases hw with he | hw
  · rw [he]
    exact hu.elim Or.inl (fun h => Or.inr (Or.inl h))
  · rcases hu with he | hu
    · exact Or.inr (Or.inl (he ▸ hw))
    · exact Or.inr (Or.inr ⟨u, hu, hw⟩)

theorem ball_card_le {V : Type} [Fintype V] (r : V → V → Prop) (v : V) :
    (ball r v).card ≤ 1 + (firstNeighbors r v).card + (secondNeighbors r v).card := by
  classical
  have h := Finset.card_union_le ({v} ∪ firstNeighbors r v) (secondNeighbors r v)
  have k := Finset.card_union_le ({v} : Finset V) (firstNeighbors r v)
  simp only [Finset.card_singleton] at k
  unfold ball
  omega

noncomputable def offsets {G : Type} [Fintype G] [Zero G]
    (r : Bool × G → Bool × G → Prop) (i j : Bool) : Finset G :=
  fiber (firstNeighbors r (i, 0)) j

@[simp] theorem mem_offsets {G : Type} [Fintype G] [Zero G]
    {r : Bool × G → Bool × G → Prop} {i j : Bool} {b : G} :
    b ∈ offsets r i j ↔ r (i, 0) (j, b) := by
  classical
  simp [offsets, firstNeighbors]

set_option maxHeartbeats 800000 in
theorem prime_two_orbits {p : ℕ} [Fact p.Prime]
    (r : Bool × ZMod p → Bool × ZMod p → Prop) (hr : IsOriented r)
    (ht : ∀ (j k : Bool) (a b t : ZMod p),
      r (j, a) (k, b) → r (j, a + t) (k, b + t)) :
    ∃ v, (firstNeighbors r v).card ≤ (secondNeighbors r v).card := by
  classical
  have shift {j k : Bool} {a b : ZMod p} (h : b ∈ offsets r j k) :
      r (j, a) (k, a + b) := by
    simpa only [zero_add, add_comm b a] using ht j k 0 b a (mem_offsets.mp h)
  have skew (j k : Bool) : ∀ a ∈ offsets r j k, -a ∉ offsets r k j := by
    intro a ha hn
    apply hr.asymmetric (mem_offsets.mp ha)
    simpa using shift (a := a) hn
  have chooseLayer : ∃ i : Bool, (offsets r i (!i)).card ≤ (offsets r (!i) i).card := by
    rcases le_total (offsets r false true).card (offsets r true false).card with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  obtain ⟨i, hi⟩ := chooseLayer
  let S := offsets r i i
  let X := offsets r i (!i)
  let Y := offsets r (!i) i
  let v : Bool × ZMod p := (i, 0)
  let B := ball r v
  let H := fiber B i
  let K := fiber B (!i)
  have h0 : (0 : ZMod p) ∉ S := fun h => hr.loopless (i, 0) (mem_offsets.mp h)
  have internal (a : ZMod p) {b : ZMod p} (hb : b ∈ insert 0 S) :
      (i, a + b) = (i, a) ∨ r (i, a) (i, a + b) := by
    rcases Finset.mem_insert.mp hb with rfl | hb
    · simp
    · exact Or.inr (shift (a := a) hb)
  have initial {a : ZMod p} (ha : a ∈ insert 0 S) :
      (i, a) = v ∨ r v (i, a) := by
    simpa [v] using internal 0 ha
  have hhome : (insert 0 S) + (insert 0 S) ⊆ H := by
    intro w hw
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hw
    exact mem_fiber.mpr (in_ball_via (initial ha) (internal a hb))
  have hreturn : insert 0 (X + Y) ⊆ H := by
    intro w hw
    apply mem_fiber.mpr
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact mem_ball.mpr (Or.inl rfl)
    · obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hw
      exact in_ball_via (u := (!i, a)) (Or.inr (mem_offsets.mp ha))
        (Or.inr (shift (a := a) hb))
  have hmixed : (insert 0 S) + X ⊆ K := by
    intro w hw
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hw
    exact mem_fiber.mpr (in_ball_via (initial ha) (Or.inr (shift (a := a) hb)))
  have hg := count_layers S X Y H K h0 (skew i i) (skew i (!i)) hi hhome hreturn hmixed
  have hl : B.card = H.card + K.card := card_layers B i
  have hfirst : (firstNeighbors r v).card = S.card + X.card := card_layers _ i
  have hu : B.card ≤ 1 + (firstNeighbors r v).card + (secondNeighbors r v).card :=
    ball_card_le r v
  exact ⟨v, by omega⟩

end TwoOrbit



end Problem

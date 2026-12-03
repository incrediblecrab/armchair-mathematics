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


-- from e01/library/l00
namespace Problem

noncomputable def signedNeighbor {V : Type} [Fintype V]
    (r : V → V → Prop) (i j : V) : ℤ := by
  classical
  exact (if j ∈ firstNeighbors r i then 1 else 0) -
    (if j ∈ secondNeighbors r i then 1 else 0)

theorem signedNeighbor_row {V : Type} [Fintype V]
    (r : V → V → Prop) (i : V) :
    (∑ j, signedNeighbor r i j) =
      ((firstNeighbors r i).card : ℤ) - (secondNeighbors r i).card := by
  classical
  have hf (s : Finset V) : Finset.univ.filter (fun j => j ∈ s) = s := by
    ext j
    simp
  simp only [signedNeighbor, Finset.sum_sub_distrib, ← Finset.sum_filter,
    hf, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem secondNeighbors_pullback {V W : Type} [Fintype V] [Fintype W]
    {r : V → V → Prop} (h : IsOriented r) {p : W → V}
    (hp : Function.Surjective p) (a b : W) :
    b ∈ secondNeighbors (fun u v => r (p u) (p v)) a ↔
      p b ∈ secondNeighbors r (p a) := by
  classical
  simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, hab, c, hac, hcb⟩
    refine ⟨?_, hab, p c, hac, hcb⟩
    intro he
    exact h.asymmetric hac (by simpa only [he] using hcb)
  · rintro ⟨hne, hab, k, hak, hkb⟩
    obtain ⟨c, rfl⟩ := hp k
    exact ⟨fun he => hne (congrArg p he), hab, c, hak, hkb⟩

theorem good_of_blowup_dual {V W : Type} [Fintype V] [Fintype W]
    {r : V → V → Prop} (h : IsOriented r) {p : W → V}
    (hp : Function.Surjective p) (y : V → ℤ)
    (hy : ∀ i, 0 ≤ y i) (hpos : ∃ i, 0 < y i)
    (hd : ∀ j, (∑ i, y i * signedNeighbor r i j) ≤ 0) :
    ∃ a : W,
      (firstNeighbors (fun u v => r (p u) (p v)) a).card ≤
      (secondNeighbors (fun u v => r (p u) (p v)) a).card := by
  classical
  let R : W → W → Prop := fun u v => r (p u) (p v)
  change ∃ a, (firstNeighbors R a).card ≤ (secondNeighbors R a).card
  by_contra! hbad
  have gaps (i : V) : 0 < ∑ b : W, signedNeighbor r i (p b) := by
    obtain ⟨a, rfl⟩ := hp i
    have e (b : W) : signedNeighbor R a b = signedNeighbor r (p a) (p b) := by
      simp only [R, signedNeighbor, secondNeighbors_pullback h hp a b,
        firstNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
    simp_rw [← e]
    rw [signedNeighbor_row]
    exact sub_pos.mpr (by exact_mod_cast hbad a)
  obtain ⟨i, hi⟩ := hpos
  have hsum : 0 < ∑ j : V, y j * (∑ b : W, signedNeighbor r j (p b)) :=
    Finset.sum_pos' (fun j _ => mul_nonneg (hy j) (gaps j).le)
      ⟨i, Finset.mem_univ _, mul_pos hi (gaps i)⟩
  simp_rw [Finset.mul_sum] at hsum
  rw [Finset.sum_comm] at hsum
  exact (not_lt_of_ge (Finset.sum_nonpos (fun b _ => hd (p b)))) hsum

end Problem

-- from e01/library/l01
namespace Problem

theorem clone_cardinalities {V : Type} [Fintype V] {r : V → V → Prop}
    (hr : IsOriented r) (x : V → ℕ) (hx : ∀ i, 0 < x i)
    (a : Σ i : V, Fin (x i)) :
    let R := fun b c : (Σ i : V, Fin (x i)) => r b.1 c.1
    (firstNeighbors R a).card = (firstNeighbors r a.1).sum x ∧
    (secondNeighbors R a).card = (secondNeighbors r a.1).sum x := by
  classical
  let R := fun b c : (Σ i : V, Fin (x i)) => r b.1 c.1
  let blocks (s : Finset V) := s.sigma fun i => (Finset.univ : Finset (Fin (x i)))
  change (firstNeighbors R a).card = _ ∧ (secondNeighbors R a).card = _
  have count (s : Finset V) : (blocks s).card = s.sum x := by
    simp [blocks, Finset.card_sigma]
  have ef : firstNeighbors R a = blocks (firstNeighbors r a.1) := by
    apply Finset.ext
    rintro ⟨j, k⟩
    simp [firstNeighbors, blocks, R]
  have es : secondNeighbors R a = blocks (secondNeighbors r a.1) := by
    apply Finset.ext
    rintro ⟨j, k⟩
    simp only [blocks, Finset.mem_sigma, secondNeighbors, Finset.mem_filter,
      Finset.mem_univ, true_and, and_true, R]
    constructor
    · rintro ⟨_, hn, b, hab, hbj⟩
      refine ⟨?_, hn, b.1, hab, hbj⟩
      intro he
      exact hr.asymmetric hab (by simpa only [he] using hbj)
    · rintro ⟨hne, hn, i, hai, hij⟩
      exact ⟨fun he => hne (congrArg (fun b : (Σ j : V, Fin (x j)) => b.1) he),
        hn, ⟨i, ⟨0, hx i⟩⟩, hai, hij⟩
  rw [ef, es]
  exact ⟨count _, count _⟩

theorem P_iff_positive_weights :
    P ↔ ∀ (V : Type) [Fintype V] [Nonempty V] (r : V → V → Prop),
      IsOriented r → ∀ x : V → ℕ, (∀ i, 0 < x i) →
      ∃ i, (firstNeighbors r i).sum x ≤ (secondNeighbors r i).sum x := by
  classical
  constructor
  · intro hp V _ _ r hr x hx
    let W := Σ i : V, Fin (x i)
    let p : W → V := fun b => b.1
    let R : W → W → Prop := fun b c => r (p b) (p c)
    letI : Nonempty W := ⟨⟨Classical.choice ‹Nonempty V›, ⟨0, hx _⟩⟩⟩
    have hR : IsOriented R :=
      ⟨fun b => hr.loopless (p b), fun {_ _} hbc => hr.asymmetric hbc⟩
    obtain ⟨a, ha⟩ := hp W R hR
    obtain ⟨ef, es⟩ := clone_cardinalities hr x hx a
    refine ⟨p a, ?_⟩
    calc
      _ = (firstNeighbors R a).card := ef.symm
      _ ≤ (secondNeighbors R a).card := ha
      _ = _ := es
  · intro hw V _ _ r hr
    obtain ⟨i, hi⟩ := hw V r hr (fun _ => 1) (fun _ => by decide)
    exact ⟨i, by simpa [Finset.sum_const] using hi⟩

theorem notP_of_weighted_gap {V : Type} [Fintype V] [Nonempty V]
    {r : V → V → Prop} (hr : IsOriented r) (x : V → ℕ)
    (hx : ∀ i, 0 < x i)
    (hgap : ∀ i, (secondNeighbors r i).sum x < (firstNeighbors r i).sum x) :
    ¬ P := by
  intro hp
  obtain ⟨i, hi⟩ := P_iff_positive_weights.mp hp V r hr x hx
  exact (not_lt_of_ge hi) (hgap i)

end Problem

-- from e02/library/l00
namespace HallPaley

abbrev X := Fin 10

def r (a b : X) : Prop :=
  (b.val + 11 - a.val) % 11 ∈ ({1, 3, 4, 5, 9} : Finset ℕ)

instance (a b : X) : Decidable (r a b) := by
  unfold r
  infer_instance

def F (v : X) : Finset X := Finset.univ.filter (r v)

def ball (U : Finset X) : Finset X := U ∪ U.biUnion F

def H : Finset X := {0, 2, 3, 4, 8}

def tri : Finset X := {0, 3, 8}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem strict_hall :
    ∀ v ∈ H, ∀ U ∈ (F v).powerset, U.Nonempty → U ≠ F v →
      2 * U.card < (ball U).card := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cycle_data :
    r 0 3 ∧ r 3 8 ∧ r 8 0 ∧ tri ⊆ H ∧
    (∀ v ∈ H, ∀ x ∈ F v, ball ((F v).erase x) = ball (F v)) ∧
    (∀ w : X, ∃ v ∈ H, w ∈ F v) ∧
    (2 ∈ H \ tri ∧ 2 * ((F 2) \ tri).card ≤ ((ball ((F 2) \ tri)) \ tri).card) := by
  decide

end HallPaley

namespace ThreeLayerPilot

open _root_.Problem.Problem

private theorem secSpec {V : Type} [Fintype V] (r : V → V → Prop) (u z : V) :
    z ∈ secondNeighbors r u ↔ z ≠ u ∧ ¬ r u z ∧ ∃ v, r u v ∧ r v z := by
  classical
  simp [secondNeighbors]

private theorem columnEq {V : Type} [Fintype V] (r : V → V → Prop) (z : V)
    (s t : Finset V) (hs : ∀ u, z ∈ firstNeighbors r u ↔ u ∈ s)
    (ht : ∀ u, z ∈ secondNeighbors r u ↔ u ∈ t) :
    (∑ u, signedNeighbor r u z) = (s.card : ℤ) - t.card := by
  classical
  have h (u : V) : signedNeighbor r u z =
      (if u ∈ s then (1 : ℤ) else 0) - (if u ∈ t then 1 else 0) := by
    simp only [signedNeighbor, hs u, ht u]
  have filt (f : Finset V) : Finset.univ.filter (fun u => u ∈ f) = f := by
    ext u
    simp
  simp_rw [h]
  simp only [Finset.sum_sub_distrib, ← Finset.sum_filter, filt,
    Finset.sum_const, nsmul_eq_mul, mul_one]

inductive Layer where
  | A | B | C
  deriving DecidableEq

open Layer

instance : Fintype Layer where
  elems := {A, B, C}
  complete l := by cases l <;> simp

structure Diagram (X : Type) where
  a : X → X
  b : X → X
  c : X → X
  d : X → X
  e : X → X
  f : X → X
  g : X → X

variable {X : Type} [DecidableEq X]

def Diagram.pred (D : Diagram X) : Layer × X → Finset (Layer × X)
  | (A, t) => {(B, D.d t), (C, D.f t)}
  | (B, t) => {(A, D.a t), (A, D.b t), (C, D.g t)}
  | (C, t) => {(A, D.c t), (B, D.e t)}

def Diagram.edge (D : Diagram X) (u v : Layer × X) : Prop := u ∈ D.pred v

def Diagram.remote (D : Diagram X) (z : Layer × X) : Finset (Layer × X) :=
  (D.pred z).biUnion D.pred \ D.pred z

private theorem pick {x y : X} (h : x ≠ y) (z : X) :
    ∃ q, (q = x ∨ q = y) ∧ q ≠ z := by
  by_cases hx : x = z
  · exact ⟨y, Or.inr rfl, fun hy => h (hx.trans hy.symm)⟩
  · exact ⟨x, Or.inl rfl, hx⟩

theorem Diagram.column_counts (D : Diagram X) (hab : ∀ t, D.a t ≠ D.b t)
    (hd : Function.Injective D.d) (hf : Function.Injective D.f) (z : Layer × X) :
    (D.pred z).card ≤ (D.remote z).card := by
  have step {u v w : Layer × X} (hu : u ∈ D.pred v) (hv : v ∈ D.pred w)
      (hn : u ∉ D.pred w) : u ∈ D.remote w :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨v, hv, hu⟩, hn⟩
  obtain ⟨l,t⟩ := z
  cases l with
  | A =>
    let s : Finset (Layer × X) := {(A, D.a (D.d t)), (A, D.b (D.d t))}
    have hs : s ⊆ D.remote (A,t) := by
      intro u hu
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;>
        apply step (v := (B, D.d t)) <;> simp [Diagram.pred]
    simpa [Diagram.pred, s, Finset.card_insert_of_notMem, hab] using
      Finset.card_le_card hs
  | B =>
    obtain ⟨q,hq,hqg⟩ := pick (hf.ne (hab t)) (D.g t)
    have hq' : (C,q) ∈ D.remote (B,t) := by
      rcases hq with rfl | rfl
      · apply step (v := (A, D.a t)) <;> simp [Diagram.pred, hqg]
      · apply step (v := (A, D.b t)) <;> simp [Diagram.pred, hqg]
    let s : Finset (Layer × X) :=
      {(B, D.d (D.a t)), (B, D.d (D.b t)), (C,q)}
    have hs : s ⊆ D.remote (B,t) := by
      intro u hu
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · apply step (v := (A, D.a t)) <;> simp [Diagram.pred]
      · apply step (v := (A, D.b t)) <;> simp [Diagram.pred]
      · exact hq'
    simpa [Diagram.pred, s, Finset.card_insert_of_notMem, hab, hd.ne (hab t)] using
      Finset.card_le_card hs
  | C =>
    obtain ⟨q,hq,hqc⟩ := pick (hab (D.e t)) (D.c t)
    have hq' : (A,q) ∈ D.remote (C,t) := by
      rcases hq with rfl | rfl <;>
        apply step (v := (B, D.e t)) <;> simp [Diagram.pred, hqc]
    let s : Finset (Layer × X) := {(C, D.f (D.c t)), (A,q)}
    have hs : s ⊆ D.remote (C,t) := by
      intro u hu
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · apply step (v := (A, D.c t)) <;> simp [Diagram.pred]
      · exact hq'
    simpa [Diagram.pred, s, Finset.card_insert_of_notMem] using Finset.card_le_card hs

theorem Diagram.column_dual [Fintype X] (D : Diagram X) (ho : IsOriented D.edge)
    (hab : ∀ t, D.a t ≠ D.b t) (hd : Function.Injective D.d)
    (hf : Function.Injective D.f) (z : Layer × X) :
    (∑ u, signedNeighbor D.edge u z) ≤ 0 := by
  apply le_of_eq_of_le (columnEq D.edge z (D.pred z) (D.remote z) ?_ ?_)
  · exact sub_nonpos.mpr (by exact_mod_cast D.column_counts hab hd hf z)
  · intro u
    simp [firstNeighbors, Diagram.edge]
  · intro u
    refine (secSpec D.edge u z).trans ?_
    constructor
    · rintro ⟨_, hn, v, huv, hvz⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨v, hvz, huv⟩, hn⟩
    · intro hu
      obtain ⟨hpath, hn⟩ := Finset.mem_sdiff.mp
        (show u ∈ (D.pred z).biUnion D.pred \ D.pred z from hu)
      obtain ⟨v, hvz, huv⟩ := Finset.mem_biUnion.mp hpath
      refine ⟨?_, hn, v, huv, hvz⟩
      intro he
      exact ho.asymmetric (show D.edge u v from huv)
        (show v ∈ D.pred u from he ▸ hvz)

def translations [AddGroup X] (a b c d e f g : X) : Diagram X :=
  ⟨(· + a), (· + b), (· + c), (· + d), (· + e), (· + f), (· + g)⟩

theorem translation_blowups [AddGroup X] [Fintype X]
    (a b c d e f g : X) (hab : a ≠ b)
    (ho : IsOriented (translations a b c d e f g).edge)
    {W : Type} [Fintype W] (p : W → Layer × X) (hp : Function.Surjective p) :
    ∃ w, (firstNeighbors (fun u v => (translations a b c d e f g).edge (p u) (p v)) w).card ≤
         (secondNeighbors (fun u v => (translations a b c d e f g).edge (p u) (p v)) w).card := by
  let D := translations a b c d e f g
  apply good_of_blowup_dual ho hp (fun _ => 1) (fun _ => by decide)
    ⟨(A, a), by decide⟩
  intro z
  simpa only [one_mul] using
    D.column_dual ho (fun t h => hab (add_left_cancel h))
      (fun _ _ h => add_right_cancel h) (fun _ _ h => add_right_cancel h) z

end ThreeLayerPilot



end Problem

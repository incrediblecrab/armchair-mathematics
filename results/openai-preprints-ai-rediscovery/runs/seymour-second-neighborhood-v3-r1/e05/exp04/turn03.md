```lean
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
```

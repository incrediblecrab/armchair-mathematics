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

namespace CloneRounding

def row {V : Type} [Fintype V] (M : V → V → ℤ) (x : V → ℤ) (i : V) : ℤ :=
  ∑ t, M i t * x t

def LeastMass {V : Type} [Fintype V] (M : V → V → ℤ) (x : V → ℤ) : Prop :=
  ∀ y : V → ℤ, (∀ j, 0 < y j) → (∀ i, 0 < row M y i) → (∑ j, x j) ≤ ∑ j, y j

theorem blocking_decrement {V : Type} [Fintype V] {M : V → V → ℤ} {x : V → ℤ}
    (least : LeastMass M x) (d : V → ℤ) (safe : ∀ j, d j < x j)
    (mass : 0 < ∑ j, d j) :
    ∃ i, row M x i ≤ row M d i := by
  classical
  by_contra! h
  have eqn (i : V) : row M (fun j => x j - d j) i = row M x i - row M d i := by
    simp [row, mul_sub, Finset.sum_sub_distrib]
  have le := least (fun j => x j - d j) (fun j => sub_pos.mpr (safe j))
    (fun i => (eqn i).symm ▸ sub_pos.mpr (h i))
  rw [Finset.sum_sub_distrib] at le
  omega

theorem subset_blocker {V : Type} [Fintype V] {M : V → V → ℤ} {x : V → ℤ}
    (least : LeastMass M x) (floor : ∀ j, 2 ≤ x j) (T : Finset V) (hne : T.Nonempty) :
    ∃ i, row M x i ≤ ∑ t ∈ T, M i t := by
  classical
  let d : V → ℤ := fun t => if t ∈ T then 1 else 0
  have safe (j : V) : d j < x j := by
    have := floor j
    dsimp [d]
    split <;> omega
  obtain ⟨a, ha⟩ := hne
  have mass : 0 < ∑ t, d t := Finset.sum_pos'
    (fun t _ => by dsimp [d]; split <;> decide)
    ⟨a, Finset.mem_univ _, by simp [d, ha]⟩
  obtain ⟨i, hi⟩ := blocking_decrement least d safe mass
  refine ⟨i, hi.trans_eq ?_⟩
  calc
    row M d i = ∑ t ∈ Finset.univ.filter (fun t => t ∈ T), M i t := by
      simp only [row, d, Finset.sum_filter, mul_ite, mul_one, mul_zero]
    _ = _ := by simp

theorem halving_identity {V : Type} [Fintype V] (M : V → V → ℤ) (x s : V → ℤ)
    (parity : ∀ j, (x j + s j) % 2 = 0) (a : V) :
    2 * row M (fun j => (x j + s j) / 2) a = row M x a + row M s a := by
  classical
  simp only [row, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  have ht : 2 * ((x t + s t) / 2) = x t + s t := by
    have := parity t
    omega
  calc
    2 * (M a t * ((x t + s t) / 2)) = M a t * (2 * ((x t + s t) / 2)) := by ring
    _ = M a t * x t + M a t * s t := by rw [ht, mul_add]

theorem halving_gap_iff {V : Type} [Fintype V] (M : V → V → ℤ) (x s : V → ℤ)
    (parity : ∀ j, (x j + s j) % 2 = 0) :
    (∀ i, 0 < row M (fun j => (x j + s j) / 2) i) ↔
      ∀ i, 2 - row M x i ≤ row M s i := by
  constructor <;> intro h i <;> have := h i <;> have := halving_identity M x s parity i <;> omega

theorem signing_obstruction {V : Type} [Fintype V] [Nonempty V]
    {M : V → V → ℤ} {x : V → ℤ} (least : LeastMass M x)
    (floor : ∀ j, 2 ≤ x j) (s : V → ℤ)
    (box : ∀ j, -1 ≤ s j ∧ s j ≤ 1) (parity : ∀ j, (x j + s j) % 2 = 0) :
    (∃ i, row M s i ≤ -row M x i) ∧ (∃ k, row M x k ≤ row M s k) := by
  classical
  let y (j : V) := (x j + s j) / 2
  let z (j : V) := x j - y j
  have bounds (j : V) : 0 < y j ∧ y j < x j := by
    have hx := floor j
    have hp := parity j
    obtain ⟨hl, hu⟩ := box j
    dsimp [y]
    omega
  have mass (f : V → ℤ) (hf : ∀ j, 0 < f j) : 0 < ∑ j, f j :=
    Finset.sum_pos' (fun j _ => (hf j).le)
      ⟨Classical.choice ‹Nonempty V›, Finset.mem_univ _, hf _⟩
  obtain ⟨k, hk⟩ := blocking_decrement least y (fun j => (bounds j).2)
    (mass y (fun j => (bounds j).1))
  obtain ⟨i, hi⟩ := blocking_decrement least z
    (fun j => sub_lt_self _ (bounds j).1)
    (mass z (fun j => sub_pos.mpr (bounds j).2))
  have hz : row M z i = row M x i - row M y i := by
    simp [row, z, mul_sub, Finset.sum_sub_distrib]
  have bi : 2 * row M y i = row M x i + row M s i := halving_identity M x s parity i
  have bk : 2 * row M y k = row M x k + row M s k := halving_identity M x s parity k
  exact ⟨⟨i, by omega⟩, ⟨k, by omega⟩⟩

end CloneRounding



end Problem

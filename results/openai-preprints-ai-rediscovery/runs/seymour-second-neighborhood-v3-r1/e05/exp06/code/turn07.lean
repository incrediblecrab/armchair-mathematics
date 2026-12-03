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

namespace CloneReservation

def gap {V : Type} [Fintype V] (M : V → V → ℤ) (x : V → ℤ) (i : V) : ℤ :=
  ∑ j, M i j * x j

noncomputable def active {V : Type} [Fintype V] (M : V → V → ℤ) (x : V → ℤ)
    (i : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun j => x j % 2 = 1 ∧ M i j ≠ 0)

private theorem mask_sum {V : Type} [Fintype V] (S : Finset V) [DecidablePred (· ∈ S)] :
    (∑ j : V, if j ∈ S then (1 : ℤ) else 0) = S.card := by
  rw [← Finset.sum_filter]
  simp

theorem compatible_signing {V : Type} [Fintype V] (M : V → V → ℤ) (x : V → ℤ)
    (unit : ∀ i j, M i j = -1 ∨ M i j = 0 ∨ M i j = 1)
    (R : V → Finset V) (sub : ∀ i, R i ⊆ active M x i)
    (compat : ∀ i k j, j ∈ R i → j ∈ R k → M i j = M k j)
    (demand : ∀ i, 2 ≤ gap M x i - ((active M x i).card : ℤ) + 2 * (R i).card) :
    ∃ s : V → ℤ, (∀ j, -1 ≤ s j ∧ s j ≤ 1) ∧ (∀ j, (x j + s j) % 2 = 0) ∧
      ∀ i, 2 - gap M x i ≤ gap M s i := by
  classical
  let pos (j : V) := ∃ k, j ∈ R k ∧ M k j = 1
  let s (j : V) : ℤ := if x j % 2 = 1 then (if pos j then 1 else -1) else 0
  refine ⟨s, fun j => ?_, fun j => ?_, fun i => ?_⟩
  · dsimp [s]
    split_ifs <;> decide
  · dsimp [s]
    split_ifs <;> omega
  · have one (j : V) (hj : j ∈ R i) : M i j * s j = 1 := by
      obtain ⟨ho, hn⟩ : x j % 2 = 1 ∧ M i j ≠ 0 := by
        simpa [active] using sub i hj
      rcases unit i j with h | h | h
      · have no : ¬ pos j := by
          rintro ⟨k, hk, hp⟩
          have := compat i k j hj hk
          omega
        simp [s, ho, no, h]
      · exact (hn h).elim
      · have yes : pos j := ⟨i, hj, h⟩
        simp [s, ho, yes, h]
    have point (j : V) :
        2 * (if j ∈ R i then (1 : ℤ) else 0) -
          (if j ∈ active M x i then 1 else 0) ≤ M i j * s j := by
      by_cases hj : j ∈ R i
      · simp [hj, sub i hj, one j hj]
      · by_cases ho : x j % 2 = 1
        · rcases unit i j with h | h | h <;> by_cases hp : pos j <;>
            simp [hj, active, ho, h, s, hp]
        · simp [hj, active, ho, s]
    have all := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun j _ => point j)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, mask_sum, mask_sum] at all
    change 2 - gap M x i ≤ ∑ j, M i j * s j
    linarith [demand i]

theorem signing_iff_reservations {V : Type} [Fintype V] (M : V → V → ℤ) (x : V → ℤ)
    (unit : ∀ i j, M i j = -1 ∨ M i j = 0 ∨ M i j = 1) :
    (∃ s : V → ℤ, (∀ j, -1 ≤ s j ∧ s j ≤ 1) ∧ (∀ j, (x j + s j) % 2 = 0) ∧
      ∀ i, 2 - gap M x i ≤ gap M s i) ↔
    ∃ R : V → Finset V, (∀ i, R i ⊆ active M x i) ∧
      (∀ i k j, j ∈ R i → j ∈ R k → M i j = M k j) ∧
      ∀ i, 2 ≤ gap M x i - ((active M x i).card : ℤ) + 2 * (R i).card := by
  classical
  constructor
  · rintro ⟨s, box, parity, good⟩
    let R (i : V) := (active M x i).filter (fun j => M i j * s j = 1)
    refine ⟨R, fun i => Finset.filter_subset _ _, ?_, ?_⟩
    · intro i k j hi hk
      have ei : M i j * s j = 1 := (Finset.mem_filter.mp hi).2
      have ek : M k j * s j = 1 := (Finset.mem_filter.mp hk).2
      have hn : s j ≠ 0 := by
        intro h
        simp [h] at ei
      exact mul_right_cancel₀ hn (ei.trans ek.symm)
    · intro i
      have point (j : V) :
          2 * (if j ∈ R i then (1 : ℤ) else 0) -
            (if j ∈ active M x i then 1 else 0) = M i j * s j := by
        obtain ⟨hl, hu⟩ := box j
        have hp := parity j
        by_cases ho : x j % 2 = 1
        · have hs : s j = -1 ∨ s j = 1 := by omega
          rcases hs with hs | hs <;> rcases unit i j with hm | hm | hm <;>
            norm_num [R, active, ho, hs, hm]
        · have hs : s j = 0 := by omega
          simp [R, active, ho, hs]
      have eqn := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => point j)
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, mask_sum, mask_sum] at eqn
      have hi := good i
      change 2 - gap M x i ≤ ∑ j, M i j * s j at hi
      linarith
  · rintro ⟨R, sub, compat, demand⟩
    exact compatible_signing M x unit R sub compat demand

theorem distinct_tickets_suffice {V : Type} [Fintype V] (M : V → V → ℤ) (x : V → ℤ)
    (unit : ∀ i j, M i j = -1 ∨ M i j = 0 ∨ M i j = 1)
    (q : V → ℕ) (pick : ∀ i, Fin (q i) ↪ V)
    (mem : ∀ i a, pick i a ∈ active M x i)
    (apart : ∀ i k a b, pick i a = pick k b → i = k)
    (demand : ∀ i, 2 ≤ gap M x i - ((active M x i).card : ℤ) + 2 * q i) :
    ∃ s : V → ℤ, (∀ j, -1 ≤ s j ∧ s j ≤ 1) ∧ (∀ j, (x j + s j) % 2 = 0) ∧
      ∀ i, 2 - gap M x i ≤ gap M s i := by
  classical
  apply compatible_signing M x unit (fun i => Finset.univ.map (pick i))
  · intro i j hj
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hj
    exact mem i a
  · intro i k j hi hk
    obtain ⟨a, _, ea⟩ := Finset.mem_map.mp hi
    obtain ⟨b, _, eb⟩ := Finset.mem_map.mp hk
    exact congrArg (fun t => M t j) (apart i k a b (ea.trans eb.symm))
  · intro i
    simpa only [Finset.card_map, Finset.card_univ, Fintype.card_fin] using demand i

end CloneReservation



end Problem

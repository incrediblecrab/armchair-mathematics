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

namespace BlockDense

open _root_.Problem.Problem

def inside {I W : Type} (p : W → I) (R : W → W → Prop) (a b : W) : Prop :=
  p a = p b ∧ R a b

theorem internal_le {I W : Type} [Fintype W] (p : W → I) (R : W → W → Prop)
    {a b : W} (hab : p a = p b) :
    signedNeighbor R a b ≤ signedNeighbor (inside p R) a b := by
  classical
  have hf : b ∈ firstNeighbors (inside p R) a ↔ b ∈ firstNeighbors R a := by
    simp [firstNeighbors, inside, hab]
  have hs : b ∈ secondNeighbors (inside p R) a → b ∈ secondNeighbors R a := by
    simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨hne, hn, c, hac, hcb⟩
    exact ⟨hne, fun h => hn ⟨hab, h⟩, c, hac.2, hcb.2⟩
  simp only [signedNeighbor, hf]
  split_ifs <;> grind

theorem external_le {I W : Type} [Fintype I] [Fintype W]
    (Q : I → I → Prop) (R : W → W → Prop) (p : W → I)
    (hmap : ∀ a b, p a ≠ p b → R a b → Q (p a) (p b))
    (hpath : ∀ a b, p b ∈ secondNeighbors Q (p a) → ∃ c, R a c ∧ R c b)
    {a b : W} (hab : p a ≠ p b) :
    signedNeighbor R a b ≤ signedNeighbor Q (p a) (p b) := by
  classical
  have hf : b ∈ firstNeighbors R a → p b ∈ firstNeighbors Q (p a) := by
    simpa [firstNeighbors] using hmap a b hab
  have hs : p b ∈ secondNeighbors Q (p a) → b ∈ secondNeighbors R a := by
    intro h
    obtain ⟨c, hac, hcb⟩ := hpath a b h
    simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    exact ⟨fun e => hab (congrArg p e.symm), fun he => h.2.1 (hmap a b hab he),
      c, hac, hcb⟩
  unfold signedNeighbor
  split_ifs <;> grind

theorem row_of_routes {I W : Type} [Fintype I] [Fintype W]
    (Q : I → I → Prop) (R : W → W → Prop) (p : W → I) (hQ : IsOriented Q)
    (hmap : ∀ a b, p a ≠ p b → R a b → Q (p a) (p b))
    (hpath : ∀ a b, p b ∈ secondNeighbors Q (p a) → ∃ c, R a c ∧ R c b)
    (z : I → W → ℚ) (hz : ∀ i a, 0 ≤ z i a)
    (hoff : ∀ i a, p a ≠ i → z i a = 0) (hnorm : ∀ i, ∑ a, z i a = 1)
    (hint : ∀ b, (∑ a, z (p b) a * (signedNeighbor (inside p R) a b : ℚ)) ≤ 0) :
    ∀ i b, (∑ a, z i a * (signedNeighbor R a b : ℚ)) ≤
      (signedNeighbor Q i (p b) : ℚ) := by
  classical
  intro i b
  by_cases hi : i = p b
  · subst i
    have hdiag : signedNeighbor Q (p b) (p b) = 0 := by
      simp [signedNeighbor, firstNeighbors, secondNeighbors, hQ.loopless]
    calc
      _ ≤ ∑ a, z (p b) a * (signedNeighbor (inside p R) a b : ℚ) := by
        apply Finset.sum_le_sum
        intro a _
        by_cases ha : p a = p b
        · exact mul_le_mul_of_nonneg_left (by exact_mod_cast internal_le p R ha) (hz _ _)
        · simp [hoff _ _ ha]
      _ ≤ _ := by simpa [hdiag] using hint b
  · calc
      _ ≤ ∑ a, z i a * (signedNeighbor Q i (p b) : ℚ) := by
        apply Finset.sum_le_sum
        intro a _
        by_cases ha : p a = i
        · have hh := external_le Q R p hmap hpath (a := a) (b := b)
              (fun e => hi (ha.symm.trans e))
          rw [ha] at hh
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hh) (hz _ _)
        · simp [hoff _ _ ha]
      _ = _ := by rw [← Finset.sum_mul, hnorm, one_mul]

end BlockDense



end Problem

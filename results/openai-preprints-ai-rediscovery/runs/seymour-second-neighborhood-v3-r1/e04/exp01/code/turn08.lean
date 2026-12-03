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

namespace CleanIncoming

variable {V : Type} [Fintype V]

def act (A : V → V → ℚ) (x : V → ℚ) (i : V) := ∑ j, A i j * x j

-- T consists only of deleted tails with no private second target.
-- The other deleted tails need not have this property.
theorem clean_capacity_iff [DecidableEq V] (T : Finset V) (u : V)
    (B D : V → V → ℚ) (c : V → ℚ)
    (hB : ∀ i j, 0 ≤ B i j) (hc : ∀ i ∈ T, 0 < c i)
    (hD : ∀ i ∈ T, ∀ j, D i j = if j = u then c i else 0) :
    (1 ≤ ∑ i ∈ T, B u i * c i) ↔
      ∃ α : V → ℚ, (∀ i, 0 ≤ α i) ∧ (∀ i ∉ T, α i = 0) ∧
        (∃ i ∈ T, 0 < α i) ∧
        (∀ j, α j ≤ ∑ i ∈ T, α i * act D (fun k => B k j) i) ∧
        (∀ β z : V → ℚ, β u ≤ z u →
          (∑ i ∈ T, α i * act D β i) ≤ ∑ i ∈ T, α i * act D z i) := by
  classical
  have row (x : V → ℚ) (i : V) (hi : i ∈ T) : act D x i = c i * x u := by
    simp [act, hD i hi, ite_mul]
  have pairing (α x : V → ℚ) :
      (∑ i ∈ T, α i * act D x i) = (∑ i ∈ T, α i * c i) * x u := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi => by rw [row x i hi, mul_assoc]
  constructor
  · intro h
    let α : V → ℚ := fun i => if i ∈ T then B u i else 0
    have onT (i : V) (hi : i ∈ T) : α i = B u i := if_pos hi
    have mass : 1 ≤ ∑ i ∈ T, α i * c i := by
      convert h using 1
      exact Finset.sum_congr rfl fun i hi => by rw [onT i hi]
    have hα (i : V) : 0 ≤ α i := by by_cases hi : i ∈ T <;> simp [α, hi, hB]
    refine ⟨α, hα, fun i hi => if_neg hi, ?_, ?_, ?_⟩
    · by_contra! hz
      have hzero : (∑ i ∈ T, α i * c i) = 0 := Finset.sum_eq_zero fun i hi => by
        rw [le_antisymm (hz i hi) (hα i), zero_mul]
      linarith
    · intro j
      rw [pairing]
      calc
        α j ≤ B u j := by by_cases hj : j ∈ T <;> simp [α, hj, hB]
        _ ≤ _ := le_mul_of_one_le_left (hB u j) mass
    · intro β z hz
      rw [pairing, pairing]
      exact mul_le_mul_of_nonneg_left hz (by linarith)
  · rintro ⟨α, hα, _, ⟨i, hi, hp⟩, hcol, _⟩
    let a := ∑ k ∈ T, α k * c k
    have ha : 0 < a := Finset.sum_pos'
      (fun k hk => mul_nonneg (hα k) (hc k hk).le) ⟨i, hi, mul_pos hp (hc i hi)⟩
    have hsum : a ≤ a * (∑ k ∈ T, B u k * c k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k hk
      have h := hcol k
      rw [pairing] at h
      simpa only [← mul_assoc] using mul_le_mul_of_nonneg_right h (hc k hk).le
    exact (le_mul_iff_one_le_right ha).mp hsum

-- When *all* deleted tails are clean, the reverse cut at u already
-- supplies the capacity, so no additional interval obstruction is possible.
theorem capacity_of_reverse (H : Finset V) (u : V) (B : V → V → ℚ) (c : V → ℚ)
    (hB : ∀ i, 0 ≤ B u i) (hout : ∀ i ∉ H, c i ≤ 0)
    (hcut : 1 ≤ ∑ i, B u i * c i) : 1 ≤ ∑ i ∈ H, B u i * c i := by
  classical
  apply hcut.trans
  calc
    (∑ i, B u i * c i) ≤ ∑ i, if i ∈ H then B u i * c i else 0 := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i ∈ H
      · simp [hi]
      · simpa [hi] using mul_nonpos_of_nonneg_of_nonpos (hB i) (hout i hi)
    _ = _ := by
      rw [← Finset.sum_filter]
      simp

-- A clean arc can fail its singleton capacity after adding a second
-- deletion only at its unique transitive witness.
def survives (r : V → V → Prop) (i u : V) (H : Finset V) : Prop :=
  ∃ k, r i k ∧ r k u ∧ k ∉ H

noncomputable def coeff (r : V → V → Prop) (i u : V) (H : Finset V) : ℚ := by
  classical
  exact if survives r i u H then 2 else 1

theorem only_dangerous_partner [DecidableEq V] {r : V → V → Prop}
    (hr : IsOriented r) {v u w : V} (b : ℚ)
    (hs : 1 ≤ b * coeff r v u {v})
    (hp : b * coeff r v u {v,w} < 1) :
    r v w ∧ r w u ∧ (∀ k, r v k → r k u → k = w) ∧ 1/2 ≤ b ∧ b < 1 := by
  classical
  by_cases hl : survives r v u {v,w}
  · obtain ⟨k, hvk, hku, hk⟩ := hl
    have h1 : survives r v u {v} := ⟨k, hvk, hku, by
      intro h; exact hk (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp h)))⟩
    have h2 : survives r v u {v,w} := ⟨k, hvk, hku, hk⟩
    simp [coeff, h1, h2] at hs hp
    linarith
  · by_cases h1 : survives r v u {v}
    · have huniq (k : V) (hvk : r v k) (hku : r k u) : k = w := by
        by_contra hne
        have hnv : k ≠ v := fun h => hr.loopless v (h ▸ hvk)
        exact hl ⟨k, hvk, hku, by simp [hnv, hne]⟩
      have he : r v w ∧ r w u := by
        obtain ⟨k, hvk, hku, _⟩ := h1
        obtain rfl := huniq k hvk hku
        exact ⟨hvk, hku⟩
      simp [coeff, h1, hl] at hs hp
      exact ⟨he.1, he.2, huniq, by linarith, by linarith⟩
    · simp [coeff, h1, hl] at hs hp
      linarith

end CleanIncoming



end Problem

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

namespace HallPaley

abbrev X := Fin 10

def bit (a b : X) : Bool :=
  match (b.val + 11 - a.val) % 11 with
  | 1 | 3 | 4 | 5 | 9 => true
  | _ => false

def r (a b : X) : Prop := bit a b = true

instance (a b : X) : Decidable (r a b) := inferInstanceAs (Decidable (bit a b = true))

def F (a : X) : Finset X := Finset.univ.filter (fun b => bit a b = true)
def ball (U : Finset X) := U ∪ U.biUnion F
def S (a : X) := ball (F a) \ F a
def H : Finset X := {0, 2, 3, 4, 8}
def tri : Finset X := {0, 3, 8}
def stable (U : Finset X) := U ∪ (U \ H).biUnion F
def highF (a : X) := F a ∩ H

theorem memF (a b : X) : b ∈ F a ↔ r a b := by simp [F, r]
theorem oriented : IsOriented r := by
  constructor
  · decide
  · exact (by decide : ∀ a b : X, r a b → ¬ r b a)

theorem real_neighborhoods (a : X) :
    firstNeighbors r a = F a ∧ secondNeighbors r a = S a := by
  classical
  constructor
  · ext b
    simp [F, firstNeighbors, r]
  · ext b
    simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and,
      S, ball, Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion, memF]
    constructor
    · rintro ⟨_, hn, h⟩
      exact ⟨Or.inr h, hn⟩
    · rintro ⟨h, hn⟩
      obtain ⟨u, hau, hub⟩ := h.resolve_left hn
      exact ⟨fun e => oriented.asymmetric hau (e ▸ hub), hn, u, hau, hub⟩

set_option maxRecDepth 100000 in
theorem degrees :
    (∀ v ∈ H, (F v).card = 5 ∧ (S v).card = 4) ∧
    (∀ v ∈ (Finset.univ \ H), (F v).card = 4 ∧ (S v).card = 5) ∧
    (∀ v ∈ H, (highF v).card = 2) := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem strict_hall :
    ∀ v ∈ H, ∀ U ∈ (F v).powerset, U.Nonempty → U ≠ F v →
      2 * U.card < (ball U).card := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem low_intermediate_suffices :
    ∀ v ∈ H, ∀ U ∈ (F v).powerset, U ≠ F v → (U \ H).Nonempty →
      2 * U.card ≤ (stable U).card := by
  decide

set_option maxRecDepth 100000 in
theorem high_sink :
    ∀ v ∈ H, ∀ U ∈ (highF v).powerset, U.Nonempty →
      ∃ u ∈ U, Disjoint (F u) U := by
  decide

set_option maxRecDepth 100000 in
theorem cycle_data :
    r 0 3 ∧ r 3 8 ∧ r 8 0 ∧ tri ⊆ H ∧
    (∀ v ∈ H, ∀ x ∈ F v, ball ((F v).erase x) = ball (F v)) ∧
    (∀ w : X, ∃ v ∈ H, w ∈ F v) ∧
    (2 ∈ H \ tri ∧ 2 * ((F 2) \ tri).card ≤ ((ball ((F 2) \ tri)) \ tri).card) := by
  decide

theorem joint_pruning (q : X → X → Prop) (hsub : ∀ a b, q a b → r a b)
    (hlo : ∀ v ∉ H, firstNeighbors q v = F v)
    (halt : ∃ v ∈ H, firstNeighbors q v ≠ F v) :
    ∃ v ∈ H, firstNeighbors q v ≠ F v ∧
      (firstNeighbors q v).card ≤ (secondNeighbors q v).card := by
  classical
  let G := firstNeighbors q
  let A := H.filter (fun v => G v ≠ F v)
  have hA (v : X) : v ∈ A ↔ v ∈ H ∧ G v ≠ F v := Finset.mem_filter
  have mg (v w : X) : w ∈ G v ↔ q v w := by simp [G, firstNeighbors]
  have subG (v : X) : G v ⊆ F v := fun w hw => (memF v w).mpr (hsub v w ((mg v w).mp hw))
  have via {v u w : X} (hu : u ∈ G v) (hw : w ∈ G u) (hn : w ∉ G v) :
      w ∈ secondNeighbors q v := by
    have hu' := (mg v u).mp hu
    have hw' := (mg u w).mp hw
    simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun e => oriented.asymmetric (hsub v u hu') (e ▸ hsub u w hw'),
      fun h => hn ((mg v w).mpr h), u, hu', hw'⟩
  by_cases hx : ∃ v ∈ A, (G v \ H).Nonempty
  · obtain ⟨v, hv, hl⟩ := hx
    obtain ⟨hvH, hne⟩ := (hA v).mp hv
    refine ⟨v, hvH, hne, ?_⟩
    have hs : stable (G v) ⊆ G v ∪ secondNeighbors q v := by
      intro w hw
      rcases Finset.mem_union.mp hw with h | h
      · exact Finset.mem_union_left _ h
      · obtain ⟨u, hu, huw⟩ := Finset.mem_biUnion.mp h
        obtain ⟨hug, huH⟩ := Finset.mem_sdiff.mp hu
        by_cases h : w ∈ G v
        · exact Finset.mem_union_left _ h
        · have e : G u = F u := hlo u huH
          exact Finset.mem_union_right _ (via hug (e.symm ▸ huw) h)
    have h₁ := low_intermediate_suffices v hvH (G v) (Finset.mem_powerset.mpr (subG v)) hne hl
    have h₂ := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
    change (G v).card ≤ _
    omega
  · obtain ⟨a, ha, he⟩ := halt
    obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image A (fun v => (G v).card)
      ⟨a, (hA a).mpr ⟨ha, he⟩⟩
    obtain ⟨hvH, hne⟩ := (hA v).mp hv
    refine ⟨v, hvH, hne, ?_⟩
    have hs : G v ⊆ highF v := by
      intro u hu
      refine Finset.mem_inter.mpr ⟨subG v hu, ?_⟩
      by_contra hn
      exact hx ⟨v, hv, u, Finset.mem_sdiff.mpr ⟨hu, hn⟩⟩
    change (G v).card ≤ _
    by_cases hpos : (G v).Nonempty
    · obtain ⟨u, hu, hd⟩ := high_sink v hvH (G v) (Finset.mem_powerset.mpr hs) hpos
      have hh := (Finset.mem_inter.mp (hs hu)).2
      have hsmall : (G v).card ≤ 2 := (Finset.card_le_card hs).trans_eq (degrees.2.2 v hvH)
      have hle : (G v).card ≤ (G u).card := by
        by_cases hua : u ∈ A
        · exact hmin u hua
        · have eq : G u = F u := by
            by_contra hn
            exact hua ((hA u).mpr ⟨hh, hn⟩)
          rw [eq, (degrees.1 u hh).1]
          omega
      exact hle.trans (Finset.card_le_card (show G u ⊆ secondNeighbors q v from
        fun w hw => via hu hw (fun h => Finset.disjoint_left.mp hd (subG u hw) h)))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hpos]
      simp

end HallPaley



end Problem

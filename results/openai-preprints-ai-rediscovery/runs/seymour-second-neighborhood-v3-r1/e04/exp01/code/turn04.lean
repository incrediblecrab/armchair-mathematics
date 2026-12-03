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

namespace IncomingPrune

variable {V : Type} [Fintype V]

def cut (r : V → V → Prop) (H : Finset V) (u i j : V) : Prop :=
  r i j ∧ ¬ (i ∈ H ∧ j = u)

def sec (r : V → V → Prop) (i j : V) : Prop :=
  j ≠ i ∧ ¬ r i j ∧ ∃ k, r i k ∧ r k j

def live (r : V → V → Prop) (H : Finset V) (i u : V) : Prop :=
  ∃ k, r i k ∧ r k u ∧ k ∉ H

def privateAt (r : V → V → Prop) (i u j : V) : Prop :=
  r u j ∧ ¬ r i j ∧ ∀ k, r i k → r k j → k = u

noncomputable def entry (r : V → V → Prop) (i j : V) : ℚ := by
  classical
  exact (if r i j then 1 else 0) - (if sec r i j then 1 else 0)

noncomputable def headCoeff (r : V → V → Prop) (H : Finset V) (i u : V) : ℚ := by
  classical
  exact if i ∈ H then (if live r H i u then 2 else 1)
    else (if sec r i u ∧ ¬ live r H i u then -1 else 0)

noncomputable def deltaModel (r : V → V → Prop) (H : Finset V) (u i j : V) : ℚ := by
  classical
  exact (if j = u then headCoeff r H i u else 0) -
    (if i ∈ H ∧ privateAt r i u j then 1 else 0)

theorem entry_eq_signed (r : V → V → Prop) (i j : V) :
    entry r i j = (Problem.signedNeighbor r i j : ℚ) := by
  classical
  have hf : j ∈ firstNeighbors r i ↔ r i j := by simp [firstNeighbors]
  have hs : j ∈ secondNeighbors r i ↔ sec r i j := by simp [secondNeighbors, sec]
  by_cases he : r i j <;> by_cases ht : sec r i j <;>
    norm_num [entry, Problem.signedNeighbor, hf, hs, he, ht]

theorem cut_oriented {r : V → V → Prop} (hr : IsOriented r) (H : Finset V) (u : V) :
    IsOriented (cut r H u) :=
  ⟨fun i e => hr.loopless i e.1, fun e f => hr.asymmetric e.1 f.1⟩

theorem sec_head {r : V → V → Prop} (hr : IsOriented r) (H : Finset V) (u i : V) :
    sec (cut r H u) i u ↔ ¬ cut r H u i u ∧ live r H i u := by
  constructor
  · rintro ⟨_, hn, k, hk, hku⟩
    exact ⟨hn, k, hk.1, hku.1, fun h => hku.2 ⟨h, rfl⟩⟩
  · rintro ⟨hn, k, hik, hku, hk⟩
    have hne : k ≠ u := fun h => hr.loopless u (h ▸ hku)
    exact ⟨fun h => hr.asymmetric hik (h ▸ hku), hn,
      k, ⟨hik, fun e => hne e.2⟩, hku, fun e => hk e.1⟩

theorem sec_away {r : V → V → Prop} {H : Finset V} {u i j : V} (hj : j ≠ u) :
    sec (cut r H u) i j ↔ sec r i j ∧ ¬ (i ∈ H ∧ privateAt r i u j) := by
  classical
  have edge : cut r H u i j ↔ r i j :=
    ⟨And.left, fun e => ⟨e, fun h => hj h.2⟩⟩
  constructor
  · rintro ⟨hne, hn, k, hik, hkj⟩
    refine ⟨⟨hne, fun e => hn (edge.mpr e), k, hik.1, hkj.1⟩, ?_⟩
    rintro ⟨hi, hp⟩
    exact hik.2 ⟨hi, hp.2.2 k hik.1 hkj.1⟩
  · rintro ⟨⟨hne, hn, hex⟩, hnp⟩
    refine ⟨hne, fun e => hn e.1, ?_⟩
    by_contra! h
    obtain ⟨a, hia, haj⟩ := hex
    have forced (k : V) (hik : r i k) (hkj : r k j) : i ∈ H ∧ k = u := by
      by_contra he
      exact h k ⟨hik, he⟩ ⟨hkj, fun e => hj e.2⟩
    obtain ⟨hi, rfl⟩ := forced a hia haj
    exact hnp ⟨hi, haj, hn, fun k hik hkj => (forced k hik hkj).2⟩

theorem delta_exact {r : V → V → Prop} (hr : IsOriented r)
    (H : Finset V) (u : V) (hH : ∀ a ∈ H, r a u) (i j : V) :
    entry r i j - entry (cut r H u) i j = deltaModel r H u i j := by
  classical
  by_cases hj : j = u
  · subst j
    have hp : ¬ (i ∈ H ∧ privateAt r i u u) := fun h => hr.loopless u h.2.1
    simp only [deltaModel, if_pos rfl, if_neg hp, sub_zero, entry, sec_head hr, headCoeff]
    by_cases hi : i ∈ H
    · have he := hH i hi
      have hs : ¬ sec r i u := fun h => h.2.1 he
      by_cases hl : live r H i u <;> norm_num [cut, hi, he, hs, hl]
    · have he : cut r H u i u ↔ r i u := by simp [cut, hi]
      simp only [if_neg hi, he]
      by_cases ha : r i u
      · have hs : ¬ sec r i u := fun h => h.2.1 ha
        norm_num [ha, hs]
      · by_cases hl : live r H i u
        · have hs : sec r i u := by
            obtain ⟨k, hik, hku, _⟩ := hl
            exact ⟨fun h => hr.asymmetric hik (h ▸ hku), ha, k, hik, hku⟩
          norm_num [ha, hs, hl]
        · by_cases hs : sec r i u <;> norm_num [ha, hl, hs]
  · have he : cut r H u i j ↔ r i j := by simp [cut, hj]
    have hs : i ∈ H ∧ privateAt r i u j → sec r i j := by
      rintro ⟨hi, huj, hn, _⟩
      have hiu := hH i hi
      exact ⟨fun h => hr.asymmetric hiu (h ▸ huj), hn, u, hiu, huj⟩
    simp only [deltaModel, if_neg hj, entry, sec_away hj, he]
    by_cases hp : i ∈ H ∧ privateAt r i u j
    · have ht := hs hp
      by_cases ha : r i j <;> norm_num [hp, ht, ha]
    · simp [hp]

theorem delta_nonpos_out {r : V → V → Prop} (hr : IsOriented r)
    (H : Finset V) (u : V) (hH : ∀ a ∈ H, r a u) {i : V} (hi : i ∉ H) (j : V) :
    entry r i j - entry (cut r H u) i j ≤ 0 := by
  classical
  rw [delta_exact hr H u hH i j]
  by_cases hj : j = u <;> by_cases h : sec r i u ∧ ¬ live r H i u <;>
    norm_num [deltaModel, headCoeff, hi, hj, h]

theorem joint_witness_iff [DecidableEq V] (r : V → V → Prop) (i u v w : V)
    (hvw : v ≠ w) :
    (live r {v} i u ∧ live r {w} i u ∧ ¬ live r {v, w} i u) ↔
      ((r i v ∧ r v u) ∧ (r i w ∧ r w u) ∧
        ∀ k, r i k → r k u → k = v ∨ k = w) := by
  constructor
  · rintro ⟨⟨a, hia, hau, ha⟩, ⟨b, hib, hbu, hb⟩, hl⟩
    have cover (k : V) (hik : r i k) (hku : r k u) : k = v ∨ k = w := by
      by_contra hn
      exact hl ⟨k, hik, hku, by simpa using hn⟩
    have haw : a = w := (cover a hia hau).resolve_left (by simpa using ha)
    have hbv : b = v := (cover b hib hbu).resolve_right (by simpa using hb)
    subst a
    subst b
    exact ⟨⟨hib, hbu⟩, ⟨hia, hau⟩, cover⟩
  · rintro ⟨⟨hiv, hvu⟩, ⟨hiw, hwu⟩, cover⟩
    refine ⟨⟨w, hiw, hwu, by simp [hvw.symm]⟩,
      ⟨v, hiv, hvu, by simp [hvw]⟩, ?_⟩
    rintro ⟨k, hik, hku, hk⟩
    exact hk (by simpa using cover k hik hku)

theorem pair_keeps_one_tail [DecidableEq V] {r : V → V → Prop} (hr : IsOriented r)
    (v w u : V) :
    (live r {v} v u → live r {v, w} v u) ∨
    (live r {w} w u → live r {v, w} w u) := by
  by_cases hvw : r v w
  · right
    rintro ⟨k, hwk, hku, hk⟩
    have hn : k ≠ v := fun h => hr.asymmetric hvw (h ▸ hwk)
    exact ⟨k, hwk, hku, by simpa [hn] using hk⟩
  · left
    rintro ⟨k, hvk, hku, hk⟩
    have hn : k ≠ w := fun h => hvw (h ▸ hvk)
    exact ⟨k, hvk, hku, by simpa [hn] using hk⟩

end IncomingPrune



end Problem

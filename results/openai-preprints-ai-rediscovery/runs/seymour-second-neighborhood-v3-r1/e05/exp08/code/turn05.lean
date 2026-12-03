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

namespace BlockProbability

open _root_.Problem.Problem

open scoped Classical in
theorem code {W : Type} [Fintype W] (R : W → W → Prop) (a b : W) :
    signedNeighbor R a b =
      (if b ∈ secondNeighbors R a then -1 else if R a b then 1 else 0) := by
  classical
  by_cases hs : b ∈ secondNeighbors R a
  · have hn : ¬ R a b := (Finset.mem_filter.mp (show b ∈ Finset.univ.filter
        (fun w => w ≠ a ∧ ¬ R a w ∧ ∃ c, R a c ∧ R c w) from hs)).2.2.1
    simp [signedNeighbor, hs, firstNeighbors, hn]
  · simp [signedNeighbor, hs, firstNeighbors]

theorem tight {W : Type} [Fintype W] (R : W → W → Prop)
    (z : W → ℚ) (hz : ∀ a, 0 ≤ z a) (hnorm : ∑ a, z a = 1) (b : W) :
    (∑ a, z a * (signedNeighbor R a b : ℚ)) ≤ -1 ↔
      ∀ a, 0 < z a → b ∈ secondNeighbors R a := by
  classical
  let t (a : W) := z a * ((signedNeighbor R a b : ℚ) + 1)
  have he : ∑ a, t a = (∑ a, z a * (signedNeighbor R a b : ℚ)) + 1 := by
    simp only [t, mul_add, mul_one, Finset.sum_add_distrib, hnorm]
  have ht (a : W) : 0 ≤ t a := by
    apply mul_nonneg (hz a)
    rw [code]
    split_ifs <;> norm_num
  constructor
  · intro h a ha
    by_contra hb
    have hp : 0 < t a := by
      apply mul_pos ha
      rw [code, if_neg hb]
      split_ifs <;> norm_num
    have hsum : 0 < ∑ c, t c :=
      Finset.sum_pos' (fun c _ => ht c) ⟨a, Finset.mem_univ _, hp⟩
    linarith
  · intro h
    have hzero : ∑ a, t a = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      by_cases ha : 0 < z a
      · simp [t, code, h a ha]
      · simp [t, le_antisymm (le_of_not_gt ha) (hz a)]
    linarith

theorem normalized_iff {I W : Type} [Fintype I] [Fintype W]
    (Q : I → I → Prop) (R : W → W → Prop) (p : W → I) (hQ : IsOriented Q)
    (hmap : ∀ a b, p a ≠ p b → R a b → Q (p a) (p b))
    (i : I) (z : W → ℚ) (hz : ∀ a, 0 ≤ z a) (hnorm : ∑ a, z a = 1)
    (hoff : ∀ a, p a ≠ i → z a = 0) :
    (∀ b, (∑ a, z a * (signedNeighbor R a b : ℚ)) ≤
      (signedNeighbor Q i (p b) : ℚ)) ↔
    (∀ b, p b = i → (∑ a, z a * (signedNeighbor R a b : ℚ)) ≤ 0) ∧
    (∀ b, p b ∈ secondNeighbors Q i → ∀ a, 0 < z a → b ∈ secondNeighbors R a) := by
  classical
  have diag : signedNeighbor Q i i = 0 := by
    simp [signedNeighbor, firstNeighbors, secondNeighbors, hQ.loopless]
  constructor
  · intro hr
    constructor
    · intro b hb
      simpa only [hb, diag, Int.cast_zero] using hr b
    · intro b hb
      apply (tight R z hz hnorm b).mp
      simpa only [code Q, if_pos hb, Int.cast_neg, Int.cast_one] using hr b
  · rintro ⟨hin, hsec⟩ b
    by_cases hbi : p b = i
    · simpa only [hbi, diag, Int.cast_zero] using hin b hbi
    by_cases hs : p b ∈ secondNeighbors Q i
    · simpa only [code Q, if_pos hs, Int.cast_neg, Int.cast_one] using
        (tight R z hz hnorm b).mpr (hsec b hs)
    rw [code Q, if_neg hs]
    split_ifs with hfirst
    · simp only [Int.cast_one]
      calc
        _ ≤ ∑ a, z a * 1 := by
          apply Finset.sum_le_sum
          intro a _
          apply mul_le_mul_of_nonneg_left _ (hz a)
          rw [code R]
          split_ifs <;> norm_num
        _ = 1 := by simpa using hnorm
    · simp only [Int.cast_zero]
      apply Finset.sum_nonpos
      intro a _
      by_cases hai : p a = i
      · have hn : ¬ R a b := fun hab => hfirst (hai ▸ hmap a b
            (fun he => hbi (he.symm.trans hai)) hab)
        apply mul_nonpos_of_nonneg_of_nonpos (hz a)
        rw [code R]
        split_ifs <;> simp_all
      · simp [hoff a hai]

end BlockProbability



end Problem

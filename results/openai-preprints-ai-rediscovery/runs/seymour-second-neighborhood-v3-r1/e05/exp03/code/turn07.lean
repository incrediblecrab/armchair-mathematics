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

namespace MaxArcMarginals

structure Cut (V : Type) where
  u : V
  v : V
  L : Finset V
  K : Finset V
  c : ℚ

def Cut.flip {V : Type} (q : Cut V) : Cut V :=
  ⟨q.v, q.u, q.K, q.L, q.c⟩

def Blocks {V : Type} [DecidableEq V] (B : V → V → ℚ) (q : Cut V) : Prop :=
  let a := 1 - ∑ l ∈ q.L, B q.v l
  let t := q.c - ∑ k ∈ q.K, ∑ l ∈ q.L, B k l
  0 < a → ∀ j, t * B q.v j + a * (if j = q.u then 1 else 0) ≤
    a * ∑ k ∈ q.K, B k j

def Fits {V : Type} (x : V → ℚ) (q : Cut V) : Prop :=
  q.L = ∅ → q.c * x q.v + 1 ≤ ∑ k ∈ q.K, x k

theorem inverse_margin_bound {V : Type} [Fintype V] (b m : V → ℚ)
    (hb : ∀ i, 0 ≤ b i) (hm : ∀ i, m i ≤ 1) (he : (∑ i, b i * m i) = 1) :
    1 ≤ ∑ i, b i := by
  rw [← he]
  exact Finset.sum_le_sum fun i _ => by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hm i) (hb i)

theorem blocks_empty {V : Type} [DecidableEq V] (B : V → V → ℚ) (q : Cut V)
    (he : q.L = ∅) :
    Blocks B q ↔ ∀ j, q.c * B q.v j + (if j = q.u then 1 else 0) ≤
      ∑ k ∈ q.K, B k j := by
  simp [Blocks, he]

theorem row_fits {V : Type} [Fintype V] [DecidableEq V] (B : V → V → ℚ)
    (q : Cut V) (hb : Blocks B q) : Fits (fun i => ∑ j, B i j) q := by
  intro he
  have g := Finset.sum_le_sum (s := (Finset.univ : Finset V))
    (fun j _ => (blocks_empty B q he).mp hb j)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at g
  have delta : (∑ j : V, (if j = q.u then (1 : ℚ) else 0)) = 1 := by simp
  rw [delta] at g
  calc
    _ ≤ ∑ j, ∑ k ∈ q.K, B k j := g
    _ = _ := Finset.sum_comm

theorem outer_one {V : Type} {x y : V → ℚ} (hx : ∀ i, 1 ≤ x i)
    (hy : ∀ i, 1 ≤ y i) (i j : V) : 1 ≤ x i * y j := by
  calc
    (1 : ℚ) = 1 * 1 := by norm_num
    _ ≤ x i * y j := mul_le_mul (hx i) (hy j) zero_le_one (zero_le_one.trans (hx i))

theorem outer_blocks {V : Type} [DecidableEq V] (x y : V → ℚ)
    (hx : ∀ i, 1 ≤ x i) (hy : ∀ i, 1 ≤ y i) (q : Cut V) (hf : Fits x q) :
    Blocks (fun i j => x i * y j) q := by
  by_cases he : q.L = ∅
  · apply (blocks_empty _ q he).mpr
    intro j
    have h := mul_le_mul_of_nonneg_right (hf he) (zero_le_one.trans (hy j))
    rw [add_mul, one_mul, mul_assoc, Finset.sum_mul] at h
    have hd : (if j = q.u then (1 : ℚ) else 0) ≤ y j := by
      split
      · exact hy j
      · exact zero_le_one.trans (hy j)
    exact (add_le_add_left hd _).trans h
  · obtain ⟨l, hl⟩ := Finset.nonempty_iff_ne_empty.mpr he
    have hs : x q.v * y l ≤ ∑ j ∈ q.L, x q.v * y j :=
      Finset.single_le_sum (fun j _ => zero_le_one.trans (outer_one hx hy q.v j)) hl
    intro ha
    change 0 < 1 - ∑ j ∈ q.L, x q.v * y j at ha
    exfalso
    linarith [outer_one hx hy q.v l]

theorem all_tests_iff_empty_margins {V T : Type} [Fintype V] [DecidableEq V]
    (q : T → Cut V) :
    (∃ B : V → V → ℚ, (∀ i j, 0 ≤ B i j) ∧
      (∀ i, 1 ≤ ∑ j, B i j) ∧ (∀ j, 1 ≤ ∑ i, B i j) ∧
      ∀ z, Blocks B (q z) ∧ Blocks (fun i j => B j i) (q z).flip) ↔
    ∃ x y : V → ℚ, (∀ i, 1 ≤ x i) ∧ (∀ i, 1 ≤ y i) ∧
      ∀ z, Fits x (q z) ∧ Fits y (q z).flip := by
  constructor
  · rintro ⟨B, _, hx, hy, h⟩
    exact ⟨_, _, hx, hy, fun z =>
      ⟨row_fits B (q z) (h z).1, row_fits (fun i j => B j i) (q z).flip (h z).2⟩⟩
  · rintro ⟨x, y, hx, hy, h⟩
    have hp (i j : V) : 0 ≤ x i * y j := zero_le_one.trans (outer_one hx hy i j)
    refine ⟨fun i j => x i * y j, hp, ?_, ?_, ?_⟩
    · intro i
      exact (outer_one hx hy i i).trans
        (Finset.single_le_sum (fun j _ => hp i j) (Finset.mem_univ i))
    · intro j
      exact (outer_one hx hy j j).trans
        (Finset.single_le_sum (fun i _ => hp i j) (Finset.mem_univ j))
    · intro z
      refine ⟨outer_blocks x y hx hy (q z) (h z).1, ?_⟩
      have ht : (fun i j => x j * y i) = (fun i j => y i * x j) := by
        funext i j
        exact mul_comm _ _
      rw [ht]
      exact outer_blocks y x hy hx (q z).flip (h z).2

end MaxArcMarginals



end Problem

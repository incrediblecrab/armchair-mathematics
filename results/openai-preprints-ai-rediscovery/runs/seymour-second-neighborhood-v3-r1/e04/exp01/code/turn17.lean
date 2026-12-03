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

namespace ExteriorLoss

variable {V : Type} [Fintype V] [DecidableEq V]

def act (A : V → V → ℚ) (x : V → ℚ) (i : V) := ∑ j, A i j * x j

def dot (a x : V → ℚ) := ∑ i, a i * x i

def residual (B : V → V → ℚ) (row : V → ℚ) (w j : V) : ℚ :=
  (∑ k, row k * B k j) - (if j = w then 1 else 0)

theorem residual_identity (B : V → V → ℚ) (row y : V → ℚ) (w : V) :
    dot row (act B y) - y w = dot (residual B row w) y := by
  classical
  have swap : dot row (act B y) = ∑ j, (∑ k, row k * B k j) * y j := by
    simp only [dot, act, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  rw [swap]
  simp [dot, residual, sub_mul, Finset.sum_sub_distrib, ite_mul]

def pulse (v : V) (x : ℚ) (j : V) : ℚ := if j = v then x else 0

def flow (L : Finset V) (v w : V) (c d t s : ℚ) (j : V) : ℚ :=
  pulse v (c*t) j + pulse w (d*t-s) j - (if j ∈ L then t else 0)

theorem eval_flow (a : V → ℚ) (L : Finset V) (v w : V) (c d t s : ℚ) :
    dot a (flow L v w c d t s) =
      a v*(c*t) + a w*(d*t-s) - (∑ j ∈ L, a j)*t := by
  classical
  simp [dot, flow, pulse, mul_sub, mul_add, mul_ite, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_mul]

theorem charge_iff (B : V → V → ℚ) (v w u : V) (L : Finset V)
    (D : V → V → ℚ) (β : V → ℚ) (c d s : ℚ)
    (hd : act D β = flow L v w c d (β u) s) :
    act D β w ≤ act D (act B (act D β)) w ↔
      (∑ j ∈ L, residual B (D w) w j) * β u ≤
        residual B (D w) w v * (c*β u) +
        residual B (D w) w w * (d*β u-s) := by
  have h := residual_identity B (D w) (act D β) w
  change act D (act B (act D β)) w - act D β w =
    dot (residual B (D w) w) (act D β) at h
  rw [hd, eval_flow] at h
  rw [hd]
  constructor <;> intro hle <;> linarith only [h, hle]

private theorem transfer {a b A f g F c t m : ℚ}
    (hb : 0 < b) (hg : 0 ≤ g) (ht : 0 ≤ t)
    (hhead : t ≤ a*(c*t) + b*m - A*t)
    (hbudget : b*(F - c*f) ≤ g*(1 - a*c + A)) :
    F*t ≤ f*(c*t) + g*m := by
  by_contra! h
  have h1 := mul_le_mul_of_nonneg_right hbudget ht
  have h2 := mul_le_mul_of_nonneg_left hhead hg
  have h3 := mul_lt_mul_of_pos_left h hb
  nlinarith only [h1, h2, h3]

theorem exterior_budget (B D : V → V → ℚ) (v w u : V) (L : Finset V)
    (c d : ℚ) (hw : 0 < B u w)
    (R : V → ℚ) (hR : R = residual B (D w) w) (hRw : 0 ≤ R w)
    (hbudget : B u w * ((∑ j ∈ L, R j) - c*R v) ≤
      R w * (1 - B u v*c + ∑ j ∈ L, B u j))
    (β : V → ℚ) (hβ : 0 ≤ β u) (s : ℚ)
    (hd : act D β = flow L v w c d (β u) s)
    (hhead : β u ≤ act B (act D β) u) :
    act D β w ≤ act D (act B (act D β)) w := by
  have head : β u ≤ B u v*(c*β u) + B u w*(d*β u-s) - (∑ j ∈ L, B u j)*β u := by
    change β u ≤ dot (B u) (act D β) at hhead
    rwa [hd, eval_flow] at hhead
  apply (charge_iff B v w u L D β c d s hd).mpr
  rw [← hR]
  exact transfer hw hRw hβ head hbudget

theorem no_exterior (B D : V → V → ℚ) (v w u : V) (c d : ℚ)
    (hc : 0 ≤ c) (hcap : B u v * c ≤ 1) (hw : 0 < B u w)
    (hcol : ∀ j, 0 ≤ residual B (D w) w j)
    (β : V → ℚ) (hβ : 0 ≤ β u) (s : ℚ)
    (hd : act D β = flow ∅ v w c d (β u) s)
    (hhead : β u ≤ act B (act D β) u) :
    act D β w ≤ act D (act B (act D β)) w := by
  apply exterior_budget B D v w u ∅ c d hw _ rfl (hcol w) _ β hβ s hd hhead
  simp only [Finset.sum_empty, zero_sub, add_zero]
  exact (mul_nonpos_of_nonneg_of_nonpos hw.le (neg_nonpos.mpr (mul_nonneg hc (hcol v)))).trans
    (mul_nonneg (hcol w) (sub_nonneg.mpr hcap))

-- Substituting R_j = d B_uj - T_j - δ_wj makes the budget precisely
-- the comparison of the private-pool bound and the head bound.
theorem budget_iff_pool_le_head (a b A Tv Tw TL c d : ℚ)
    (hb : 0 < b) (hT : 0 ≤ Tw) :
    b*((d*A-TL) - c*(d*a-Tv)) ≤ (d*b-Tw-1)*(1-a*c+A) ↔
      (c*Tv + d*Tw - TL)/(1+Tw) ≤ (c*a + d*b - A - 1)/b := by
  rw [div_le_div_iff₀ (by linarith : 0 < 1+Tw) hb]
  constructor <;> intro h <;> nlinarith only [h]

end ExteriorLoss



end Problem

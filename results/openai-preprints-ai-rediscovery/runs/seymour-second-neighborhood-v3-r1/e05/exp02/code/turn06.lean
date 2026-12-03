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

namespace PooledSupport

variable {H T V : Type} [Fintype H] [Fintype T] [Fintype V]

-- The absolute values of a signed dependence are explicit gluing coefficients.
-- Cancellation is only required on the selected heads, not on all columns.
theorem abs_glues (e : H ↪ V) (R : Matrix H V ℚ)
    (hoff : ∀ i j, j ≠ e i → R i j ≤ 0) (l : H → ℚ)
    (hcancel : ∀ i, (∑ k, l k * R k (e i)) = 0) (j : V) :
    (∑ k, |l k| * R k j) ≤ 0 := by
  classical
  by_cases hj : ∃ i, j = e i
  · obtain ⟨i,rfl⟩ := hj
    by_cases hi : 0 ≤ l i
    · calc
        _ ≤ ∑ k, l k * R k (e i) := by
          apply Finset.sum_le_sum
          intro k _
          by_cases hki : k = i
          · subst k
            rw [abs_of_nonneg hi]
          · exact mul_le_mul_of_nonpos_right (le_abs_self _)
              (hoff k _ fun h => hki (e.injective h.symm))
        _ = 0 := hcancel i
    · calc
        _ ≤ ∑ k, -(l k) * R k (e i) := by
          apply Finset.sum_le_sum
          intro k _
          by_cases hki : k = i
          · subst k
            rw [abs_of_nonpos (le_of_lt (lt_of_not_ge hi))]
          · exact mul_le_mul_of_nonpos_right (neg_le_abs _)
              (hoff k _ fun h => hki (e.injective h.symm))
        _ = 0 := by simp only [neg_mul, Finset.sum_neg_distrib, hcancel i, neg_zero]
  · exact Finset.sum_nonpos fun k _ =>
      mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) (hoff k j fun h => hj ⟨k,h⟩)

theorem small_support_glues (e : H ↪ V) (Y : Matrix H T ℚ) (M : Matrix T V ℚ)
    (hoff : ∀ i j, j ≠ e i → (Y * M) i j ≤ 0)
    (hsize : Fintype.card T < Fintype.card H) :
    ∃ c : H → ℚ, (∀ i, 0 ≤ c i) ∧ (∃ i, 0 < c i) ∧
      ∀ j, (∑ i, c i * (Y * M) i j) ≤ 0 := by
  classical
  let f := Matrix.vecMulLinear Y
  have hn : ¬ Function.Injective f := by
    intro hi
    have hfr : Module.finrank ℚ (H → ℚ) ≤ Module.finrank ℚ (T → ℚ) := by
      first
      | exact LinearMap.finrank_le_finrank_of_injective hi
      | exact LinearMap.finrank_le_finrank_of_injective f hi
    exact hsize.not_ge (by simpa using hfr)
  unfold Function.Injective at hn
  push_neg at hn
  obtain ⟨u,v,he,huv⟩ := hn
  let l := u - v
  have hl : Matrix.vecMul l Y = 0 := by
    change f (u - v) = 0
    rw [map_sub, he, sub_self]
  have h0 : ∃ i, l i ≠ 0 := by
    by_contra! h
    exact huv (funext fun i => sub_eq_zero.mp (h i))
  have hz : Matrix.vecMul l (Y * M) = 0 := by
    rw [← Matrix.vecMul_vecMul, hl]
    simp
  obtain ⟨i,hi⟩ := h0
  exact ⟨fun k => |l k|, fun k => abs_nonneg _, ⟨i, abs_pos.mpr hi⟩,
    abs_glues e (Y*M) hoff l (fun k => congrFun hz (e k))⟩

-- Both a deletion embedding and the identity embedding for a common-head
-- pruning preserve every surviving incoming arc at the unmodified target b.
theorem surviving_entry {W : Type} [Fintype W] (p : W ↪ V)
    (r : V → V → Prop) (s : W → W → Prop)
    (hsub : ∀ a b, s a b → r (p a) (p b)) (a b : W)
    (hcol : ∀ u, r (p u) (p b) → s u b) :
    Problem.signedNeighbor r (p a) (p b) ≤ Problem.signedNeighbor s a b := by
  classical
  have hf : p b ∈ firstNeighbors r (p a) ↔ b ∈ firstNeighbors s a := by
    simpa [firstNeighbors] using (show r (p a) (p b) ↔ s a b from ⟨hcol a,hsub a b⟩)
  have hs : b ∈ secondNeighbors s a → p b ∈ secondNeighbors r (p a) := by
    simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨hne,hn,u,hu,hb⟩
    exact ⟨fun he => hne (p.injective he), fun he => hn (hcol a he),
      p u, hsub a u hu, hsub u b hb⟩
  simp only [Problem.signedNeighbor, hf]
  by_cases hb : b ∈ secondNeighbors s a
  · simp [hb, hs hb]
  · by_cases hp : p b ∈ secondNeighbors r (p a) <;> simp [hb,hp]

theorem notP_of_constant_gap {r : V → V → Prop} [Nonempty V]
    (hr : IsOriented r) (x : V → ℤ) (hx : ∀ i, 0 < x i)
    (hgap : ∀ i, 0 < ∑ j, Problem.signedNeighbor r i j * x j) : ¬ P := by
  classical
  apply Problem.notP_of_weighted_gap hr (fun i => (x i).toNat)
    (fun i => Int.toNat_pos.mpr (hx i))
  intro i
  have hs (s : Finset V) :
      (∑ j, (if j ∈ s then (1:ℤ) else 0) * x j) = ∑ j ∈ s, x j := by
    simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    simp
  have hi := hgap i
  simp only [Problem.signedNeighbor, sub_mul, Finset.sum_sub_distrib, hs] at hi
  have hn : ∀ s : Finset V, ((∑ j ∈ s, (x j).toNat : ℕ) : ℤ) = ∑ j ∈ s, x j := by
    intro s
    simp [Int.toNat_of_nonneg (hx _).le]
  exact_mod_cast (show ((∑ j ∈ secondNeighbors r i, (x j).toNat : ℕ) : ℤ) <
      ((∑ j ∈ firstNeighbors r i, (x j).toNat : ℕ) : ℤ) by
        simpa only [hn] using sub_pos.mp hi)

end PooledSupport



end Problem

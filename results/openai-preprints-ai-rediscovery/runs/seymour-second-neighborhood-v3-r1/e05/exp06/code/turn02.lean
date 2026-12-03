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

namespace CloneFloor

open _root_.Problem.Problem (signedNeighbor)

abbrev coeff {V : Type} [Fintype V] (r : V → V → Prop) (a b : V) : ℚ :=
  (signedNeighbor r a b : ℚ)

private theorem coeff_bounds {V : Type} [Fintype V] (r : V → V → Prop) (a b : V) :
    -1 ≤ coeff r a b ∧ coeff r a b ≤ 1 := by
  classical
  unfold coeff signedNeighbor
  split_ifs <;> norm_num

private theorem coeff_arc {V : Type} [Fintype V] {r : V → V → Prop} {a b : V}
    (h : r a b) : coeff r a b = 1 := by
  classical
  simp [coeff, signedNeighbor, firstNeighbors, secondNeighbors, h]

private theorem coeff_nonarc {V : Type} [Fintype V] {r : V → V → Prop} {a b : V}
    (h : ¬ r a b) : coeff r a b ≤ 0 := by
  classical
  have hn : b ∉ firstNeighbors r a := by simpa [firstNeighbors] using h
  simp only [coeff, signedNeighbor, if_neg hn]
  split_ifs <;> norm_num

private theorem three_le_sum {V : Type} [Fintype V] (f : V → ℚ) (hf : ∀ t, 0 ≤ f t)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    f a + f b + f c ≤ ∑ t, f t := by
  classical
  calc
    _ = ∑ t ∈ ({a, b, c} : Finset V), f t := by simp [hab, hac, hbc, add_assoc]
    _ ≤ ∑ t, f t :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun t _ _ => hf t)

theorem inverse_row_floor {V : Type} [Fintype V] {r : V → V → Prop} (hr : IsOriented r)
    (j : V) (w : V → ℚ) (hw : ∀ t, 0 ≤ w t)
    (diag : (∑ t, w t * coeff r t j) = 1)
    (off : ∀ k, j ≠ k → (∑ t, w t * coeff r t k) = 0)
    (succ : ∃ k, r j k)
    (half : ∀ i, r i j → 1 ≤ 2 * w i)
    (whole : ∀ i, r i j → (¬ ∃ k, r i k ∧ r k j) → 1 ≤ w i) :
    2 ≤ ∑ t, w t := by
  classical
  have total (k : V) (s : ℚ) :
      (∑ t, w t * (1 + s * coeff r t k)) =
        (∑ t, w t) + s * (∑ t, w t * coeff r t k) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  have single (i : V) (hi : r i j) : 2 * w i ≤ ∑ t, w t := by
    obtain ⟨k, hk⟩ := succ
    have hjk : j ≠ k := by
      intro e
      exact hr.loopless j (by simpa only [← e] using hk)
    have hki : k ≠ i := by
      intro e
      exact hr.asymmetric hi (by simpa only [e] using hk)
    obtain ⟨s, hs, hv⟩ : ∃ s : ℚ, (s = 1 ∨ s = -1) ∧ s * coeff r i k = 1 := by
      by_cases h : r i k
      · exact ⟨1, Or.inl rfl, by simp [coeff_arc h]⟩
      · have path : ∃ u, r i u ∧ r u k := ⟨j, hi, hk⟩
        exact ⟨-1, Or.inr rfl, by
          simp [coeff, signedNeighbor, firstNeighbors, secondNeighbors, hki, h, path]⟩
    have hn (t : V) : 0 ≤ w t * (1 + s * coeff r t k) := by
      apply mul_nonneg (hw t)
      obtain ⟨hl, hu⟩ := coeff_bounds r t k
      rcases hs with h | h <;> rw [h] <;> linarith
    have hle := Finset.single_le_sum (f := fun t => w t * (1 + s * coeff r t k))
      (s := Finset.univ) (fun t _ => hn t) (Finset.mem_univ i)
    rw [total, off k hjk, hv] at hle
    linarith
  by_cases clean : ∃ i, r i j ∧ ¬ ∃ k, r i k ∧ r k j
  · obtain ⟨i, hi, hc⟩ := clean
    linarith [single i hi, whole i hi hc]
  · have alt (i : V) (hi : r i j) : ∃ k, r i k ∧ r k j := by
      by_contra hn
      exact clean ⟨i, hi, hn⟩
    have pred : ∃ i, r i j := by
      by_contra! h
      have hn := Finset.sum_nonpos (s := (Finset.univ : Finset V))
        (fun t _ => mul_nonpos_of_nonneg_of_nonpos (hw t) (coeff_nonarc (h t)))
      linarith
    obtain ⟨a, ha⟩ := pred
    obtain ⟨b, ab, hb⟩ := alt a ha
    obtain ⟨c, bc, hc⟩ := alt b hb
    have hab : a ≠ b := by
      intro e
      exact hr.loopless b (by simpa only [e] using ab)
    have hbc : b ≠ c := by
      intro e
      exact hr.loopless c (by simpa only [e] using bc)
    have hac : a ≠ c := by
      intro e
      exact hr.asymmetric ab (by simpa only [← e] using bc)
    have le := three_le_sum (fun t => w t * (1 + 1 * coeff r t j))
      (fun t => mul_nonneg (hw t) (by linarith [(coeff_bounds r t j).1]))
      hab hac hbc
    rw [total, diag] at le
    simp only [coeff_arc ha, coeff_arc hb, coeff_arc hc] at le
    linarith [half a ha, half b hb, half c hc]

theorem counts_floor {V : Type} [Fintype V] [DecidableEq V] {r : V → V → Prop}
    (hr : IsOriented r) (B : Matrix V V ℚ) (hB : ∀ j i, 0 ≤ B j i)
    (hBM : B * (coeff r : Matrix V V ℚ) = 1)
    (half : ∀ i j, r i j → 1 ≤ 2 * B j i)
    (whole : ∀ i j, r i j → (¬ ∃ k, r i k ∧ r k j) → 1 ≤ B j i)
    (x : V → ℕ) (gap : ∀ i, 1 ≤ ∑ t, coeff r i t * (x t : ℚ)) (j : V) :
    2 ≤ x j := by
  classical
  have inv (i k : V) : (∑ t, B i t * coeff r t k) = if i = k then 1 else 0 := by
    simpa only [Matrix.mul_apply, Matrix.one_apply] using
      congrArg (fun A : Matrix V V ℚ => A i k) hBM
  have succ : ∃ k, r j k := by
    by_contra! hn
    have hle := Finset.sum_nonpos (s := (Finset.univ : Finset V))
      (fun t _ => mul_nonpos_of_nonpos_of_nonneg (coeff_nonarc (hn t))
        (Nat.cast_nonneg (x t) : (0 : ℚ) ≤ x t))
    linarith [gap j]
  have floor := inverse_row_floor hr j (B j) (hB j)
    (by simpa using inv j j) (fun k hk => by simpa [hk] using inv j k)
    succ (fun i => half i j) (fun i => whole i j)
  have bound : (2 : ℚ) ≤ x j := calc
    2 ≤ ∑ i, B j i := floor
    _ ≤ ∑ i, B j i * ∑ t, coeff r i t * (x t : ℚ) :=
      Finset.sum_le_sum fun i _ => by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (gap i) (hB j i)
    _ = (x j : ℚ) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [← mul_assoc, ← Finset.sum_mul, inv]
      simp [ite_mul]
  exact_mod_cast bound

end CloneFloor



end Problem

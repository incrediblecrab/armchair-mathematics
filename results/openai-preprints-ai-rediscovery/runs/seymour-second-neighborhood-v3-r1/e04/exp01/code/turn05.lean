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

namespace TwoTailRatio

private theorem blocked {p a b : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    (h : p*a + (1-p)*b ≤ 0) (ha : 0 < a) : b ≤ 0 := by
  by_contra! hb
  rcases hp.eq_or_lt with h0 | h0
  · rw [← h0] at h
    linarith
  · linarith [mul_pos h0 ha, mul_nonneg (sub_nonneg.mpr hq) hb.le]

theorem ratio_iff {T : Type*} (a b : T → ℝ) :
    (∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ ∀ t, p*a t + (1-p)*b t ≤ 0) ↔
      (∀ t, 0 < a t → b t ≤ 0) ∧
      (∀ i j, 0 < a i → 0 < b j → a i * b j ≤ b i * a j) := by
  constructor
  · rintro ⟨p, hp, hq, ht⟩
    have single (i : T) := blocked hp hq (ht i)
    refine ⟨single, ?_⟩
    intro i j hi hj
    have hbi := single i hi
    have haj : a j ≤ 0 := le_of_not_gt fun h => (not_lt_of_ge (single j h)) hj
    have di : 0 < a i - b i := by linarith
    have dj : 0 < b j - a j := by linarith
    have lo : b j / (b j - a j) ≤ p := (div_le_iff₀ dj).mpr (by nlinarith [ht j])
    have up : p ≤ -b i / (a i - b i) := (le_div_iff₀ di).mpr (by nlinarith [ht i])
    have h := (div_le_div_iff₀ dj di).mp (lo.trans up)
    nlinarith
  · rintro ⟨single, cross⟩
    have opposite (j : T) (hj : 0 < b j) : a j ≤ 0 :=
      le_of_not_gt fun h => (not_lt_of_ge (single j h)) hj
    let L : Set ℝ := {x | x = 0 ∨ ∃ j, 0 < b j ∧ x = b j / (b j - a j)}
    have base : (0 : ℝ) ∈ L := Or.inl rfl
    have bound : ∀ x ∈ L, x ≤ (1 : ℝ) := by
      intro x hx
      rcases hx with rfl | ⟨j, hj, rfl⟩
      · norm_num
      · have ha := opposite j hj
        apply (div_le_iff₀ (by linarith : 0 < b j - a j)).mpr
        linarith
    have hbdd : BddAbove L := ⟨1, bound⟩
    let p : ℝ := sSup L
    have hp : 0 ≤ p := le_csSup hbdd base
    have hq : p ≤ 1 := csSup_le ⟨0, base⟩ bound
    refine ⟨p, hp, hq, ?_⟩
    intro i
    by_cases hi : 0 < a i
    · have hbi := single i hi
      have di : 0 < a i - b i := by linarith
      have up : p ≤ -b i / (a i - b i) := by
        apply csSup_le ⟨0, base⟩
        intro x hx
        rcases hx with rfl | ⟨j, hj, rfl⟩
        · exact div_nonneg (neg_nonneg.mpr hbi) di.le
        · have haj := opposite j hj
          apply (div_le_div_iff₀ (by linarith : 0 < b j - a j) di).mpr
          nlinarith [cross i j hi hj]
      have h := (le_div_iff₀ di).mp up
      nlinarith
    · by_cases hj : 0 < b i
      · have di : 0 < b i - a i := by linarith [opposite i hj]
        have mem : b i / (b i - a i) ∈ L := Or.inr ⟨i, hj, rfl⟩
        have lo : b i / (b i - a i) ≤ p := le_csSup hbdd mem
        have h := (div_le_iff₀ di).mp lo
        nlinarith
      · exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hp (le_of_not_gt hi))
          (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hq) (le_of_not_gt hj))

theorem common_ratio_of_blocked_pairs {T : Type*} (a b : T → ℚ)
    (h : ∀ i j (x y : ℚ), 0 ≤ x → 0 ≤ y →
      0 < x*a i + y*a j → x*b i + y*b j ≤ 0) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ ∀ i, p*(a i : ℝ) + (1-p)*(b i : ℝ) ≤ 0 := by
  have single (i : T) (hi : 0 < a i) : b i ≤ 0 := by
    simpa using h i i 1 0 (by norm_num) le_rfl (by simpa using hi)
  apply (ratio_iff (fun i => (a i : ℝ)) (fun i => (b i : ℝ))).mpr
  constructor
  · intro i hi
    have hai : 0 < a i := by exact_mod_cast hi
    exact_mod_cast single i hai
  · intro i j hi hj
    have hai : 0 < a i := by exact_mod_cast hi
    have hbj : 0 < b j := by exact_mod_cast hj
    have hbi := single i hai
    have haj : a j ≤ 0 := le_of_not_gt fun ha => (not_lt_of_ge (single j ha)) hbj
    suffices a i * b j ≤ b i * a j by exact_mod_cast this
    by_contra! hn
    have hz := h i j (b j - a j) (a i - b i) (by linarith) (by linarith)
      (by nlinarith)
    nlinarith

end TwoTailRatio



end Problem

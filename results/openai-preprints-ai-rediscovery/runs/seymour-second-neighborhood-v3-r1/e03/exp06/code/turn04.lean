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

namespace LayerBudget

abbrev G := ZMod 5

def walk (A D : Finset G) : Finset G :=
  A.biUnion (fun x => D.image (fun d => x + d))

def step : Bool → G
  | false => 1
  | true => 2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pair_rep : ∀ A : Finset G, A.card = 2 →
    ∃ c : Bool, ∃ a : G, A = {a, a + step c} := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pair_growth : ∀ A D : Finset G, A.card = 2 → D.card = 2 →
    3 ≤ (walk A D).card := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem aligned : ∀ (s a b : G), s ≠ 0 → ∀ D : Finset G, D.card = 2 →
    ((walk {a, a+s} D) \ {b, b+s}).card ≤ 1 → b-a ∈ D := by decide

theorem pair_budget {K : Type} [Fintype K]
    (A T : K → Finset G) (D : K → K → Finset G)
    (hA : ∀ i, (A i).card = 2)
    (hD : ∀ i j, i ≠ j → (D i j).card = 2)
    (hT : ∀ i j, i ≠ j → walk (A i) (D i j) \ A j ⊆ T j)
    (hor : ∀ i j, i ≠ j → ∀ x ∈ D i j, -x ∉ D j i) :
    ∑ j, (2 - (T j).card) ≤ 2 := by
  classical
  rcases subsingleton_or_nontrivial K with hK | hK
  · have hc : (Finset.univ : Finset K).card ≤ 1 :=
      Finset.card_le_one.mpr (fun x _ y _ => @Subsingleton.elim K hK x y)
    calc
      _ ≤ ∑ _j : K, (2 : ℕ) := Finset.sum_le_sum (fun _ _ => Nat.sub_le _ _)
      _ ≤ 2 := by simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]; omega
  letI : Nontrivial K := hK
  choose c a ha using fun i => pair_rep (A i) (hA i)
  let B := Finset.univ.filter (fun j => (T j).card ≤ 1)
  have force (i j : K) (hij : i ≠ j) (hj : j ∈ B) (hc : c i = c j) :
      a j - a i ∈ D i j := by
    have ht := (Finset.card_le_card (hT i j hij)).trans (Finset.mem_filter.mp hj).2
    rw [ha i, ha j, ← hc] at ht
    exact aligned (step (c i)) (a i) (a j) (by cases c i <;> decide)
      (D i j) (hD i j hij) ht
  have inj : Set.InjOn c (B : Set K) := by
    intro i hi j hj hc
    by_contra hij
    exact hor i j hij _ (force i j hij hj hc)
      (by simpa only [neg_sub] using force j i (Ne.symm hij) hi hc.symm)
  have small : B.card ≤ 2 := by
    rw [← Finset.card_image_of_injOn inj]
    exact (Finset.card_le_univ _).trans (by decide)
  have pos (j : K) : 1 ≤ (T j).card := by
    obtain ⟨i, hij⟩ := exists_ne j
    have grow := pair_growth (A i) (D i j) (hA i) (hD i j hij)
    have incl : walk (A i) (D i j) ⊆ A j ∪ T j := by
      intro x hx
      by_cases h : x ∈ A j
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (hT i j hij (Finset.mem_sdiff.mpr ⟨hx,h⟩))
    have cap := (Finset.card_le_card incl).trans (Finset.card_union_le _ _)
    rw [hA j] at cap
    omega
  calc
    _ ≤ ∑ j : K, if (T j).card ≤ 1 then 1 else 0 := by
      apply Finset.sum_le_sum
      intro j _
      have := pos j
      split <;> omega
    _ = B.card := by rw [← Finset.sum_filter]; simp [B]
    _ ≤ 2 := small

theorem singleton_budget {K H : Type} [Fintype K] [AddCommGroup H]
    (a : K → H) (d : K → K → H) (t : K → ℕ)
    (ht : ∀ i j, i ≠ j → a i + d i j ≠ a j → 1 ≤ t j)
    (hor : ∀ i j, i ≠ j → d j i ≠ -d i j) :
    ∑ j, (1 - t j) ≤ 1 := by
  classical
  let B := Finset.univ.filter (fun j => t j = 0)
  have small : B.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    by_contra hij
    have hi0 := (Finset.mem_filter.mp hi).2
    have hj0 := (Finset.mem_filter.mp hj).2
    have eq1 : a i + d i j = a j := by
      by_contra hh
      have := ht i j hij hh
      omega
    have eq2 : a j + d j i = a i := by
      by_contra hh
      have := ht j i (Ne.symm hij) hh
      omega
    exact hor i j hij (by rw [← eq1] at eq2; abel_nf at eq2 ⊢ <;> linear_combination eq2)
  calc
    _ = ∑ j : K, if t j = 0 then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      split <;> omega
    _ = B.card := by rw [← Finset.sum_filter]; simp [B]
    _ ≤ 1 := small

theorem max_weight_bound {K : Type} [Fintype K]
    (n h m : ℕ) (t w : K → ℕ) (hw : ∀ j, w j ≤ m)
    (hb : ∑ j, (n - t j) ≤ h) :
    ∑ j, n * w j ≤ h * m + ∑ j, t j * w j := by
  calc
    _ ≤ ∑ j, ((n - t j) * m + t j * w j) := by
      apply Finset.sum_le_sum
      intro j _
      have hn : n ≤ n - t j + t j := by omega
      calc
        _ ≤ (n - t j + t j) * w j := Nat.mul_le_mul_right _ hn
        _ ≤ _ := by
          rw [Nat.add_mul]
          exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (hw j)) _
    _ = (∑ j, (n - t j)) * m + ∑ j, t j * w j := by
      rw [Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right _ hb) _

end LayerBudget



end Problem

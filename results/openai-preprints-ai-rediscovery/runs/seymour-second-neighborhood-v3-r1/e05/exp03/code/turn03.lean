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

namespace MaxArcInsertion

def reach {V : Type} (r : V → V → Prop) (i j : V) : Prop :=
  r i j ∨ ∃ k, r i k ∧ r k j

def insertArc {V : Type} (r : V → V → Prop) (u v i j : V) : Prop :=
  r i j ∨ i = u ∧ j = v

noncomputable def K {V : Type} [Fintype V] (r : V → V → Prop) (u v : V) :
    Finset V := by
  classical
  exact firstNeighbors r v \ (firstNeighbors r u ∪ secondNeighbors r u)

noncomputable def L {V : Type} [Fintype V] (r : V → V → Prop) (u v : V) :
    Finset V := by
  classical
  exact Finset.univ.filter (fun i => r i u ∧ ¬ reach r i v)

noncomputable def bit (p : Prop) : ℤ := by
  classical
  exact if p then 1 else 0

theorem mem_second_reach {V : Type} [Fintype V] {r : V → V → Prop}
    (h : IsOriented r) (i j : V) :
    j ∈ secondNeighbors r i ↔ reach r i j ∧ ¬ r i j := by
  classical
  simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and, reach]
  constructor
  · rintro ⟨_, hn, hw⟩
    exact ⟨Or.inr hw, hn⟩
  · rintro ⟨hw, hn⟩
    obtain ⟨k, hik, hkj⟩ := hw.resolve_left hn
    exact ⟨fun e => h.asymmetric hik (e ▸ hkj), hn, k, hik, hkj⟩

theorem mem_K {V : Type} [Fintype V] {r : V → V → Prop}
    (h : IsOriented r) (u v j : V) :
    j ∈ K r u v ↔ r v j ∧ ¬ reach r u j := by
  classical
  simp only [K, Finset.mem_sdiff, Finset.mem_union, mem_second_reach h,
    firstNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hv, hn⟩
    refine ⟨hv, fun hr => ?_⟩
    by_cases he : r u j
    · exact hn (Or.inl he)
    · exact hn (Or.inr ⟨hr, he⟩)
  · rintro ⟨hv, hn⟩
    refine ⟨hv, ?_⟩
    rintro (he | ⟨hr, _⟩)
    · exact hn (Or.inl he)
    · exact hn hr

theorem mem_L {V : Type} [Fintype V] (r : V → V → Prop) (u v i : V) :
    i ∈ L r u v ↔ r i u ∧ ¬ reach r i v := by
  classical
  simp [L]

theorem oriented_insert {V : Type} {r : V → V → Prop}
    (h : IsOriented r) {u v : V} (hne : u ≠ v) (hvu : ¬ r v u) :
    IsOriented (insertArc r u v) := by
  constructor
  · intro i
    rintro (he | ⟨hi, hj⟩)
    · exact h.loopless i he
    · exact hne (hi.symm.trans hj)
  · intro i j hij hji
    rcases hij with he | ⟨hi, hj⟩
    · rcases hji with hf | ⟨hj, hi⟩
      · exact h.asymmetric he hf
      · exact hvu (hi ▸ hj ▸ he)
    · rcases hji with hf | ⟨hj', _⟩
      · exact hvu (hi ▸ hj ▸ hf)
      · exact hne (hj'.symm.trans hj)

theorem reach_insert {V : Type} (r : V → V → Prop) (u v i j : V) :
    reach (insertArc r u v) i j ↔
      reach r i j ∨ (i = u ∧ (j = v ∨ r v j)) ∨ (r i u ∧ j = v) := by
  unfold reach insertArc
  constructor
  · rintro ((he | ⟨hi, hj⟩) | ⟨k, hik, hkj⟩)
    · exact Or.inl (Or.inl he)
    · exact Or.inr (Or.inl ⟨hi, Or.inl hj⟩)
    · rcases hik with ha | ⟨hi, hk⟩ <;> rcases hkj with hb | ⟨hk', hj⟩
      · exact Or.inl (Or.inr ⟨k, ha, hb⟩)
      · exact Or.inr (Or.inr ⟨hk' ▸ ha, hj⟩)
      · exact Or.inr (Or.inl ⟨hi, Or.inr (hk ▸ hb)⟩)
      · exact Or.inr (Or.inl ⟨hi, Or.inl hj⟩)
  · rintro ((he | ⟨k, ha, hb⟩) | ⟨hi, hj | hb⟩ | ⟨ha, hj⟩)
    · exact Or.inl (Or.inl he)
    · exact Or.inr ⟨k, Or.inl ha, Or.inl hb⟩
    · exact Or.inl (Or.inr ⟨hi, hj⟩)
    · exact Or.inr ⟨v, Or.inr ⟨hi, rfl⟩, Or.inl hb⟩
    · exact Or.inr ⟨u, Or.inl ha, Or.inr ⟨rfl, hj⟩⟩

theorem signed_eq_reach {V : Type} [Fintype V] {r : V → V → Prop}
    (h : IsOriented r) (i j : V) :
    Problem.signedNeighbor r i j = 2 * bit (r i j) - bit (reach r i j) := by
  classical
  have mf : j ∈ firstNeighbors r i ↔ r i j := by simp [firstNeighbors]
  simp only [Problem.signedNeighbor, mf, mem_second_reach h]
  by_cases he : r i j
  · have hs : reach r i j := Or.inl he
    simp [bit, he, hs]
  · by_cases hs : reach r i j <;> simp [bit, he, hs]

theorem insertion_difference {V : Type} [Fintype V] {r : V → V → Prop}
    (h : IsOriented r) {u v : V} (hne : u ≠ v) (huv : ¬ r u v)
    (hvu : ¬ r v u) (i j : V) :
    Problem.signedNeighbor (insertArc r u v) i j - Problem.signedNeighbor r i j =
      ((1 + bit (v ∈ secondNeighbors r u)) * bit (i = u) - bit (i ∈ L r u v)) *
        bit (j = v) - bit (i = u) * bit (j ∈ K r u v) := by
  classical
  rw [signed_eq_reach (oriented_insert h hne hvu), signed_eq_reach h, reach_insert,
    mem_second_reach h, mem_L, mem_K h]
  by_cases ei : i = u <;> by_cases ej : j = v
  · subst i
    subst j
    by_cases hs : reach r u v <;> simp [insertArc, bit, huv, h.loopless, hs]
  · subst i
    by_cases hs : reach r u j <;> by_cases hf : r v j <;>
      simp [insertArc, bit, ej, h.loopless, hs, hf]
  · subst j
    by_cases hs : reach r i v <;> by_cases hf : r i u <;>
      simp [insertArc, bit, ei, h.loopless, hs, hf]
  · simp [insertArc, bit, ei, ej]

noncomputable def gap {V : Type} [Fintype V] (r : V → V → Prop)
    (x : V → ℚ) (i : V) : ℚ :=
  ∑ j, (Problem.signedNeighbor r i j : ℚ) * x j

theorem insertion_gap {V : Type} [Fintype V] {r : V → V → Prop}
    (h : IsOriented r) {u v : V} (hne : u ≠ v) (huv : ¬ r u v)
    (hvu : ¬ r v u) (x : V → ℚ) (i : V) :
    gap (insertArc r u v) x i - gap r x i =
      ((1 + (bit (v ∈ secondNeighbors r u) : ℚ)) * (bit (i = u) : ℚ) -
        (bit (i ∈ L r u v) : ℚ)) * x v -
        (bit (i = u) : ℚ) * ∑ j ∈ K r u v, x j := by
  classical
  let A : ℚ := (1 + (bit (v ∈ secondNeighbors r u) : ℚ)) * (bit (i = u) : ℚ) -
    (bit (i ∈ L r u v) : ℚ)
  change _ = A * x v - _
  have entry (j : V) :
      (Problem.signedNeighbor (insertArc r u v) i j : ℚ) -
          (Problem.signedNeighbor r i j : ℚ) =
        A * (bit (j = v) : ℚ) - (bit (i = u) : ℚ) * (bit (j ∈ K r u v) : ℚ) := by
    dsimp only [A]
    exact_mod_cast insertion_difference h hne huv hvu i j
  have indicator (p : Prop) [Decidable p] (z : ℚ) :
      (bit p : ℚ) * z = if p then z else 0 := by
    by_cases hp : p <;> simp [bit, hp]
  have ev : (∑ j, (bit (j = v) : ℚ) * x j) = x v := by
    simp [indicator]
  have es : (∑ j, (bit (j ∈ K r u v) : ℚ) * x j) = ∑ j ∈ K r u v, x j := by
    have hf : Finset.univ.filter (fun j => j ∈ K r u v) = K r u v := by
      ext j
      simp
    simp_rw [indicator]
    rw [← Finset.sum_filter, hf]
  unfold gap
  rw [← Finset.sum_sub_distrib]
  simp_rw [← sub_mul, entry, sub_mul, mul_assoc]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ev, es]

end MaxArcInsertion



end Problem

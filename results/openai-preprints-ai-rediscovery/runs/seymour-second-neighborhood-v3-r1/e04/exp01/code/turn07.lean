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

namespace PruneSeparation

private theorem between_sets (L U : Finset ℚ)
    (h : ∀ l ∈ L, ∀ u ∈ U, l < u) :
    ∃ t : ℚ, (∀ l ∈ L, l < t) ∧ ∀ u ∈ U, t < u := by
  by_cases hl : L.Nonempty
  · let l := L.max' hl
    have low (a : ℚ) (ha : a ∈ L) : a ≤ l := L.le_max' a ha
    by_cases hu : U.Nonempty
    · let u := U.min' hu
      have high (a : ℚ) (ha : a ∈ U) : u ≤ a := U.min'_le a ha
      have gap : l < u := h l (L.max'_mem hl) u (U.min'_mem hu)
      exact ⟨(l+u)/2, fun a ha => by linarith [low a ha],
        fun a ha => by linarith [high a ha]⟩
    · exact ⟨l+1, fun a ha => by linarith [low a ha],
        fun a ha => (hu ⟨a, ha⟩).elim⟩
  · by_cases hu : U.Nonempty
    · exact ⟨U.min' hu - 1, fun a ha => (hl ⟨a, ha⟩).elim,
        fun a ha => by linarith [U.min'_le a ha]⟩
    · exact ⟨0, fun a ha => (hl ⟨a, ha⟩).elim, fun a ha => (hu ⟨a, ha⟩).elim⟩

def ev {I : Type} (s : Finset I) (a x : I → ℚ) : ℚ := ∑ j ∈ s, a j * x j

private theorem cone_test {I : Type} (s : Finset I) :
    ∀ C : Set (I → ℚ),
    (∀ a ∈ C, ∀ b ∈ C, ∀ p q : ℚ, 0 < p → 0 < q →
      (fun j => p * a j + q * b j) ∈ C) →
    (∀ a ∈ C, ∃ j ∈ s, a j ≠ 0) →
    ∀ A : Finset (I → ℚ), (∀ a ∈ A, a ∈ C) →
    ∃ x : I → ℚ, ∀ a ∈ A, 0 < ev s a x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro C _ hn A hA
    refine ⟨0, fun a ha => ?_⟩
    obtain ⟨j, hj, _⟩ := hn a (hA a ha)
    exact (Finset.notMem_empty j hj).elim
  | @insert i s hi ih =>
    intro C hc hn A hA
    let C' : Set (I → ℚ) := {a | a ∈ C ∧ a i = 0}
    have hc' : ∀ a ∈ C', ∀ b ∈ C', ∀ p q : ℚ, 0 < p → 0 < q →
        (fun j => p*a j + q*b j) ∈ C' := by
      intro a ha b hb p q hp hq
      exact ⟨hc a ha.1 b hb.1 p q hp hq, by simp [ha.2, hb.2]⟩
    have hn' : ∀ a ∈ C', ∃ j ∈ s, a j ≠ 0 := by
      intro a ha
      obtain ⟨j, hj, hj'⟩ := hn a ha.1
      rcases Finset.mem_insert.mp hj with rfl | hs
      · exact (hj' ha.2).elim
      · exact ⟨j, hs, hj'⟩
    let Z := A.filter (fun a => a i = 0)
    let L := A.filter (fun a => 0 < a i)
    let U := A.filter (fun a => a i < 0)
    let mix (a b : I → ℚ) : I → ℚ := fun j => -b i * a j + a i * b j
    let E := Z ∪ (L ×ˢ U).image (fun t => mix t.1 t.2)
    have hE : ∀ a ∈ E, a ∈ C' := by
      intro a ha
      rcases Finset.mem_union.mp ha with hz | hab
      · obtain ⟨hm, he⟩ := Finset.mem_filter.mp hz
        exact ⟨hA a hm, he⟩
      · obtain ⟨⟨b,c⟩, hbc, rfl⟩ := Finset.mem_image.mp hab
        obtain ⟨hb, hp⟩ := Finset.mem_filter.mp (Finset.mem_product.mp hbc).1
        obtain ⟨hd, hq⟩ := Finset.mem_filter.mp (Finset.mem_product.mp hbc).2
        exact ⟨hc b (hA b hb) c (hA c hd) _ _ (neg_pos.mpr hq) hp, by dsimp [mix]; ring⟩
    obtain ⟨x, hx⟩ := ih C' hc' hn' E hE
    let low (a : I → ℚ) := -ev s a x / a i
    let high (a : I → ℚ) := ev s a x / -a i
    have hcross : ∀ l ∈ L.image low, ∀ u ∈ U.image high, l < u := by
      intro l hl u hu
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hu
      have hm : mix a b ∈ E := Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩, rfl⟩)
      have evalmix : ev s (mix a b) x = -b i * ev s a x + a i * ev s b x := by
        simp only [ev, mix, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      have hpos := hx _ hm
      rw [evalmix] at hpos
      apply (div_lt_div_iff₀ (Finset.mem_filter.mp ha).2
        (neg_pos.mpr (Finset.mem_filter.mp hb).2)).mpr
      nlinarith
    obtain ⟨t, htL, htU⟩ := between_sets _ _ hcross
    let y := Function.update x i t
    have hy (a : I → ℚ) : ev (insert i s) a y = a i*t + ev s a x := by
      simp only [ev, Finset.sum_insert hi, y, Function.update_self]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]
    refine ⟨y, fun a ha => ?_⟩
    rw [hy]
    rcases lt_trichotomy (a i) 0 with hneg | he | hpos
    · have h := htU _ (Finset.mem_image_of_mem high (Finset.mem_filter.mpr ⟨ha, hneg⟩))
      have ht := (lt_div_iff₀ (neg_pos.mpr hneg)).mp h
      nlinarith
    · have h := hx a (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, he⟩))
      simpa [he] using h
    · have h := htL _ (Finset.mem_image_of_mem low (Finset.mem_filter.mpr ⟨ha, hpos⟩))
      have ht := (div_lt_iff₀ hpos).mp h
      nlinarith

theorem gordan_rat {I T : Type} [Fintype I] [Fintype T] (A : T → I → ℚ)
    (h : ¬ ∃ x : I → ℚ, ∀ t, 0 < ∑ j, A t j * x j) :
    ∃ y : T → ℚ, (∀ t, 0 ≤ y t) ∧ (∃ t, 0 < y t) ∧ ∀ j, ∑ t, y t * A t j = 0 := by
  classical
  let C : Set (I → ℚ) := {a | ∃ y : T → ℚ, (∀ t, 0 ≤ y t) ∧ (∃ t, 0 < y t) ∧
    ∀ j, a j = ∑ t, y t * A t j}
  have hc : ∀ a ∈ C, ∀ b ∈ C, ∀ p q : ℚ, 0 < p → 0 < q →
      (fun j => p*a j + q*b j) ∈ C := by
    rintro a ⟨y, hy, ⟨i, hi⟩, hay⟩ b ⟨z, hz, _, hbz⟩ p q hp hq
    refine ⟨fun t => p*y t + q*z t, fun t => add_nonneg
      (mul_nonneg hp.le (hy t)) (mul_nonneg hq.le (hz t)),
      ⟨i, add_pos_of_pos_of_nonneg (mul_pos hp hi) (mul_nonneg hq.le (hz i))⟩, ?_⟩
    intro j
    simp only [hay, hbz, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    ring
  by_contra hn
  have hnz : ∀ a ∈ C, ∃ j ∈ (Finset.univ : Finset I), a j ≠ 0 := by
    rintro a ⟨y, hy, hp, he⟩
    by_contra! hz
    exact hn ⟨y, hy, hp, fun j => by simpa [← he j] using hz j (Finset.mem_univ j)⟩
  let S := Finset.univ.image A
  have hS : ∀ a ∈ S, a ∈ C := by
    intro a ha
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp ha
    refine ⟨fun k => if k = t then 1 else 0, fun k => ?_, ⟨t, by simp⟩, fun j => ?_⟩
    · by_cases hk : k = t <;> simp [hk]
    · simp [ite_mul]
  obtain ⟨x, hx⟩ := cone_test Finset.univ C hc hnz S hS
  exact h ⟨x, fun t => hx (A t) (Finset.mem_image_of_mem A (Finset.mem_univ t))⟩

variable {I : Type} [Fintype I]

def act (A : I → I → ℚ) (x : I → ℚ) (i : I) := ∑ j, A i j * x j

theorem common_on_tails (N : I → I → ℚ) (H : Finset I) (w : I → ℚ)
    (hw : ∀ j, 0 ≤ w j) (hwN : ∀ i ∉ H, 0 < act N w i)
    (hn : ¬ ∃ x : I → ℚ, (∀ j, 0 < x j) ∧ ∀ i, 0 < act N x i) :
    ∃ α : I → ℚ, (∀ i, 0 ≤ α i) ∧ (∀ i ∉ H, α i = 0) ∧
      (∃ i ∈ H, 0 < α i) ∧ ∀ z : I → ℚ, (∀ j, 0 ≤ z j) →
        (∀ i ∉ H, 0 ≤ act N z i) → (∑ i, α i * act N z i) ≤ 0 := by
  classical
  let A : I ⊕ I → I → ℚ := Sum.elim N (fun i j => if i = j then 1 else 0)
  have noA : ¬ ∃ x : I → ℚ, ∀ t, 0 < ∑ j, A t j * x j := by
    rintro ⟨x, hx⟩
    exact hn ⟨x, fun j => by simpa [A, ite_mul] using hx (.inr j),
      fun i => hx (.inl i)⟩
  obtain ⟨y, hy, ⟨k, hk⟩, he⟩ := gordan_rat A noA
  have eqn (j : I) : (∑ i, y (.inl i) * N i j) + y (.inr j) = 0 := by
    simpa [Fintype.sum_sum_type, A, mul_ite] using he j
  have col (j : I) : (∑ i, y (.inl i) * N i j) ≤ 0 := by
    linarith [eqn j, hy (.inr j)]
  have nonzero : ∃ i, 0 < y (.inl i) := by
    cases k with
    | inl i => exact ⟨i, hk⟩
    | inr j =>
      by_contra! h
      have h0 (i : I) : y (.inl i) = 0 := le_antisymm (h i) (hy _)
      have he' := eqn j
      simp only [h0, zero_mul, Finset.sum_const_zero, zero_add] at he'
      exact (ne_of_gt hk) he'
  have test (z : I → ℚ) (hz : ∀ j, 0 ≤ z j) :
      (∑ i, y (.inl i) * act N z i) ≤ 0 := by
    calc
      _ = ∑ i, ∑ j, (y (.inl i) * N i j) * z j := by
        simp only [act, Finset.mul_sum, mul_assoc]
      _ = ∑ j, (∑ i, y (.inl i) * N i j) * z j := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
      _ ≤ 0 := Finset.sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (col j) (hz j)
  let α (i : I) : ℚ := if i ∈ H then y (.inl i) else 0
  refine ⟨α, fun i => by by_cases hi : i ∈ H <;> simp [α, hi, hy],
    fun i hi => by simp [α, hi], ?_, ?_⟩
  · by_contra! h
    have zeroIn (i : I) (hi : i ∈ H) : y (.inl i) = 0 := by
      exact le_antisymm (by simpa [α, hi] using h i hi) (hy _)
    obtain ⟨i, hi⟩ := nonzero
    have hout : i ∉ H := fun hin => (ne_of_gt hi) (zeroIn i hin)
    have hpos : 0 < ∑ j, y (.inl j) * act N w j := by
      apply Finset.sum_pos' _ ⟨i, Finset.mem_univ _, mul_pos hi (hwN i hout)⟩
      intro j _
      by_cases hj : j ∈ H
      · simp [zeroIn j hj]
      · exact mul_nonneg (hy _) (hwN j hj).le
    exact (not_lt_of_ge (test w hw)) hpos
  · intro z hz hNz
    apply le_trans (Finset.sum_le_sum (g := fun i => y (.inl i) * act N z i) ?_) (test z hz)
    intro i _
    by_cases hi : i ∈ H
    · simp [α, hi]
    · simpa [α, hi] using mul_nonneg (hy (.inl i)) (hNz i hi)

end PruneSeparation



end Problem

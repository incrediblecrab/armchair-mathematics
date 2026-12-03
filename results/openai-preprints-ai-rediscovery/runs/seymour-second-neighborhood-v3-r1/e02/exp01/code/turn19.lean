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

namespace HallExchange

-- Even subsets containing just one of an owner's two slots obey the
-- full Hall lower bound, capped at the size of the full right side.
theorem capped_slots {I V : Type} [DecidableEq I] [DecidableEq V]
    (F : Finset I) (t : I → Finset V)
    (hall : ∀ U ⊆ F, U ≠ F → 2 * U.card ≤ (U.biUnion t).card)
    (D : Finset (I × Bool)) (hD : ∀ a ∈ D, a.1 ∈ F) :
    min D.card (F.biUnion t).card ≤ (D.biUnion (fun a => t a.1)).card := by
  classical
  let U := D.image Prod.fst
  have hu : U ⊆ F := by
    intro i hi
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
    exact hD a ha
  have hs : U.biUnion t ⊆ D.biUnion (fun a => t a.1) := by
    intro w hw
    obtain ⟨i, hi, hw⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_biUnion.mpr ⟨a, ha, hw⟩
  apply le_trans _ (Finset.card_le_card hs)
  by_cases e : U = F
  · rw [e]
    exact min_le_right _ _
  · have hd : D ⊆ U ×ˢ (Finset.univ : Finset Bool) := fun a ha =>
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ha, Finset.mem_univ _⟩
    have hc : D.card ≤ 2 * U.card := by
      simpa [Nat.mul_comm] using Finset.card_le_card hd
    exact (min_le_left _ _).trans (hc.trans (hall U hu e))

-- M is the set of occupied left slots; m maps them onto the eligible rights.
-- From any set Z of free left slots, alternating exchanges can reach every
-- surviving occupied slot even if fewer than |Z| slots are forbidden.
theorem resilient_exchange {I V : Type} [DecidableEq I] [DecidableEq V]
    (L M Z K : Finset I) (t : I → Finset V) (m : I → V)
    (hM : M ⊆ L) (hZ : Z ⊆ L) (hdis : Disjoint Z M) (hsmall : K.card < Z.card)
    (hcover : ∀ i ∈ L, ∀ w ∈ t i, ∃ j ∈ M, m j = w)
    (hcap : ∀ A ⊆ L, min A.card M.card ≤ (A.biUnion t).card) :
    ∀ b ∈ M \ K, ∃ z ∈ Z,
      Relation.ReflTransGen (fun i j => j ∈ M \ K ∧ m j ∈ t i) z b := by
  classical
  let path := Relation.ReflTransGen (fun i j => j ∈ M \ K ∧ m j ∈ t i)
  let D := (M \ K).filter (fun j => ∃ z ∈ Z, path z j)
  let A := Z ∪ D
  let W := D ∪ (M ∩ K)
  have md (i : I) : i ∈ D ↔ i ∈ M \ K ∧ ∃ z ∈ Z, path z i := Finset.mem_filter
  have dM : D ⊆ M := fun i hi => (Finset.mem_sdiff.mp ((md i).mp hi).1).1
  have aL : A ⊆ L := by
    intro i hi
    rcases Finset.mem_union.mp hi with h | h
    · exact hZ h
    · exact hM (dM h)
  have reach (i : I) (hi : i ∈ A) : ∃ z ∈ Z, path z i := by
    rcases Finset.mem_union.mp hi with h | h
    · exact ⟨i, h, Relation.ReflTransGen.refl⟩
    · exact ((md i).mp h).2
  have image_bound : A.biUnion t ⊆ W.image m := by
    intro w hw
    obtain ⟨i, hi, hiw⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨j, hj, he⟩ := hcover i (aL hi) w hiw
    refine Finset.mem_image.mpr ⟨j, ?_, he⟩
    by_cases hk : j ∈ K
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hj, hk⟩)
    · have hkeep := Finset.mem_sdiff.mpr ⟨hj, hk⟩
      obtain ⟨z, hz, hp⟩ := reach i hi
      exact Finset.mem_union_left _ ((md j).mpr
        ⟨hkeep, z, hz, hp.tail ⟨hkeep, he.symm ▸ hiw⟩⟩)
  have bound : min A.card M.card ≤ W.card :=
    (hcap A aL).trans ((Finset.card_le_card image_bound).trans Finset.card_image_le)
  have dis : Disjoint Z D := Finset.disjoint_left.mpr
    fun _ hz hd => Finset.disjoint_left.mp hdis hz (dM hd)
  have ca : A.card = Z.card + D.card := Finset.card_union_of_disjoint dis
  have cw : W.card ≤ D.card + (M ∩ K).card := Finset.card_union_le _ _
  have ck : (M ∩ K).card ≤ K.card :=
    Finset.card_le_card (fun _ h => (Finset.mem_inter.mp h).2)
  intro b hb
  by_contra hn
  obtain ⟨hbM, hbK⟩ := Finset.mem_sdiff.mp hb
  have miss : W ⊆ M.erase b := by
    intro i hi
    rcases Finset.mem_union.mp hi with hd | hk
    · refine Finset.mem_erase.mpr ⟨?_, dM hd⟩
      rintro rfl
      exact hn ((md b).mp hd).2
    · obtain ⟨him, hik⟩ := Finset.mem_inter.mp hk
      exact Finset.mem_erase.mpr ⟨fun e => hbK (e ▸ hik), him⟩
  have cm := Finset.card_le_card miss
  rw [Finset.card_erase_of_mem hbM] at cm
  have pos := Finset.card_pos.mpr ⟨b, hbM⟩
  rcases le_total A.card M.card with h | h
  · rw [min_eq_left h] at bound
    omega
  · rw [min_eq_right h] at bound
    omega

end HallExchange



end Problem

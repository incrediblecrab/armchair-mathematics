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

namespace HallJoint

noncomputable def cover {V : Type} [Fintype V] (r : V → V → Prop)
    (U : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter (fun w => w ∈ U ∨ ∃ u ∈ U, r u w)

theorem mem_cover {V : Type} [Fintype V] {r : V → V → Prop} {U : Finset V} {w : V} :
    w ∈ cover r U ↔ w ∈ U ∨ ∃ u ∈ U, r u w := by
  classical
  simp [cover]

theorem cover_mono_rel {V : Type} [Fintype V] {r q : V → V → Prop}
    (hsub : ∀ u w, q u w → r u w) (U : Finset V) : cover q U ⊆ cover r U := by
  intro w hw
  rcases mem_cover.mp hw with hw | ⟨u, hu, huw⟩
  · exact mem_cover.mpr (Or.inl hw)
  · exact mem_cover.mpr (Or.inr ⟨u, hu, hsub u w huw⟩)

theorem cover_card {V : Type} [Fintype V] {r : V → V → Prop}
    (hr : IsOriented r) (v : V) :
    (cover r (firstNeighbors r v)).card =
      (firstNeighbors r v).card + (secondNeighbors r v).card := by
  classical
  have he : cover r (firstNeighbors r v) = firstNeighbors r v ∪ secondNeighbors r v := by
    ext w
    simp only [mem_cover, firstNeighbors, secondNeighbors, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (hw | ⟨u, hvu, huw⟩)
      · exact Or.inl hw
      · by_cases hw : r v w
        · exact Or.inl hw
        · exact Or.inr ⟨fun e => hr.asymmetric hvu (e ▸ huw), hw, u, hvu, huw⟩
    · rintro (hw | ⟨_, _, hp⟩)
      · exact Or.inl hw
      · exact Or.inr hp
  rw [he, Finset.card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro w hw hs
  simp only [firstNeighbors, secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hw hs
  exact hs.2.1 hw

def EdgeMinimal {V : Type} [Fintype V] (r : V → V → Prop) : Prop :=
  ∀ q : V → V → Prop, (∀ u w, q u w → r u w) → (∃ u w, r u w ∧ ¬ q u w) →
    ∃ v, (firstNeighbors q v).card ≤ (secondNeighbors q v).card

theorem simultaneous_loss_bound {V : Type} [Fintype V] [DecidableEq V]
    {r q : V → V → Prop} (hr : IsOriented r)
    (hb : ∀ v, (secondNeighbors r v).card < (firstNeighbors r v).card)
    (hmin : EdgeMinimal r) (hsub : ∀ u w, q u w → r u w)
    (hstrict : ∃ u w, r u w ∧ ¬ q u w) :
    ∃ v, firstNeighbors q v ≠ firstNeighbors r v ∧
      2 * (firstNeighbors q v).card +
        (cover r (firstNeighbors q v) \ cover q (firstNeighbors q v)).card ≤
        (cover r (firstNeighbors q v)).card := by
  classical
  obtain ⟨v, hv⟩ := hmin q hsub hstrict
  have hq : IsOriented q :=
    ⟨fun u huu => hr.loopless u (hsub u u huu),
     fun {u w} huw hwu => hr.asymmetric (hsub u w huw) (hsub w u hwu)⟩
  have hsize : 2 * (firstNeighbors q v).card ≤ (cover q (firstNeighbors q v)).card := by
    rw [cover_card hq]
    omega
  have hs := cover_mono_rel hsub (firstNeighbors q v)
  have hc := Finset.card_le_card hs
  refine ⟨v, ?_, ?_⟩
  · intro he
    rw [he] at hsize hc
    rw [cover_card hr] at hc
    have := hb v
    omega
  · have he : (cover r (firstNeighbors q v) \ cover q (firstNeighbors q v)).card +
        (cover q (firstNeighbors q v)).card = (cover r (firstNeighbors q v)).card :=
      Finset.card_sdiff_add_card_eq_card hs
    omega

theorem no_closed_blockers {V : Type} [Fintype V] {r q : V → V → Prop}
    (hr : IsOriented r)
    (hb : ∀ v, (secondNeighbors r v).card < (firstNeighbors r v).card)
    (hmin : EdgeMinimal r) (hsub : ∀ u w, q u w → r u w)
    (hstrict : ∃ u w, r u w ∧ ¬ q u w)
    (htight : ∀ v, firstNeighbors q v ≠ firstNeighbors r v →
      (cover r (firstNeighbors q v)).card = 2 * (firstNeighbors q v).card)
    (hblock : ∀ v, firstNeighbors q v ≠ firstNeighbors r v →
      ∃ w, w ∉ firstNeighbors q v ∧
        (∃ u ∈ firstNeighbors q v, r u w) ∧ (∀ u ∈ firstNeighbors q v, ¬ q u w)) :
    False := by
  classical
  obtain ⟨v, hv, hl⟩ := simultaneous_loss_bound hr hb hmin hsub hstrict
  obtain ⟨w, hw, hreach, hlost⟩ := hblock v hv
  have hgone : w ∈ cover r (firstNeighbors q v) \ cover q (firstNeighbors q v) := by
    refine Finset.mem_sdiff.mpr ⟨mem_cover.mpr (Or.inr hreach), ?_⟩
    intro h
    rcases mem_cover.mp h with h | ⟨u, hu, huw⟩
    · exact hw h
    · exact hlost u hu huw
  have hp := Finset.card_pos.mpr ⟨w, hgone⟩
  rw [htight v hv] at hl
  omega

end HallJoint



end Problem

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

namespace HallBlocker

noncomputable def cover {V : Type} [Fintype V] (r : V → V → Prop)
    (T : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter (fun w => w ∈ T ∨ ∃ u ∈ T, r u w)

theorem mem_cover {V : Type} [Fintype V] {r : V → V → Prop} {T : Finset V} {w : V} :
    w ∈ cover r T ↔ w ∈ T ∨ ∃ u ∈ T, r u w := by
  classical
  simp [cover]

theorem mem_first {V : Type} [Fintype V] {r : V → V → Prop} {v u : V} :
    u ∈ firstNeighbors r v ↔ r v u := by
  classical
  simp [firstNeighbors]

theorem cover_size {V : Type} [Fintype V] {r : V → V → Prop}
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

noncomputable def retained {V : Type} [Fintype V] (r : V → V → Prop) (d : V → V)
    (v : V) : Finset V := by
  classical
  exact (firstNeighbors r v).erase (d v)

theorem mem_retained {V : Type} [Fintype V] {r : V → V → Prop} {d : V → V} {v u : V} :
    u ∈ retained r d v ↔ u ≠ d v ∧ r v u := by
  classical
  simp [retained, mem_first]

def Blocks {V : Type} [Fintype V] (r : V → V → Prop) (d : V → V) (v u : V) : Prop :=
  u ∈ retained r d v ∧ d u ∉ retained r d v ∧ r u (d u) ∧
    ∀ z ∈ retained r d v, r z (d u) → z = u

def EdgeMinimal {V : Type} [Fintype V] (r : V → V → Prop) : Prop :=
  ∀ q : V → V → Prop, (∀ a b, q a b → r a b) → (∃ a b, r a b ∧ ¬ q a b) →
    ∃ v, (firstNeighbors q v).card ≤ (secondNeighbors q v).card

theorem blocker_degeneracy {V : Type} [Fintype V] {r : V → V → Prop}
    (hr : IsOriented r)
    (hb : ∀ v, (secondNeighbors r v).card < (firstNeighbors r v).card)
    (hmin : EdgeMinimal r)
    (d : V → V) (A : Finset V) (hne : A.Nonempty) (hd : ∀ u ∈ A, r u (d u)) :
    ∃ v ∈ A, ∃ B : Finset V, (∀ u, u ∈ B ↔ u ∈ A ∧ Blocks r d v u) ∧
      B.card ≤ 1 ∧
      (B.Nonempty → (firstNeighbors r v).card = (secondNeighbors r v).card + 1 ∧
        cover r (retained r d v) = cover r (firstNeighbors r v)) := by
  classical
  let q : V → V → Prop := fun u w => r u w ∧ (u ∈ A → w ≠ d u)
  obtain ⟨a, ha⟩ := hne
  obtain ⟨v, hgood⟩ := hmin q (fun _ _ h => h.1)
    ⟨a, d a, hd a ha, fun h => h.2 ha rfl⟩
  have hq : IsOriented q :=
    ⟨fun u h => hr.loopless u h.1, fun h h' => hr.asymmetric h.1 h'.1⟩
  have h₂ : 2 * (firstNeighbors q v).card ≤ (cover q (firstNeighbors q v)).card := by
    rw [cover_size hq]
    omega
  have hsub (T : Finset V) : cover q T ⊆ cover r T := by
    intro w hw
    rcases mem_cover.mp hw with h | ⟨u, hu, huw⟩
    · exact mem_cover.mpr (Or.inl h)
    · exact mem_cover.mpr (Or.inr ⟨u, hu, huw.1⟩)
  have hv : v ∈ A := by
    by_contra hn
    have e : firstNeighbors q v = firstNeighbors r v := by
      ext w
      simp only [mem_first, q, hn, false_implies, and_true]
    rw [e] at h₂
    have h := h₂.trans (Finset.card_le_card (hsub _))
    rw [cover_size hr] at h
    have := hb v
    omega
  let T := retained r d v
  let F := firstNeighbors r v
  have he : firstNeighbors q v = T := by
    ext w
    rw [mem_first]
    change q v w ↔ w ∈ retained r d v
    rw [mem_retained]
    exact ⟨fun h => ⟨h.2 hv, h.1⟩, fun h => ⟨h.2, fun _ => h.1⟩⟩
  rw [he] at h₂
  have hT : T ⊆ F := fun _ h => mem_first.mpr (mem_retained.mp h).2
  have hTF : cover r T ⊆ cover r F := by
    intro w hw
    rcases mem_cover.mp hw with h | ⟨u, hu, huw⟩
    · exact mem_cover.mpr (Or.inl (hT h))
    · exact mem_cover.mpr (Or.inr ⟨u, hT hu, huw⟩)
  let B := A.filter (Blocks r d v)
  have hB (u : V) : u ∈ B ↔ u ∈ A ∧ Blocks r d v u := Finset.mem_filter
  have hinj : B.card ≤ (cover r T \ cover q T).card := by
    apply Finset.card_le_card_of_injOn d
    · intro u hu
      obtain ⟨hua, hut, hdt, hrd, huniq⟩ := (hB u).mp hu
      refine Finset.mem_sdiff.mpr ⟨mem_cover.mpr (Or.inr ⟨u, hut, hrd⟩), ?_⟩
      intro hw
      rcases mem_cover.mp hw with h | ⟨z, hz, hzw⟩
      · exact hdt h
      · obtain rfl := huniq z hz hzw.1
        exact hzw.2 hua rfl
    · intro u hu z hz e
      obtain ⟨_, hut, _, hrd, _⟩ := (hB u).mp hu
      obtain ⟨_, _, _, _, huniq⟩ := (hB z).mp hz
      exact huniq u hut (e ▸ hrd)
  have hsum := Finset.card_sdiff_add_card_eq_card (hsub T)
  have hle := Finset.card_le_card hTF
  have hs : (cover r F).card = F.card + (secondNeighbors r v).card := cover_size hr v
  have hc : T.card = F.card - 1 :=
    Finset.card_erase_of_mem (mem_first.mpr (hd v hv))
  have hbad : (secondNeighbors r v).card < F.card := hb v
  refine ⟨v, hv, B, hB, by omega, fun hpos => ?_⟩
  have hp := Finset.card_pos.mpr hpos
  have hrev : (cover r F).card ≤ (cover r T).card := by omega
  exact ⟨by change F.card = _; omega, Finset.eq_of_subset_of_card_le hTF hrev⟩

theorem cycle_forces_supported_mark {V : Type} [Fintype V] {r : V → V → Prop}
    (hr : IsOriented r)
    (hb : ∀ v, (secondNeighbors r v).card < (firstNeighbors r v).card)
    (hmin : EdgeMinimal r) (d : V → V) (A : Finset V) (hne : A.Nonempty)
    (hd : ∀ u ∈ A, r u (d u))
    (hcycle : ∀ v ∈ A, ∃ u ∈ A, Blocks r d v u) :
    ∃ v ∈ A, (firstNeighbors r v).card = (secondNeighbors r v).card + 1 ∧
      ∀ w, (w = d v ∨ w ∈ secondNeighbors r v) →
        ∃ z, z ≠ d v ∧ r v z ∧ r z w := by
  classical
  obtain ⟨v, hv, B, hB, _, hfull⟩ := blocker_degeneracy hr hb hmin d A hne hd
  obtain ⟨u, hu, hblock⟩ := hcycle v hv
  obtain ⟨hgap, he⟩ := hfull ⟨u, (hB u).mpr ⟨hu, hblock⟩⟩
  refine ⟨v, hv, hgap, fun w hw => ?_⟩
  have hmem : w ∈ cover r (firstNeighbors r v) ∧ w ∉ retained r d v := by
    rcases hw with rfl | hs
    · exact ⟨mem_cover.mpr (Or.inl (mem_first.mpr (hd v hv))),
        fun h => (mem_retained.mp h).1 rfl⟩
    · have hp : w ≠ v ∧ ¬ r v w ∧ ∃ z, r v z ∧ r z w := by
        simpa [secondNeighbors] using hs
      obtain ⟨z, hz, hzw⟩ := hp.2.2
      exact ⟨mem_cover.mpr (Or.inr ⟨z, mem_first.mpr hz, hzw⟩),
        fun h => hp.2.1 (mem_retained.mp h).2⟩
  have h := hmem.1
  rw [← he] at h
  obtain ⟨z, hz, hzw⟩ := (mem_cover.mp h).resolve_left hmem.2
  exact ⟨z, (mem_retained.mp hz).1, (mem_retained.mp hz).2, hzw⟩

end HallBlocker



end Problem

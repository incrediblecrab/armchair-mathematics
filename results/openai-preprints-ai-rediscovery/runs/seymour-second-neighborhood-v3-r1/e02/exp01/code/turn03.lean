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

namespace HallAttack

def Bad {V : Type} [Fintype V] (r : V → V → Prop) : Prop :=
  ∀ v, (secondNeighbors r v).card < (firstNeighbors r v).card

def prune {V : Type} (r : V → V → Prop) (v : V) (T : Finset V) (a b : V) : Prop :=
  r a b ∧ (a = v → b ∈ T)

noncomputable def closedRange {V : Type} [Fintype V] (r : V → V → Prop)
    (T : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter (fun w => w ∈ T ∨ ∃ u ∈ T, r u w)

theorem memFirst {V : Type} [Fintype V] {r : V → V → Prop} {a b : V} :
    b ∈ firstNeighbors r a ↔ r a b := by
  classical
  simp [firstNeighbors]

theorem memSecond {V : Type} [Fintype V] {r : V → V → Prop} {a b : V} :
    b ∈ secondNeighbors r a ↔ b ≠ a ∧ ¬ r a b ∧ ∃ c, r a c ∧ r c b := by
  classical
  simp [secondNeighbors]

theorem memRange {V : Type} [Fintype V] {r : V → V → Prop} {T : Finset V} {w : V} :
    w ∈ closedRange r T ↔ w ∈ T ∨ ∃ u ∈ T, r u w := by
  classical
  simp [closedRange]

theorem prune_oriented {V : Type} {r : V → V → Prop} (hr : IsOriented r)
    (v : V) (T : Finset V) : IsOriented (prune r v T) :=
  ⟨fun a haa => hr.loopless a haa.1, fun hab hba => hr.asymmetric hab.1 hba.1⟩

theorem prune_elsewhere {V : Type} [Fintype V] {r : V → V → Prop}
    {v a : V} (ha : a ≠ v) (T : Finset V) :
    firstNeighbors (prune r v T) a = firstNeighbors r a ∧
    secondNeighbors (prune r v T) a ⊆ secondNeighbors r a := by
  constructor
  · ext b
    simp [memFirst, prune, ha]
  · intro b hb
    obtain ⟨hne, hn, c, hac, hcb⟩ := memSecond.mp hb
    exact memSecond.mpr ⟨hne, fun hab => hn ⟨hab, fun h => (ha h).elim⟩,
      c, hac.1, hcb.1⟩

theorem prune_at_source {V : Type} [Fintype V] [DecidableEq V] {r : V → V → Prop}
    (hr : IsOriented r) {v : V} {T : Finset V} (hT : T ⊆ firstNeighbors r v) :
    firstNeighbors (prune r v T) v = T ∧
    closedRange r T = T ∪ secondNeighbors (prune r v T) v := by
  classical
  have ht (u : V) (hu : u ∈ T) := memFirst.mp (hT hu)
  have he (u : V) : prune r v T v u ↔ u ∈ T :=
    ⟨fun h => h.2 rfl, fun hu => ⟨ht u hu, fun _ => hu⟩⟩
  constructor
  · ext u
    exact memFirst.trans (he u)
  · ext w
    rw [memRange, Finset.mem_union, memSecond]
    constructor
    · rintro (hw | ⟨u, hu, huw⟩)
      · exact Or.inl hw
      · by_cases hw : w ∈ T
        · exact Or.inl hw
        · have huv : u ≠ v := fun h => hr.loopless v (h ▸ ht u hu)
          exact Or.inr ⟨fun h => hr.asymmetric (ht u hu) (h ▸ huw),
            fun h => hw ((he w).mp h), u, (he u).mpr hu, huw,
            fun h => (huv h).elim⟩
    · rintro (hw | ⟨_, _, u, hvu, huw⟩)
      · exact Or.inl hw
      · exact Or.inr ⟨u, (he u).mp hvu, huw.1⟩

theorem subset_inequality {V : Type} [Fintype V] {r : V → V → Prop}
    (hr : IsOriented r) (hb : Bad r) {v : V} {T : Finset V}
    (hT : T ⊆ firstNeighbors r v) (hmin : ¬ Bad (prune r v T)) :
    2 * T.card ≤ (closedRange r T).card := by
  classical
  have hv : (firstNeighbors (prune r v T) v).card ≤
      (secondNeighbors (prune r v T) v).card := by
    by_contra! h
    apply hmin
    intro a
    by_cases ha : a = v
    · simpa only [ha] using h
    · obtain ⟨he, hs⟩ := prune_elsewhere (r := r) ha T
      rw [he]
      exact lt_of_le_of_lt (Finset.card_le_card hs) (hb a)
  obtain ⟨he, hs⟩ := prune_at_source hr hT
  have hd : Disjoint T (secondNeighbors (prune r v T) v) := by
    refine Finset.disjoint_left.mpr fun w hw hsw => ?_
    have hw' : w ∈ firstNeighbors (prune r v T) v := by rwa [he]
    exact (memSecond.mp hsw).2.1 (memFirst.mp hw')
  rw [hs, Finset.card_union_of_disjoint hd]
  rw [he] at hv
  omega

theorem range_full {V : Type} [Fintype V] {r : V → V → Prop}
    (hr : IsOriented r) (v : V) :
    (closedRange r (firstNeighbors r v)).card =
      (firstNeighbors r v).card + (secondNeighbors r v).card := by
  classical
  have he : prune r v (firstNeighbors r v) = r := by
    funext a b
    apply propext
    exact ⟨And.left, fun hab => ⟨hab, fun e => memFirst.mpr (e ▸ hab)⟩⟩
  have hs := (prune_at_source hr (v := v) (T := firstNeighbors r v) (fun _ h => h)).2
  rw [he] at hs
  rw [hs, Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr fun w hw hs' => (memSecond.mp hs').2.1 (memFirst.mp hw)

theorem match_slots {V : Type} [Fintype V] {r : V → V → Prop} {F : Finset V}
    (hproper : ∀ U ⊆ F, U ≠ F → 2 * U.card ≤ (closedRange r U).card)
    (D : Finset (V × Bool)) (hD : ∀ a ∈ D, a.1 ∈ F)
    (hcap : D.card ≤ (closedRange r F).card) :
    ∃ f : ↥D → V, Function.Injective f ∧ ∀ a, f a = a.val.1 ∨ r a.val.1 (f a) := by
  classical
  let p (a : ↥D) := a.val.1
  let t (a : ↥D) := Finset.univ.filter (fun w => w = p a ∨ r (p a) w)
  have hc (s : Finset ↥D) : s.card ≤ (s.biUnion t).card := by
    let U := s.image p
    have hu : U ⊆ F := by
      intro u hmem
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hmem
      exact hD a.val a.property
    have hs : s.card ≤ (U ×ˢ (Finset.univ : Finset Bool)).card := by
      apply Finset.card_le_card_of_injOn (fun a : ↥D => a.val)
      · intro a ha
        exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem p ha, Finset.mem_univ _⟩
      · intro a _ b _ he
        exact Subtype.ext he
    have hsub : closedRange r U ⊆ s.biUnion t := by
      intro w hw
      rcases memRange.mp hw with hw | ⟨u, hu', huw⟩
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw
        exact Finset.mem_biUnion.mpr ⟨a, ha, by simp [t]⟩
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu'
        exact Finset.mem_biUnion.mpr ⟨a, ha, by simp [t, huw]⟩
    apply le_trans _ (Finset.card_le_card hsub)
    by_cases h : U = F
    · rw [h]
      exact le_trans (by simpa using Finset.card_le_univ s : s.card ≤ D.card) hcap
    · apply le_trans _ (hproper U hu h)
      simpa [Nat.mul_comm] using hs
  obtain ⟨f, hf, hm⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hc
  exact ⟨f, hf, fun a => by simpa [t, p] using hm a⟩

end HallAttack



end Problem

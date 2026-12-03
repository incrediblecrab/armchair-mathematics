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


open scoped Classical

def restrictOff {V : Type} (r : V → V → Prop) (S : Finset V) :
    {x : V // x ∉ S} → {x : V // x ∉ S} → Prop :=
  fun x y => r x.val y.val

def offEmbedding {V : Type} (S : Finset V) : {x : V // x ∉ S} ↪ V :=
  ⟨Subtype.val, Subtype.val_injective⟩

noncomputable def lostVia {V : Type} [Fintype V] (r : V → V → Prop)
    (v : V) (S : Finset V) : Finset V := by
  classical
  exact (secondNeighbors r v \ S).filter (fun w => ∀ u, r v u → r u w → u ∈ S)

theorem memSecond_iff {V : Type} [Fintype V] (r : V → V → Prop) (v w : V) :
    w ∈ secondNeighbors r v ↔ w ≠ v ∧ ¬ r v w ∧ ∃ u, r v u ∧ r u w := by
  classical
  simp [secondNeighbors]

theorem first_map_off {V : Type} [Fintype V] (r : V → V → Prop)
    (S : Finset V) (v : {x : V // x ∉ S}) :
    (firstNeighbors (restrictOff r S) v).map (offEmbedding S) =
      firstNeighbors r v.val \ S := by
  classical
  ext w
  simp only [Finset.mem_map, Finset.mem_sdiff, firstNeighbors,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, h, rfl⟩
    exact ⟨h, u.property⟩
  · rintro ⟨h, hw⟩
    exact ⟨⟨w, hw⟩, h, rfl⟩

theorem second_map_off {V : Type} [Fintype V] (r : V → V → Prop)
    (S : Finset V) (v : {x : V // x ∉ S}) :
    (secondNeighbors (restrictOff r S) v).map (offEmbedding S) =
      (secondNeighbors r v.val \ S) \ lostVia r v.val S := by
  classical
  ext w
  simp only [Finset.mem_map, Finset.mem_sdiff]
  constructor
  · rintro ⟨w', hw', rfl⟩
    obtain ⟨hne, hn, u, hu, huw⟩ := (memSecond_iff _ _ _).1 hw'
    refine ⟨⟨(memSecond_iff _ _ _).2 ⟨?_, hn, u.val, hu, huw⟩, w'.property⟩, ?_⟩
    · exact fun h => hne (Subtype.ext h)
    · intro h
      exact u.property ((Finset.mem_filter.mp h).2 u.val hu huw)
  · rintro ⟨⟨hw, hwS⟩, hnLost⟩
    obtain ⟨hne, hn, _⟩ := (memSecond_iff _ _ _).1 hw
    have hex : ∃ u, u ∉ S ∧ r v.val u ∧ r u w := by
      by_contra h
      apply hnLost
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_sdiff.mpr ⟨hw, hwS⟩, ?_⟩
      intro u hvu huw
      by_contra hu
      exact h ⟨u, hu, hvu, huw⟩
    obtain ⟨u, hu, hvu, huw⟩ := hex
    refine ⟨⟨w, hwS⟩, (memSecond_iff _ _ _).2 ?_, rfl⟩
    exact ⟨fun h => hne (congrArg Subtype.val h), hn, ⟨u, hu⟩, hvu, huw⟩

def GoodAt {V : Type} [Fintype V] (r : V → V → Prop) (v : V) : Prop :=
  (firstNeighbors r v).card ≤ (secondNeighbors r v).card

noncomputable def gap {V : Type} [Fintype V] (r : V → V → Prop) (v : V) : ℕ :=
  (firstNeighbors r v).card - (secondNeighbors r v).card

structure MinimalBad {V : Type} [Fintype V] (r : V → V → Prop) : Prop where
  oriented : IsOriented r
  bad : ∀ v, (secondNeighbors r v).card < (firstNeighbors r v).card
  smaller : ∀ (W : Type) [Fintype W] [Nonempty W] (q : W → W → Prop),
    Fintype.card W < Fintype.card V → IsOriented q → ∃ w, GoodAt q w

theorem splitCard {V : Type} [DecidableEq V] (T S : Finset V) :
    (T \ S).card + (T ∩ S).card = T.card := by
  have hd : Disjoint (T \ S) (T ∩ S) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hy).2
  have hu : (T \ S) ∪ (T ∩ S) = T := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  rw [← Finset.card_union_of_disjoint hd, hu]

theorem good_off_iff {V : Type} [Fintype V] (r : V → V → Prop)
    (S : Finset V) (v : {x : V // x ∉ S})
    (hb : (secondNeighbors r v.val).card ≤ (firstNeighbors r v.val).card) :
    GoodAt (restrictOff r S) v ↔
      gap r v.val + (secondNeighbors r v.val ∩ S).card + (lostVia r v.val S).card ≤
        (firstNeighbors r v.val ∩ S).card := by
  classical
  have ha := congrArg Finset.card (first_map_off r S v)
  have hc := congrArg Finset.card (second_map_off r S v)
  simp only [Finset.card_map] at ha hc
  have hA := splitCard (firstNeighbors r v.val) S
  have hB := splitCard (secondNeighbors r v.val) S
  have hL := splitCard (secondNeighbors r v.val \ S) (lostVia r v.val S)
  have hsub : lostVia r v.val S ⊆ secondNeighbors r v.val \ S :=
    Finset.filter_subset _ _
  rw [Finset.inter_eq_right.mpr hsub] at hL
  unfold GoodAt gap
  omega

theorem deletion_witness {V : Type} [Fintype V] (r : V → V → Prop)
    (h : MinimalBad r) (S : Finset V) (hs : S.Nonempty) (ho : ∃ y, y ∉ S) :
    ∃ v, v ∉ S ∧
      gap r v + (secondNeighbors r v ∩ S).card + (lostVia r v S).card ≤
        (firstNeighbors r v ∩ S).card := by
  classical
  obtain ⟨x, hx⟩ := hs
  obtain ⟨y, hy⟩ := ho
  let W := {z : V // z ∉ S}
  let : Nonempty W := ⟨⟨y, hy⟩⟩
  have hns : ¬ Function.Surjective (offEmbedding S) := by
    intro hs'
    obtain ⟨z, hz⟩ := hs' x
    change z.val = x at hz
    exact z.property (hz ▸ hx)
  have hlt : Fintype.card W < Fintype.card V :=
    Fintype.card_lt_of_injective_not_surjective (offEmbedding S)
      (offEmbedding S).injective hns
  have hor : IsOriented (restrictOff r S) :=
    ⟨fun z => h.oriented.loopless z.val, fun huv hvu => h.oriented.asymmetric huv hvu⟩
  obtain ⟨v, hv⟩ := h.smaller W (restrictOff r S) hlt hor
  exact ⟨v.val, v.property, (good_off_iff r S v (h.bad v.val).le).mp hv⟩

def CleanArc {V : Type} [Fintype V] (r : V → V → Prop) (v x : V) : Prop :=
  r v x ∧ gap r v = 1 ∧ lostVia r v {x} = ∅

theorem clean_predecessor {V : Type} [Fintype V] (r : V → V → Prop)
    (h : MinimalBad r) (x : V) : ∃ v, CleanArc r v x := by
  classical
  have hpos : 0 < (firstNeighbors r x).card :=
    lt_of_le_of_lt (Nat.zero_le _) (h.bad x)
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
  have hxy : r x y := (Finset.mem_filter.mp hy).2
  have hyx : y ≠ x := fun he => h.oriented.loopless x (he ▸ hxy)
  obtain ⟨v, _, hi⟩ := deletion_witness r h {x} (Finset.singleton_nonempty x)
    ⟨y, by simpa using hyx⟩
  have hg : 0 < gap r v := Nat.sub_pos_of_lt (h.bad v)
  have hcap : (firstNeighbors r v ∩ {x}).card ≤ 1 := by
    have hh : firstNeighbors r v ∩ {x} ⊆ ({x} : Finset V) := Finset.inter_subset_right
    simpa using Finset.card_le_card hh
  obtain ⟨w, hw⟩ := Finset.card_pos.mp
    (show 0 < (firstNeighbors r v ∩ {x}).card by omega)
  obtain ⟨hwA, hwx⟩ := Finset.mem_inter.mp hw
  obtain rfl := Finset.mem_singleton.mp hwx
  exact ⟨v, (Finset.mem_filter.mp hwA).2, by omega, Finset.card_eq_zero.mp (by omega)⟩

def BackClosed {V : Type} (R : V → V → Prop) (k : ℕ) (c : ℕ → V) : Prop :=
  0 < k ∧ c k = c 0 ∧ ∀ i, i < k → R (c (i + 1)) (c i)

theorem closed_segment {V : Type} (R : V → V → Prop) (c : ℕ → V)
    {i j : ℕ} (hij : i < j) (he : c j = c i)
    (hs : ∀ n, i ≤ n → n < j → R (c (n + 1)) (c n)) :
    BackClosed R (j - i) (fun n => c (i + n)) := by
  refine ⟨by omega, ?_, ?_⟩
  · have hi : i + (j - i) = j := by omega
    simpa only [hi, Nat.add_zero] using he
  · intro n hn
    exact hs (i + n) (by omega) (by omega)

theorem minimal_clean_cycle {V : Type} [Fintype V] [Nonempty V] (r : V → V → Prop)
    (h : MinimalBad r) :
    ∃ k c, BackClosed (CleanArc r) k c ∧
      (∀ j d, BackClosed (CleanArc r) j d → k ≤ j) ∧
      Function.Injective (fun i : Fin k => c i.val) := by
  classical
  let p := fun x => Classical.choose (clean_predecessor r h x)
  let a : ℕ → V := fun n => Nat.rec (Classical.choice ‹Nonempty V›) (fun _ v => p v) n
  have step (i : ℕ) : CleanArc r (a (i + 1)) (a i) :=
    Classical.choose_spec (clean_predecessor r h (a i))
  have hn : ¬ Function.Injective (fun i : Fin (Fintype.card V + 1) => a i.val) := by
    intro hi
    have ht := Fintype.card_le_of_injective _ hi
    simpa using ht
  unfold Function.Injective at hn
  push_neg at hn
  obtain ⟨i, j, he, hne⟩ := hn
  have hne' : i.val ≠ j.val := fun e => hne (Fin.ext e)
  have ex : ∃ k, ∃ c, BackClosed (CleanArc r) k c := by
    rcases lt_or_gt_of_ne hne' with hij | hji
    · exact ⟨_, _, closed_segment _ a hij he.symm (fun t _ _ => step t)⟩
    · exact ⟨_, _, closed_segment _ a hji he (fun t _ _ => step t)⟩
  let k := Nat.find ex
  obtain ⟨c, hc⟩ : ∃ c, BackClosed (CleanArc r) k c := Nat.find_spec ex
  have least (j : ℕ) (d : ℕ → V) (hd : BackClosed (CleanArc r) j d) : k ≤ j :=
    Nat.find_min' ex ⟨d, hd⟩
  have distinct (s t : ℕ) (hst : s < t) (ht : t < k) : c s ≠ c t := by
    intro eq
    have hm := least _ _ (closed_segment _ c hst eq.symm
      (fun n _ hn' => hc.2.2 n (by omega)))
    omega
  refine ⟨k, c, hc, least, ?_⟩
  intro s t heq
  apply Fin.ext
  by_contra hst
  rcases lt_or_gt_of_ne hst with e | e
  · exact distinct _ _ e t.isLt heq
  · exact distinct _ _ e s.isLt heq.symm



end Problem

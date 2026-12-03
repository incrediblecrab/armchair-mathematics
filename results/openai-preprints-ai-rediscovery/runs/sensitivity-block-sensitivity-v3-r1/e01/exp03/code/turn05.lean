import Mathlib

open scoped Classical

namespace Problem

noncomputable def flip {I : Type} (x : I → Bool) (B : Finset I) : I → Bool :=
  fun i => if i ∈ B then !(x i) else x i

noncomputable def sensitivityAt {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  (Finset.univ.filter fun i => f (flip x {i}) ≠ f x).card

noncomputable def sensitivity {I : Type} [Fintype I] (f : (I → Bool) → Bool) : ℕ :=
  Finset.univ.sup (sensitivityAt f)

noncomputable def blockSensitivityAt {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  Finset.univ.sup fun blocks : Finset (Finset I) =>
    if (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
        (∀ B ∈ blocks, B.Nonempty ∧ f (flip x B) ≠ f x)
    then blocks.card else 0

noncomputable def blockSensitivity {I : Type} [Fintype I] (f : (I → Bool) → Bool) : ℕ :=
  Finset.univ.sup (blockSensitivityAt f)

def P : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ f : (Fin n → Bool) → Bool,
    (blockSensitivity f : ℝ) ≤ C * (sensitivity f : ℝ) ^ 2


abbrev S2Tuple := ℕ × ℕ × ℕ × ℕ

abbrev S2Directions (q : ℕ) (p : S2Tuple) : Prop :=
  p.1 < 64 ∧ ∃ i j k : Fin q, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    (p.1 ^^^ 2 ^ i.val) = p.2.1 ∧
    (p.1 ^^^ 2 ^ j.val) = p.2.2.1 ∧
    (p.1 ^^^ 2 ^ k.val) = p.2.2.2

def s2TupleAgree (g : ℕ → Bool) (p : S2Tuple) : Bool :=
  (g p.1 == g p.2.1) || (g p.1 == g p.2.2.1) || (g p.1 == g p.2.2.2)

private theorem s2_agree_three {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (hf : sensitivity f ≤ 2) (x : I → Bool)
    {i j k : I} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    f x = f (flip x {i}) ∨ f x = f (flip x {j}) ∨ f x = f (flip x {k}) := by
  classical
  by_contra! h
  let S := Finset.univ.filter (fun l : I => f (flip x {l}) ≠ f x)
  have hsub : ({i,j,k} : Finset I) ⊆ S := by
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm h.1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm h.2.1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm h.2.2⟩
  have hle : S.card ≤ 2 :=
    (Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ x)).trans hf
  have hcard := Finset.card_le_card hsub
  simp [hij,hik,hjk] at hcard
  omega

def s2MaskBits (q m : ℕ) : Finset (Fin q) :=
  Finset.univ.filter fun i => m.testBit i.val = true

noncomputable def s2MaskPoint {I : Type} {q : ℕ} (e : Fin q ↪ I)
    (x : I → Bool) (m : ℕ) : I → Bool :=
  flip x ((s2MaskBits q m).map e)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem s2BitTable : ∀ (v : Fin 64) (k t : Fin 6),
    (v.val ^^^ 2 ^ k.val).testBit t.val =
      (if t.val = k.val then !(v.val.testBit t.val) else v.val.testBit t.val) := by
  decide

private theorem s2Mask_neighbor {I : Type} {q : ℕ} (hq : q ≤ 6)
    (e : Fin q ↪ I) (x : I → Bool) (v : ℕ) (hv : v < 64) (k : Fin q) :
    s2MaskPoint e x (v ^^^ 2 ^ k.val) = flip (s2MaskPoint e x v) {e k} := by
  classical
  funext l
  by_cases hl : ∃ t : Fin q, e t = l
  · obtain ⟨t,rfl⟩ := hl
    have hb : (v ^^^ 2 ^ k.val).testBit t.val =
        (if t.val = k.val then !(v.testBit t.val) else v.testBit t.val) :=
      s2BitTable ⟨v,hv⟩ ⟨k.val,lt_of_lt_of_le k.isLt hq⟩ ⟨t.val,lt_of_lt_of_le t.isLt hq⟩
    by_cases ht : t = k
    · subst t
      cases h : v.testBit k.val <;> simp [s2MaskPoint, flip, s2MaskBits, hb, h]
    · have hval : t.val ≠ k.val := fun h => ht (Fin.ext h)
      have he : e t ≠ e k := fun h => ht (e.injective h)
      simp [s2MaskPoint, flip, s2MaskBits, hb, hval, he, ht]
  · have hn (w : ℕ) : l ∉ (s2MaskBits q w).map e := by
      intro hh
      obtain ⟨t,_,he⟩ := Finset.mem_map.mp hh
      exact hl ⟨t,he⟩
    have he : l ≠ e k := fun h => hl ⟨k,h.symm⟩
    simp [s2MaskPoint, flip, hn, he]

theorem s2_restricted_agreement {I : Type} [Fintype I] {q : ℕ} (hq : q ≤ 6)
    (e : Fin q ↪ I) (x : I → Bool) (f : (I → Bool) → Bool) (hf : sensitivity f ≤ 2)
    (p : S2Tuple) (hp : S2Directions q p) :
    s2TupleAgree (fun m => f (s2MaskPoint e x m)) p = true := by
  obtain ⟨v,a,b,c⟩ := p
  obtain ⟨hv,i,j,k,hij,hik,hjk,ha,hb,hc⟩ := hp
  change v ^^^ 2 ^ i.val = a at ha
  change v ^^^ 2 ^ j.val = b at hb
  change v ^^^ 2 ^ k.val = c at hc
  subst a
  subst b
  subst c
  have h := s2_agree_three f hf (s2MaskPoint e x v)
    (i := e i) (j := e j) (k := e k)
    (fun h => hij (e.injective h)) (fun h => hik (e.injective h)) (fun h => hjk (e.injective h))
  simpa only [s2TupleAgree, s2Mask_neighbor hq e x v hv, Bool.or_eq_true, beq_iff_eq,
    or_assoc] using h

private def s2MixedCore : List S2Tuple := [
  (1,0,5,9), (4,5,6,12), (4,5,6,20), (5,4,13,21), (5,7,1,13),
  (6,7,4,2), (6,4,2,14), (6,4,2,22), (8,9,10,24), (9,8,11,13),
  (10,11,14,26), (12,13,14,28), (20,21,22,28), (24,26,16,8), (24,28,16,8)
]

private def s2PairCore : List S2Tuple := [
  (3,2,1,7), (3,2,1,11), (3,2,1,19), (3,2,1,35),
  (6,7,14,38), (6,4,2,22), (10,11,14,42), (10,8,2,26),
  (12,13,8,4), (12,14,8,4), (12,8,4,28), (12,8,4,44),
  (14,10,6,30), (14,10,6,46), (16,18,20,48), (17,16,21,1),
  (17,19,25,49), (18,19,22,50), (18,19,26,50), (18,16,22,2),
  (20,21,28,52), (20,22,16,4), (20,22,28,52), (21,23,29,53),
  (23,19,31,7), (24,26,16,8), (25,27,29,57), (27,31,19,11),
  (28,29,24,20), (30,31,26,22), (36,37,44,52), (36,38,32,4),
  (37,39,33,45), (39,35,47,7), (45,44,47,13), (46,47,42,38),
  (48,49,32,16), (48,50,32,16), (48,52,32,16), (49,53,57,33)
]

private def s2MixedPins (g : ℕ → Bool) : Prop :=
  g 1 ≠ g 0 ∧ g 6 ≠ g 0 ∧ g 24 ≠ g 0 ∧
  g 2 = g 0 ∧ g 4 = g 0 ∧ g 8 = g 0 ∧ g 16 = g 0

private def s2PairPins (g : ℕ → Bool) : Prop :=
  g 3 ≠ g 0 ∧ g 12 ≠ g 0 ∧ g 48 ≠ g 0 ∧
  g 1 = g 0 ∧ g 2 = g 0 ∧ g 4 = g 0 ∧ g 8 = g 0 ∧ g 16 = g 0 ∧ g 32 = g 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem s2_no_mixed_pins (g : ℕ → Bool)
    (hs : ∀ p : S2Tuple, S2Directions 5 p → s2TupleAgree g p = true)
    (hp : s2MixedPins g) : False := by
  have valid : ∀ p ∈ s2MixedCore, S2Directions 5 p := by decide
  have cover : s2MixedCore.all (s2TupleAgree g) = true :=
    List.all_eq_true.mpr fun p hp' => hs p (valid p hp')
  clear hs valid
  unfold s2MixedPins at hp
  simp only [s2MixedCore, List.all_cons, List.all_nil, s2TupleAgree] at cover
  bv_decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem s2_no_pair_pins (g : ℕ → Bool)
    (hs : ∀ p : S2Tuple, S2Directions 6 p → s2TupleAgree g p = true)
    (hp : s2PairPins g) : False := by
  have valid : ∀ p ∈ s2PairCore, S2Directions 6 p := by decide
  have cover : s2PairCore.all (s2TupleAgree g) = true :=
    List.all_eq_true.mpr fun p hp' => hs p (valid p hp')
  clear hs valid
  unfold s2PairPins at hp
  simp only [s2PairCore, List.all_cons, List.all_nil, s2TupleAgree] at cover
  bv_decide

private theorem s2_flip_empty {I : Type} (x : I → Bool) : flip x ∅ = x := by
  funext i
  simp [flip]

theorem s2_three_pairs_excluded {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (hf : sensitivity f ≤ 2) (x : I → Bool) (e : Fin 6 ↪ I)
    (h : ∀ i, f (flip x {e i}) = f x)
    (hp : f (flip x {e 0,e 1}) ≠ f x ∧ f (flip x {e 2,e 3}) ≠ f x ∧
      f (flip x {e 4,e 5}) ≠ f x) : False := by
  classical
  have masks :
      s2MaskBits 6 0 = ∅ ∧ s2MaskBits 6 3 = {0,1} ∧ s2MaskBits 6 12 = {2,3} ∧
      s2MaskBits 6 48 = {4,5} ∧ s2MaskBits 6 1 = {0} ∧ s2MaskBits 6 2 = {1} ∧
      s2MaskBits 6 4 = {2} ∧ s2MaskBits 6 8 = {3} ∧
      s2MaskBits 6 16 = {4} ∧ s2MaskBits 6 32 = {5} := by decide
  obtain ⟨m0,m3,m12,m48,m1,m2,m4,m8,m16,m32⟩ := masks
  apply s2_no_pair_pins _ (s2_restricted_agreement (by decide : 6 ≤ 6) e x f hf)
  simp only [s2PairPins,s2MaskPoint,m0,m3,m12,m48,m1,m2,m4,m8,m16,m32,
    Finset.map_insert,Finset.map_singleton,Finset.map_empty,s2_flip_empty]
  exact ⟨hp.1,hp.2.1,hp.2.2,h 0,h 1,h 2,h 3,h 4,h 5⟩

theorem s2_mixed_excluded {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (hf : sensitivity f ≤ 2) (x : I → Bool) (e : Fin 5 ↪ I)
    (hs : f (flip x {e 0}) ≠ f x) (h : ∀ i : Fin 5, i ≠ 0 → f (flip x {e i}) = f x)
    (hp : f (flip x {e 1,e 2}) ≠ f x ∧ f (flip x {e 3,e 4}) ≠ f x) : False := by
  classical
  have masks :
      s2MaskBits 5 0 = ∅ ∧ s2MaskBits 5 1 = {0} ∧
      s2MaskBits 5 6 = {1,2} ∧ s2MaskBits 5 24 = {3,4} ∧
      s2MaskBits 5 2 = {1} ∧ s2MaskBits 5 4 = {2} ∧
      s2MaskBits 5 8 = {3} ∧ s2MaskBits 5 16 = {4} := by decide
  obtain ⟨m0,m1,m6,m24,m2,m4,m8,m16⟩ := masks
  apply s2_no_mixed_pins _ (s2_restricted_agreement (by decide : 5 ≤ 6) e x f hf)
  simp only [s2MixedPins,s2MaskPoint,m0,m1,m6,m24,m2,m4,m8,m16,
    Finset.map_insert,Finset.map_singleton,Finset.map_empty,s2_flip_empty]
  exact ⟨hs,hp.1,hp.2,h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide)⟩

theorem s2_shrink {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (hf : sensitivity f ≤ 2) (x : I → Bool) (B : Finset I) (hB : f (flip x B) ≠ f x) :
    ∃ T : Finset I, T ⊆ B ∧ T.Nonempty ∧ T.card ≤ 2 ∧ f (flip x T) ≠ f x ∧
      ∀ U : Finset I, U ⊆ T → U.card < T.card → f (flip x U) = f x := by
  classical
  let R (d : ℕ) := ∃ T : Finset I, T ⊆ B ∧ f (flip x T) ≠ f x ∧ T.card = d
  have hex : ∃ d, R d := ⟨B.card,B,by intro i hi; exact hi,hB,rfl⟩
  obtain ⟨T,hTB,hT,hcard⟩ := Nat.find_spec hex
  have hmin (U : Finset I) (hu : U ⊆ T) (hlt : U.card < T.card) :
      f (flip x U) = f x := by
    by_contra nh
    have hU : R U.card := ⟨U,by intro i hi; exact hTB (hu hi),nh,rfl⟩
    have hle := Nat.find_min' hex hU
    omega
  have hn : T.Nonempty := by
    rcases T.eq_empty_or_nonempty with he | hn
    · exact (hT (congrArg f (he ▸ s2_flip_empty x))).elim
    · exact hn
  let S := Finset.univ.filter (fun i : I => f (flip (flip x T) {i}) ≠ f (flip x T))
  have hsub : T ⊆ S := by
    intro i hi
    have herase : flip (flip x T) {i} = flip x (T.erase i) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [flip,hi]
      · simp [flip,hj]
    have hlt : (T.erase i).card < T.card := by
      first
      | exact Finset.card_erase_lt_of_mem hi
      | have hh := Finset.card_erase_add_one hi
        omega
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa only [herase,hmin _ (Finset.erase_subset _ _) hlt] using Ne.symm hT
  have hle : S.card ≤ 2 :=
    (Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ (flip x T))).trans hf
  exact ⟨T,hTB,hn,(Finset.card_le_card hsub).trans hle,hT,hmin⟩

private def s2Example (x : Fin 4 → Bool) : Bool :=
  let m : ℕ := (if x 0 then 1 else 0) + (if x 1 then 2 else 0) +
    (if x 2 then 4 else 0) + (if x 3 then 8 else 0)
  [1,2,3,5,10,12,13,14].contains m

private def s2Flip4 (x : Fin 4 → Bool) (B : Finset (Fin 4)) : Fin 4 → Bool :=
  fun i => if i ∈ B then !(x i) else x i

private theorem s2Flip4_spec (x : Fin 4 → Bool) (B : Finset (Fin 4)) :
    flip x B = s2Flip4 x B := by
  funext i
  by_cases h : i ∈ B <;> simp [flip,s2Flip4,h]

private theorem s2_example_at (x : Fin 4 → Bool) : sensitivityAt s2Example x = 2 := by
  have tab : ∀ a b c d : Bool,
      let y : Fin 4 → Bool := ![a,b,c,d]
      (Finset.univ.filter fun i : Fin 4 => s2Example (s2Flip4 y {i}) ≠ s2Example y).card = 2 := by
    decide
  have hx : ![x 0,x 1,x 2,x 3] = x := by
    funext i
    fin_cases i <;> rfl
  rw [← hx]
  simpa only [sensitivityAt,s2Flip4_spec] using tab (x 0) (x 1) (x 2) (x 3)

private def s2ExampleBlocks : Finset (Finset (Fin 4)) := {{0},{1},{2,3}}

theorem s2_three_attained : ∃ f : (Fin 4 → Bool) → Bool,
    sensitivity f = 2 ∧ 3 ≤ blockSensitivity f := by
  let z : Fin 4 → Bool := fun _ => false
  refine ⟨s2Example,le_antisymm ?_ ?_,?_⟩
  · unfold sensitivity
    exact Finset.sup_le fun x _ => (s2_example_at x).le
  · calc
      2 = sensitivityAt s2Example z := (s2_example_at z).symm
      _ ≤ sensitivity s2Example := Finset.le_sup (f := sensitivityAt s2Example) (Finset.mem_univ z)
  · have hd : ∀ A ∈ s2ExampleBlocks, ∀ B ∈ s2ExampleBlocks, A ≠ B → Disjoint A B := by
      decide
    have hs : ∀ B ∈ s2ExampleBlocks, B.Nonempty ∧ s2Example (flip z B) ≠ s2Example z := by
      simp only [s2Flip4_spec,z]
      decide
    calc
      3 ≤ blockSensitivityAt s2Example z := by
        unfold blockSensitivityAt
        refine le_trans ?_ (Finset.le_sup (Finset.mem_univ s2ExampleBlocks))
        rw [if_pos ⟨hd,hs⟩] <;> decide
      _ ≤ blockSensitivity s2Example :=
        Finset.le_sup (f := blockSensitivityAt s2Example) (Finset.mem_univ z)



end Problem

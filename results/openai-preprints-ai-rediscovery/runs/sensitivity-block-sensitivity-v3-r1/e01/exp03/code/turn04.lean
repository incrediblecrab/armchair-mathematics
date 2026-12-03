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
    have hm (w : ℕ) : e t ∈ (s2MaskBits q w).map e ↔ w.testBit t.val = true := by
      constructor
      · intro hh
        obtain ⟨u,hu,he⟩ := Finset.mem_map.mp hh
        obtain rfl := e.injective he
        exact (Finset.mem_filter.mp hu).2
      · intro hh
        exact Finset.mem_map.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩,rfl⟩
    have hb : (v ^^^ 2 ^ k.val).testBit t.val =
        (if t.val = k.val then !(v.testBit t.val) else v.testBit t.val) :=
      s2BitTable ⟨v,hv⟩ ⟨k.val,lt_of_lt_of_le k.isLt hq⟩ ⟨t.val,lt_of_lt_of_le t.isLt hq⟩
    by_cases ht : t = k
    · subst t
      cases h : v.testBit k.val <;> simp [s2MaskPoint, flip, hm, hb, h]
    · have hval : t.val ≠ k.val := fun h => ht (Fin.ext h)
      have he : e t ≠ e k := fun h => ht (e.injective h)
      simp [s2MaskPoint, flip, hm, hb, hval, he, ht]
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

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem s2_no_single_and_two_pairs (g : ℕ → Bool)
    (hs : ∀ p : S2Tuple, S2Directions 5 p → s2TupleAgree g p = true)
    (hp : g 1 ≠ g 0 ∧ g 6 ≠ g 0 ∧ g 24 ≠ g 0 ∧ g 2 = g 0 ∧ g 4 = g 0 ∧
      g 8 = g 0 ∧ g 16 = g 0) : False := by
  have valid : ∀ p ∈ s2MixedCore, S2Directions 5 p := by decide
  have cover : s2MixedCore.all (s2TupleAgree g) = true :=
    List.all_eq_true.mpr fun p hp' => hs p (valid p hp')
  clear hs valid
  simp only [s2MixedCore, List.all_cons, List.all_nil, s2TupleAgree] at cover
  bv_decide



end Problem

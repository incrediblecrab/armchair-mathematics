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


-- from e01/library/l00
abbrev S2Star := ℕ × ℕ × ℕ × ℕ

def s2Edge (v w : ℕ) : Bool :=
  [1, 2, 4, 8, 16, 32].contains (v ^^^ w)

def s2Star (p : S2Star) : Bool :=
  let (v,a,b,c) := p
  decide (v < 64) && s2Edge v a && s2Edge v b && s2Edge v c &&
    (a != b) && (a != c) && (b != c)

def s2Agree (f : ℕ → Bool) (p : S2Star) : Bool :=
  let (v,a,b,c) := p
  (f v == f a) || (f v == f b) || (f v == f c)

private def s2Core : List S2Star := [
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

theorem s2_noThreePairs (f : ℕ → Bool)
    (hs : ∀ p : S2Star, s2Star p = true → s2Agree f p = true)
    (hp : f 3 = true ∧ f 12 = true ∧ f 48 = true ∧
          f 1 = false ∧ f 2 = false ∧ f 4 = false ∧
          f 8 = false ∧ f 16 = false ∧ f 32 = false) : False := by
  have valid : s2Core.all s2Star = true := by decide
  have cover : s2Core.all (s2Agree f) = true := by
    exact List.all_eq_true.mpr fun p hp' => hs p (List.all_eq_true.mp valid p hp')
  clear hs valid
  simp only [s2Core, List.all_cons, List.all_nil, s2Agree] at cover
  bv_decide

namespace SepWidth

variable {I T : Type} [Fintype I]

theorem pack_le {f : (I → Bool) → Bool} {x : I → Bool} (G : Finset (Finset I))
    (hd : ∀ A ∈ G, ∀ B ∈ G, A ≠ B → Disjoint A B)
    (hh : ∀ B ∈ G, B.Nonempty ∧ f (flip x B) ≠ f x) :
    G.card ≤ blockSensitivityAt f x := by
  classical
  unfold blockSensitivityAt
  apply Finset.le_sup_of_le (Finset.mem_univ G)
  rw [if_pos ⟨hd, hh⟩]

theorem count_witnesses [Fintype T] {f : (I → Bool) → Bool} {x : I → Bool}
    (S : T → Finset I) (hd : ∀ ⦃a b⦄, a ≠ b → Disjoint (S a) (S b))
    (hh : ∀ a, (S a).Nonempty ∧ f (flip x (S a)) ≠ f x) :
    Fintype.card T ≤ blockSensitivityAt f x := by
  classical
  have inj : Function.Injective S := by
    intro a b he
    by_contra hn
    obtain ⟨i, hi⟩ := (hh a).1
    exact Finset.disjoint_left.mp (hd hn) hi (he ▸ hi)
  let G := Finset.univ.image S
  have hc : G.card = Fintype.card T := by
    simpa [G] using Finset.card_image_of_injective (Finset.univ : Finset T) inj
  rw [← hc]
  apply pack_le
  · intro A hA B hB hn
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hB
    exact hd (fun e => hn (congrArg S e))
  · intro B hB
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hB
    exact hh a

theorem singletons_le {f : (I → Bool) → Bool} {x : I → Bool} :
    sensitivityAt f x ≤ blockSensitivityAt f x := by
  classical
  let S := Finset.univ.filter fun i : I => f (flip x {i}) ≠ f x
  change S.card ≤ _
  rw [← Fintype.card_coe]
  apply count_witnesses (fun i : S => ({i.val} : Finset I))
  · intro a b hn
    have hne : a.val ≠ b.val := fun e => hn (Subtype.ext e)
    simp [hne]
  · intro a
    exact ⟨Finset.singleton_nonempty _, (Finset.mem_filter.mp a.property).2⟩

def Agrees (D : Finset I) (v x : I → Bool) : Prop :=
  ∀ i ∈ D, x i = v i

theorem true_widths [DecidableEq I] {D : T → Finset I} {v : T → I → Bool}
    {f : (I → Bool) → Bool}
    (repr : ∀ y, f y = true ↔ ∃ a, Agrees (D a) (v a) y)
    (gap : ∀ ⦃a b⦄, a ≠ b →
      2 ≤ ((D a ∩ D b).filter (fun i => v a i ≠ v b i)).card)
    {a : T} {x : I → Bool} (ha : Agrees (D a) (v a) x) :
    sensitivityAt f x = (D a).card ∧ blockSensitivityAt f x = (D a).card := by
  classical
  have hx := (repr x).2 ⟨a, ha⟩
  have far {b : T} (hne : a ≠ b) {i : I}
      (hb : Agrees (D b) (v b) (flip x {i})) : False := by
    have sub : ((D a ∩ D b).filter (fun j => v a j ≠ v b j)) ⊆ {i} := by
      intro j hj
      by_contra hn
      obtain ⟨hjD, hjn⟩ := Finset.mem_filter.mp hj
      obtain ⟨hja, hjb⟩ := Finset.mem_inter.mp hjD
      have e : x j = v b j := by simpa [flip, hn] using hb j hjb
      exact hjn ((ha j hja).symm.trans e)
    have h := (gap hne).trans (Finset.card_le_card sub)
    simpa using h
  have edge (i : I) : f (flip x {i}) ≠ f x ↔ i ∈ D a := by
    constructor
    · intro he
      by_contra hn
      apply he
      rw [hx]
      apply (repr _).2
      refine ⟨a, fun j hj => ?_⟩
      have hji : j ≠ i := fun e => hn (e ▸ hj)
      simpa [flip, hji] using ha j hj
    · intro hi he
      obtain ⟨b, hb⟩ := (repr _).1 (he.trans hx)
      by_cases e : b = a
      · subst b
        have h := hb i hi
        cases hv : v a i <;> simp [flip, ha i hi, hv] at h
      · exact far (Ne.symm e) hb
  have hs : sensitivityAt f x = (D a).card := by
    unfold sensitivityAt
    congr 1
    ext i
    simp [edge]
  have upper : blockSensitivityAt f x ≤ (D a).card := by
    unfold blockSensitivityAt
    apply Finset.sup_le
    intro G _
    split_ifs with h
    · have pick (B : G) : ∃ j : D a, j.val ∈ B.val := by
        by_contra hn
        apply (h.2 B.val B.property).2
        rw [hx]
        apply (repr _).2
        refine ⟨a, fun j hj => ?_⟩
        have hnB : j ∉ B.val := fun hjB => hn ⟨⟨j, hj⟩, hjB⟩
        simpa [flip, hnB] using ha j hj
      choose t ht using pick
      have inj : Function.Injective t := by
        intro B C he
        by_contra hn
        have hd := h.1 B.val B.property C.val C.property (fun e => hn (Subtype.ext e))
        have hB := ht B
        rw [he] at hB
        exact Finset.disjoint_left.mp hd hB (ht C)
      simpa using Fintype.card_le_of_injective t inj
    · exact Nat.zero_le _
  exact ⟨hs, le_antisymm upper (hs ▸ singletons_le)⟩

end SepWidth



end Problem

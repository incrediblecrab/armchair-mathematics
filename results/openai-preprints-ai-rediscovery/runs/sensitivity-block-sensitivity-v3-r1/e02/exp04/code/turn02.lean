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

namespace Sep

variable {T I : Type} [DecidableEq I]

def Fits (P N : Finset I) (x : I → Bool) : Prop :=
  (∀ i ∈ P, x i = true) ∧ (∀ i ∈ N, x i = false)

noncomputable def dnf (pos neg : T → Finset I) (x : I → Bool) : Bool := by
  classical
  exact decide (∃ a, Fits (pos a) (neg a) x)

theorem dnf_true {pos neg : T → Finset I} {x : I → Bool} :
    dnf pos neg x = true ↔ ∃ a, Fits (pos a) (neg a) x := by
  classical
  simp [dnf]

theorem fits_glue {P N A B : Finset I} {x : I → Bool}
    (hd : Disjoint A B) (ha : Fits P N (flip x A)) (hb : Fits P N (flip x B)) :
    Fits P N x := by
  have glue (i : I) (v : Bool) (u : flip x A i = v) (w : flip x B i = v) :
      x i = v := by
    by_cases h : i ∈ A
    · have h' : i ∉ B := Finset.disjoint_left.mp hd h
      simpa [flip, h'] using w
    · simpa [flip, h] using u
  exact ⟨fun i hi => glue i true (ha.1 i hi) (hb.1 i hi),
         fun i hi => glue i false (ha.2 i hi) (hb.2 i hi)⟩

def clash (pos neg : T → Finset I) (a b : T) : Finset I :=
  (neg a ∩ pos b) ∪ (neg b ∩ pos a)

theorem clash_subset {pos neg : T → Finset I} {a b : T} {A B : Finset I}
    {x : I → Bool} (ha : Fits (pos a) (neg a) (flip x A))
    (hb : Fits (pos b) (neg b) (flip x B)) :
    clash pos neg a b ⊆ A ∪ B := by
  intro i hi
  by_contra hn
  have hA : i ∉ A := fun h => hn (Finset.mem_union_left _ h)
  have hB : i ∉ B := fun h => hn (Finset.mem_union_right _ h)
  rcases Finset.mem_union.mp hi with h | h
  · have u := ha.2 i (Finset.mem_inter.mp h).1
    have v := hb.1 i (Finset.mem_inter.mp h).2
    simp [flip, hA, hB] at u v
    simp [u] at v
  · have u := hb.2 i (Finset.mem_inter.mp h).1
    have v := ha.1 i (Finset.mem_inter.mp h).2
    simp [flip, hA, hB] at u v
    simp [u] at v

theorem false_sensitivity_le_one [Fintype I] {pos neg : T → Finset I}
    (hsep : ∀ ⦃a b⦄, a ≠ b → 3 ≤ (clash pos neg a b).card)
    {x : I → Bool} (hx : dnf pos neg x = false) :
    sensitivityAt (dnf pos neg) x ≤ 1 := by
  classical
  unfold sensitivityAt
  apply Finset.card_le_one.mpr
  intro i hi j hj
  by_contra hij
  have hit {r : I} (hr : dnf pos neg (flip x {r}) ≠ dnf pos neg x) :
      ∃ a, Fits (pos a) (neg a) (flip x {r}) := by
    apply dnf_true.mp
    simpa [hx] using hr
  obtain ⟨a, ha⟩ := hit (Finset.mem_filter.mp hi).2
  obtain ⟨b, hb⟩ := hit (Finset.mem_filter.mp hj).2
  by_cases hab : a = b
  · subst b
    have hd : Disjoint ({i} : Finset I) {j} := by simp [hij]
    have h := dnf_true.mpr ⟨a, fits_glue hd ha hb⟩
    simp [hx] at h
  · have h := (hsep hab).trans (Finset.card_le_card (clash_subset ha hb))
    have h' := h.trans (Finset.card_union_le ({i} : Finset I) {j})
    simp at h'

theorem false_blockSensitivity_le_terms [Fintype T] [Fintype I]
    {pos neg : T → Finset I} {x : I → Bool} (hx : dnf pos neg x = false) :
    blockSensitivityAt (dnf pos neg) x ≤ Fintype.card T := by
  classical
  unfold blockSensitivityAt
  apply Finset.sup_le
  intro G _
  split_ifs with h
  · have hit (B : G) : ∃ a, Fits (pos a) (neg a) (flip x B.val) := by
      apply dnf_true.mp
      simpa [hx] using (h.2 B.val B.property).2
    choose t ht using hit
    have hinj : Function.Injective t := by
      intro A B he
      by_contra hn
      have hne : A.val ≠ B.val := fun e => hn (Subtype.ext e)
      have hd := h.1 A.val A.property B.val B.property hne
      have hB := ht B
      rw [← he] at hB
      have htrue := dnf_true.mpr ⟨t A, fits_glue hd (ht A) hB⟩
      simp [hx] at htrue
    simpa using Fintype.card_le_of_injective t hinj
  · exact Nat.zero_le _

end Sep



end Problem

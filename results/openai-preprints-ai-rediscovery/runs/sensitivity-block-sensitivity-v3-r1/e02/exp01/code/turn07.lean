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

namespace PS
noncomputable section
variable {I : Type} [Fintype I]

def dirs (f : (I → Bool) → Bool) (x : I → Bool) : Finset I :=
  Finset.univ.filter fun i => f (flip x {i}) ≠ f x

def outside (f : (I → Bool) → Bool) (x : I → Bool) (A : Finset I) : Finset I :=
  dirs f (flip x A) \ A

def guards (f : (I → Bool) → Bool) (x : I → Bool) (S : Finset I) : Finset I :=
  S.biUnion fun j => outside f x {j}

structure Profile (f : (I → Bool) → Bool) (x : I → Bool)
    (S : Finset I) (D : Finset (Finset I)) : Prop where
  singles : ∀ j ∈ S, f (flip x {j}) ≠ f x
  pairs : ∀ A ∈ D, f (flip x A) ≠ f x
  two : ∀ A ∈ D, A.card = 2
  apart : ∀ A ∈ D, ∀ B ∈ D, A ≠ B → Disjoint A B
  sep : ∀ A ∈ D, ∀ i ∈ A, i ∉ S

def Bound (f : (I → Bool) → Bool) (a k : ℕ) : Prop :=
  ∀ x S D, Profile f x S D → S.card = a → D.card ≤ k

end
end PS

namespace MS
noncomputable section
set_option linter.unusedSectionVars false
variable {I : Type} [Fintype I]

def Pack (f : (I → Bool) → Bool) (x : I → Bool) (H : Finset (Finset I)) : Prop :=
  (∀ A ∈ H, ∀ B ∈ H, A ≠ B → Disjoint A B) ∧
  (∀ B ∈ H, B.Nonempty ∧ f (flip x B) ≠ f x)

def cost (H : Finset (Finset I)) : ℕ := ∑ A ∈ H, A.card
def ones (H : Finset (Finset I)) : Finset (Finset I) := H.filter fun A => A.card = 1
def twos (H : Finset (Finset I)) : Finset (Finset I) := H.filter fun A => A.card = 2
def singles (H : Finset (Finset I)) : Finset I := (ones H).biUnion id
def threes (H : Finset (Finset I)) : Finset (Finset I) := H.filter fun A => A.card = 3

variable {f : (I → Bool) → Bool} {x : I → Bool} {H : Finset (Finset I)}

theorem triple_cover (h : Pack f x H) (p : PS.Profile f x (singles H) (twos H))
    (cap : PS.Bound f (singles H).card (twos H).card)
    (min1 : ∀ B ∈ threes H, ∀ i ∈ B, f (flip x {i}) = f x)
    (persist : ∀ (A : Finset I) (i : I), i ∉ A → f (flip x A) ≠ f x →
      f (flip x {i}) = f x → i ∉ PS.outside f x A →
      f (flip (flip x {i}) A) ≠ f (flip x {i})) :
    (threes H).biUnion id ⊆
      PS.guards f x (singles H) ∪ (twos H).biUnion (PS.outside f x) := by
  intro i hi
  obtain ⟨B,hB,hi⟩ := Finset.mem_biUnion.mp hi
  change i ∈ B at hi
  obtain ⟨hb,h3⟩ := Finset.mem_filter.mp hB
  by_contra hv
  have hnG : i ∉ PS.guards f x (singles H) := fun hh => hv (Finset.mem_union_left _ hh)
  have hnP : i ∉ (twos H).biUnion (PS.outside f x) := fun hh => hv (Finset.mem_union_right _ hh)
  have base := min1 B hB i hi
  have dis {A : Finset I} (hA : A ∈ twos H) : Disjoint B A := by
    obtain ⟨ha,h2⟩ := Finset.mem_filter.mp hA
    exact h.1 B hb A ha (by intro he; rw [he] at h3; omega)
  have sep {k : I} (hk : k ∈ B) : k ∉ singles H := by
    intro hs
    obtain ⟨A,hA,hkA⟩ := Finset.mem_biUnion.mp hs
    obtain ⟨ha,h1⟩ := Finset.mem_filter.mp hA
    exact Finset.disjoint_left.mp (h.1 B hb A ha (by rintro rfl; omega)) hk hkA
  let C := B.erase i
  have c2 : C.card = 2 := by simp [C, Finset.card_erase_of_mem hi, h3]
  have hsub : C ⊆ B := Finset.erase_subset _ _
  have fresh : C ∉ twos H := by
    intro hc
    obtain ⟨k,hk⟩ := Finset.card_pos.mp (show 0 < C.card by omega)
    exact Finset.disjoint_left.mp (dis hc) (hsub hk) hk
  have back : flip (flip x {i}) C = flip x B := by
    funext j
    by_cases he : j = i
    · subst j
      simp [C, flip, hi]
    · simp [C, flip, he]
  have pp : PS.Profile f (flip x {i}) (singles H) (insert C (twos H)) := by
    constructor
    · intro k hk
      apply persist {k} i (fun hh => sep hi ((Finset.mem_singleton.mp hh).symm ▸ hk))
        (p.singles k hk) base
      exact fun he => hnG (Finset.mem_biUnion.mpr ⟨k,hk,he⟩)
    · intro A hA
      rcases Finset.mem_insert.mp hA with he | hm
      · rw [he,back,base]
        exact (h.2 B hb).2
      · exact persist A i (Finset.disjoint_left.mp (dis hm) hi) (p.pairs A hm) base
          (fun he => hnP (Finset.mem_biUnion.mpr ⟨A,hm,he⟩))
    · intro A hA
      rcases Finset.mem_insert.mp hA with he | hm
      · simpa only [he] using c2
      · exact p.two A hm
    · intro A hA T hT hn
      by_cases he : A = C
      · subst A
        exact (dis ((Finset.mem_insert.mp hT).resolve_left hn.symm)).mono_left hsub
      · have ham := (Finset.mem_insert.mp hA).resolve_left he
        by_cases ht : T = C
        · subst T
          exact ((dis ham).mono_left hsub).symm
        · exact p.apart A ham T ((Finset.mem_insert.mp hT).resolve_left ht) hn
    · intro A hA k hk
      rcases Finset.mem_insert.mp hA with he | hm
      · subst A
        exact sep (hsub hk)
      · exact p.sep A hm k hk
  have hh := cap _ _ _ pp rfl
  rw [Finset.card_insert_of_notMem fresh] at hh
  omega

theorem joint_cover_count (h : Pack f x H)
    (hP : (twos H).biUnion id ⊆ PS.guards f x (singles H))
    (hT : (threes H).biUnion id ⊆ PS.guards f x (singles H) ∪
      (twos H).biUnion (PS.outside f x))
    (hG : (PS.guards f x (singles H)).card ≤ (singles H).card * (sensitivity f - 1))
    (hE : ∀ A ∈ twos H, (PS.outside f x A).card ≤ sensitivity f - 2) :
    2 * (twos H).card + 3 * (threes H).card ≤
      (singles H).card * (sensitivity f - 1) + (twos H).card * (sensitivity f - 2) := by
  let P2 := (twos H).biUnion id
  let P3 := (threes H).biUnion id
  let G := PS.guards f x (singles H)
  let E := (twos H).biUnion (PS.outside f x)
  have hd : Disjoint P2 P3 := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨A,hA,hi⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨B,hB,hj⟩ := Finset.mem_biUnion.mp hj
    obtain ⟨ha,h2⟩ := Finset.mem_filter.mp hA
    obtain ⟨hb,h3⟩ := Finset.mem_filter.mp hB
    exact Finset.disjoint_left.mp (h.1 A ha B hb (by rintro rfl; omega)) hi hj
  have sub : P2 ∪ P3 ⊆ G ∪ E := by
    intro i hi
    rcases Finset.mem_union.mp hi with h2 | h3
    · exact Finset.mem_union_left _ (hP h2)
    · exact hT h3
  have size (k : ℕ) : ((H.filter fun A => A.card = k).biUnion id).card =
      (H.filter fun A => A.card = k).card * k := by
    calc
      _ = ∑ A ∈ H.filter (fun A => A.card = k), A.card := by
        apply Finset.card_biUnion
        intro A hA B hB hn
        exact h.1 A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1 hn
      _ = ∑ _A ∈ H.filter (fun A => A.card = k), k := by
        exact Finset.sum_congr rfl fun A hA => (Finset.mem_filter.mp hA).2
      _ = _ := by simp
  have he : E.card ≤ (twos H).card * (sensitivity f - 2) := by
    calc
      _ ≤ ∑ A ∈ twos H, (PS.outside f x A).card := Finset.card_biUnion_le
      _ ≤ ∑ _A ∈ twos H, (sensitivity f - 2) := Finset.sum_le_sum hE
      _ = _ := by simp
  have hh := (Finset.card_le_card sub).trans (Finset.card_union_le G E)
  rw [Finset.card_union_of_disjoint hd] at hh
  have h2 : P2.card = (twos H).card * 2 := size 2
  have h3 : P3.card = (threes H).card * 3 := size 3
  change G.card ≤ _ at hG
  omega

theorem marker (H : Finset (Finset I)) (k w : ℕ) :
    (∑ A ∈ H, if A.card = k then w else 0) = (H.filter fun A => A.card = k).card * w := by
  rw [← Finset.sum_filter]
  simp

theorem lower_all (h : Pack f x H) (hs : (singles H).card = (ones H).card) :
    2 * H.card ≤ cost H + (singles H).card ∧
    3 * H.card ≤ cost H + 2 * (singles H).card + (twos H).card ∧
    4 * H.card ≤ cost H + 3 * (singles H).card + 2 * (twos H).card + (threes H).card := by
  rw [hs]
  have u : (∑ _A ∈ H, (2 : ℕ)) ≤
      ∑ A ∈ H, (A.card + if A.card = 1 then 1 else 0) := by
    apply Finset.sum_le_sum
    intro A ha
    have := Finset.card_pos.mpr (h.2 A ha).1
    split_ifs <;> omega
  have v : (∑ _A ∈ H, (3 : ℕ)) ≤ ∑ A ∈ H, (A.card +
      (if A.card = 1 then 2 else 0) + (if A.card = 2 then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro A ha
    have := Finset.card_pos.mpr (h.2 A ha).1
    split_ifs <;> omega
  have w : (∑ _A ∈ H, (4 : ℕ)) ≤ ∑ A ∈ H, (A.card +
      (if A.card = 1 then 3 else 0) + (if A.card = 2 then 2 else 0) +
      (if A.card = 3 then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro A ha
    have := Finset.card_pos.mpr (h.2 A ha).1
    split_ifs <;> omega
  simp only [Finset.sum_add_distrib, marker, Finset.sum_const, nsmul_eq_mul,
    Nat.cast_id, Nat.mul_one] at u v w
  unfold cost ones twos threes
  omega

end
end MS



end Problem

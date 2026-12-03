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

namespace PC
noncomputable section
set_option linter.unusedSectionVars false

variable {I : Type} [Fintype I]

def dirs (f : (I → Bool) → Bool) (x : I → Bool) : Finset I :=
  Finset.univ.filter fun i => f (flip x {i}) ≠ f x

def outside (f : (I → Bool) → Bool) (x : I → Bool) (A : Finset I) : Finset I :=
  dirs f (flip x A) \ A

structure Profile (f : (I → Bool) → Bool) (x : I → Bool)
    (S : Finset I) (D : Finset (Finset I)) : Prop where
  singles : ∀ j ∈ S, f (flip x {j}) ≠ f x
  pairs : ∀ A ∈ D, f (flip x A) ≠ f x
  two : ∀ A ∈ D, A.card = 2
  apart : ∀ A ∈ D, ∀ B ∈ D, A ≠ B → Disjoint A B
  sep : ∀ A ∈ D, ∀ i ∈ A, i ∉ S

def minimal (f : (I → Bool) → Bool) (x : I → Bool) (D : Finset (Finset I)) : Prop :=
  ∀ A ∈ D, ∀ i ∈ A, f (flip x {i}) = f x

def guards (f : (I → Bool) → Bool) (x : I → Bool) (S : Finset I) : Finset I :=
  S.biUnion fun j => outside f x {j}

def good (f : (I → Bool) → Bool) (x : I → Bool)
    (S : Finset I) (D : Finset (Finset I)) : Finset I :=
  D.biUnion id \ guards f x S

def marked (f : (I → Bool) → Bool) (x : I → Bool)
    (S : Finset I) (D : Finset (Finset I)) : Prop :=
  ∃ i ∈ guards f x S, i ∉ D.biUnion id

def losses (f : (I → Bool) → Bool) (x : I → Bool) (D : Finset (Finset I))
    (i : I) : Finset (Finset I) := D.filter fun A => i ∈ outside f x A

theorem flip_comm_one (x : I → Bool) (A : Finset I) (i : I) :
    flip (flip x {i}) A = flip (flip x A) {i} := by
  funext j
  by_cases h : j = i
  · subst j
    by_cases k : i ∈ A <;> simp [flip, k]
  · simp [flip, h]

theorem flip_erase_one (x : I → Bool) {A : Finset I} {i : I} (hi : i ∈ A) :
    flip (flip x A) {i} = flip x (A.erase i) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [flip, hi]
  · simp [flip, h]

theorem flip_add_back (x : I → Bool) {A : Finset I} {i : I} (hi : i ∈ A) :
    flip (flip x {i}) (A.erase i) = flip x A := by
  funext j
  by_cases h : j = i
  · subst j
    simp [flip, hi]
  · simp [flip, h]

theorem flip_nil (x : I → Bool) : flip x ∅ = x := by funext i; simp [flip]

theorem dir_cap (f : (I → Bool) → Bool) (y : I → Bool) :
    (dirs f y).card ≤ sensitivity f := by
  change sensitivityAt f y ≤ Finset.univ.sup (sensitivityAt f)
  exact Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ y)

theorem outside_cap {f : (I → Bool) → Bool} {x : I → Bool} {A : Finset I}
    (hs : f (flip x A) ≠ f x) (hd : ∀ i ∈ A, f (flip x (A.erase i)) = f x) :
    (outside f x A).card + A.card ≤ sensitivity f := by
  have hh : A ⊆ dirs f (flip x A) := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [flip_erase_one x hi, hd i hi]
      exact Ne.symm hs⟩
  have hc := Finset.card_le_card hh
  have hm := dir_cap f (flip x A)
  rw [outside, Finset.card_sdiff_of_subset hh]
  omega

theorem persists {f : (I → Bool) → Bool} {x : I → Bool} {A : Finset I} {i : I}
    (hi : i ∉ A) (hs : f (flip x A) ≠ f x) (base : f (flip x {i}) = f x)
    (safe : i ∉ outside f x A) : f (flip (flip x {i}) A) ≠ f (flip x {i}) := by
  intro h
  apply safe
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hi⟩
  rw [← flip_comm_one, h, base]
  exact Ne.symm hs

theorem other_coord {B : Finset I} {i : I} (hB : B.card = 2) (hi : i ∈ B) :
    ∃ j ∈ B, B.erase i = {j} := by
  have hc : (B.erase i).card = 1 := by rw [Finset.card_erase_of_mem hi, hB]
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hc
  have hmem : j ∈ B.erase i := by simp [hj]
  exact ⟨j, (Finset.mem_erase.mp hmem).2, hj⟩

theorem count_indicator {α : Type} (H : Finset α) (p : α → Prop) [DecidablePred p] :
    (∑ A ∈ H, if p A then (1 : ℕ) else 0) = (H.filter p).card := by
  rw [← Finset.sum_filter]
  simp

theorem incidence_cap {J : Type} (T : Finset I) (H : Finset J) (E : J → Finset I) :
    (∑ i ∈ T, (H.filter fun A => i ∈ E A).card) ≤ ∑ A ∈ H, (E A).card := by
  calc
    _ = ∑ i ∈ T, ∑ A ∈ H, if i ∈ E A then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      exact (count_indicator H (fun A => i ∈ E A)).symm
    _ = ∑ A ∈ H, ∑ i ∈ T, if i ∈ E A then (1 : ℕ) else 0 := Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro A _
      rw [count_indicator T (fun i => i ∈ E A)]
      apply Finset.card_le_card
      intro i hi
      exact (Finset.mem_filter.mp hi).2

variable {f : (I → Bool) → Bool} {x : I → Bool} {S : Finset I} {D : Finset (Finset I)}

theorem singles_cap (H : Profile f x S D) : S.card ≤ sensitivity f := by
  apply le_trans _ (dir_cap f x)
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.singles i hi⟩

theorem coords_card (H : Profile f x S D) : (D.biUnion id).card = D.card * 2 := by
  calc
    _ = ∑ A ∈ D, A.card := Finset.card_biUnion H.apart
    _ = ∑ _A ∈ D, (2 : ℕ) := Finset.sum_congr rfl H.two
    _ = _ := by simp

theorem guards_cap (H : Profile f x S D) :
    (guards f x S).card ≤ S.card * (sensitivity f - 1) := by
  calc
    _ ≤ ∑ j ∈ S, (outside f x {j}).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ S, (sensitivity f - 1) := by
      apply Finset.sum_le_sum
      intro j hj
      have h := outside_cap (f := f) (x := x) (A := {j}) (H.singles j hj) (by
        intro i hi
        have hij : i = j := Finset.mem_singleton.mp hi
        subst i
        simpa only [Finset.erase_singleton] using congrArg f (flip_nil x))
      simp only [Finset.card_singleton] at h
      omega
    _ = _ := by simp

theorem good_bound (H : Profile f x S D) :
    2 * D.card ≤ (good f x S D).card + S.card * (sensitivity f - 1) := by
  let T := D.biUnion id
  let V := guards f x S
  have hsub : T ⊆ (T \ V) ∪ V := by
    intro i hi
    by_cases h : i ∈ V
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,h⟩)
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have ht : T.card = D.card * 2 := coords_card H
  have hv : V.card ≤ _ := guards_cap H
  change 2 * D.card ≤ (T \ V).card + S.card * (sensitivity f - 1)
  omega

theorem loss_bound (H : Profile f x S D) (hm : minimal f x D) (T : Finset I) :
    (∑ i ∈ T, (losses f x D i).card) ≤ D.card * (sensitivity f - 2) := by
  calc
    _ ≤ ∑ A ∈ D, (outside f x A).card := incidence_cap T D (outside f x)
    _ ≤ ∑ _A ∈ D, (sensitivity f - 2) := by
      apply Finset.sum_le_sum
      intro A hA
      have h := outside_cap (H.pairs A hA) (by
        intro i hi
        obtain ⟨j, hj, he⟩ := other_coord (H.two A hA) hi
        rw [he]
        exact hm A hA j hj)
      rw [H.two A hA] at h
      omega
    _ = _ := by simp

theorem build_profile (H : Profile f x S D) {B : Finset I} {j : I} {K : Finset (Finset I)}
    {y : I → Bool} (hB : B ∈ D) (hj : j ∈ B) (hk : K ⊆ D.erase B)
    (hs : ∀ k ∈ S, f (flip y {k}) ≠ f y) (hn : f (flip y {j}) ≠ f y)
    (hp : ∀ A ∈ K, f (flip y A) ≠ f y) : Profile f y (insert j S) K := by
  have hh (A : Finset I) (hA : A ∈ K) := Finset.mem_erase.mp (hk hA)
  refine ⟨?_, hp, fun A hA => H.two A (hh A hA).2, ?_, ?_⟩
  · intro k h
    rcases Finset.mem_insert.mp h with he | hk'
    · simpa [he] using hn
    · exact hs k hk'
  · intro A hA C hC hne
    exact H.apart A (hh A hA).2 C (hh C hC).2 hne
  · intro A hA k hk' h
    rcases Finset.mem_insert.mp h with he | hS
    · apply Finset.disjoint_left.mp (H.apart A (hh A hA).2 B hB (hh A hA).1) hk'
      simpa [he] using hj
    · exact H.sep A (hh A hA).2 k hk' hS

theorem nonminimal_step (H : Profile f x S D) (hm : ¬ minimal f x D) :
    ∃ S' D', Profile f x S' D' ∧ S'.card = S.card + 1 ∧ D'.card + 1 = D.card := by
  unfold minimal at hm
  push Not at hm
  obtain ⟨B,hB,j,hj,hs⟩ := hm
  refine ⟨insert j S, D.erase B, build_profile H hB hj (fun _ h => h) H.singles hs
    (fun A hA => H.pairs A (Finset.mem_erase.mp hA).2), ?_, ?_⟩
  · exact Finset.card_insert_of_notMem (H.sep B hB j hj)
  · exact Finset.card_erase_add_one hB

theorem shift_marked (H : Profile f x S D) (hm : minimal f x D) {i : I}
    (hg : i ∈ good f x S D) :
    ∃ S' D', Profile f (flip x {i}) S' D' ∧ S'.card = S.card + 1 ∧
      D.card ≤ D'.card + 1 + (losses f x D i).card ∧ marked f (flip x {i}) S' D' := by
  obtain ⟨hT, hV⟩ := Finset.mem_sdiff.mp hg
  obtain ⟨B,hB,hi⟩ := Finset.mem_biUnion.mp hT
  change i ∈ B at hi
  have base := hm B hB i hi
  obtain ⟨j, hj, he⟩ := other_coord (H.two B hB) hi
  let L := losses f x D i
  let K := (D \ L).erase B
  have info {A : Finset I} (hA : A ∈ K) : A ≠ B ∧ A ∈ D ∧ A ∉ L := by
    obtain ⟨hne, hh⟩ := Finset.mem_erase.mp hA
    exact ⟨hne, Finset.mem_sdiff.mp hh⟩
  refine ⟨insert j S, K, build_profile H hB hj (fun A hA =>
    Finset.mem_erase.mpr ⟨(info hA).1,(info hA).2.1⟩) ?_ ?_ ?_,
    Finset.card_insert_of_notMem (H.sep B hB j hj), ?_, ?_⟩
  · intro k hk
    have hnot : i ∉ ({k} : Finset I) := by
      intro hmem
      apply H.sep B hB i hi
      simpa only [Finset.mem_singleton.mp hmem] using hk
    exact persists hnot (H.singles k hk) base
      (fun hext => hV (Finset.mem_biUnion.mpr ⟨k, hk, hext⟩))
  · rw [← he, flip_add_back x hi, base]
    exact H.pairs B hB
  · intro A hA
    obtain ⟨hne, hd, hnL⟩ := info hA
    exact persists (Finset.disjoint_left.mp (H.apart B hB A hd hne.symm) hi)
      (H.pairs A hd) base (fun hext => hnL (Finset.mem_filter.mpr ⟨hd, hext⟩))
  · have hL : L ⊆ D := Finset.filter_subset _ _
    have hc := Finset.card_sdiff_of_subset hL
    have hl := Finset.card_le_card hL
    change D.card ≤ ((D \ L).erase B).card + 1 + L.card
    by_cases hh : B ∈ D \ L
    · have he' := Finset.card_erase_add_one hh
      omega
    · rw [Finset.erase_eq_of_notMem hh]
      omega
  · refine ⟨i, Finset.mem_biUnion.mpr ⟨j, Finset.mem_insert_self _ _, ?_⟩, ?_⟩
    · apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [← he, flip_add_back x hi, flip_erase_one x hi, he, hm B hB j hj]
        exact Ne.symm (H.pairs B hB)
      · rw [← he]
        exact Finset.notMem_erase _ _
    · intro hu
      obtain ⟨A,hA,hiA⟩ := Finset.mem_biUnion.mp hu
      exact Finset.disjoint_left.mp (H.apart B hB A (info hA).2.1 (info hA).1.symm) hi hiA

def Bound (f : (I → Bool) → Bool) (a k : ℕ) : Prop :=
  ∀ x S D, Profile f x S D → S.card = a → D.card ≤ k

def MBound (f : (I → Bool) → Bool) (a k : ℕ) : Prop :=
  ∀ x S D, Profile f x S D → S.card = a → marked f x S D → D.card ≤ k

theorem top_cover (H : Profile f x S D) (hs : S.card = sensitivity f) :
    D.biUnion id ⊆ guards f x S := by
  have hm : minimal f x D := by
    by_contra h
    obtain ⟨_,_,H',hS,_⟩ := nonminimal_step H h
    have := singles_cap H'
    omega
  intro i hi
  by_contra h
  obtain ⟨_,_,H',hS,_⟩ := shift_marked H hm (Finset.mem_sdiff.mpr ⟨hi,h⟩)
  have := singles_cap H'
  omega

theorem top_caps {a k : ℕ} (hs : sensitivity f = a) (hk : a * (a - 1) = 2 * k) :
    Bound f a k ∧ MBound f a (k - 1) := by
  constructor
  · intro x S D H ha
    have h := (Finset.card_le_card (top_cover H (ha.trans hs.symm))).trans (guards_cap H)
    rw [coords_card H, ha, hs, hk] at h
    omega
  · intro x S D H ha hm
    obtain ⟨i,hi,ho⟩ := hm
    have hsub : insert i (D.biUnion id) ⊆ guards f x S := by
      intro j hj
      rcases Finset.mem_insert.mp hj with h | h
      · simpa [h] using hi
      · exact top_cover H (ha.trans hs.symm) h
    have hh := (Finset.card_le_card hsub).trans (guards_cap H)
    rw [Finset.card_insert_of_notMem ho, coords_card H, ha, hs, hk] at hh
    omega

theorem advance {a k t q : ℕ} (hn : Bound f (a + 1) q) (hmk : MBound f (a + 1) k)
    (hq : q + 1 ≤ k + t)
    (cut : ∀ m : ℕ, k + t < m →
      ¬ ((2 * m) * t ≤ m * (sensitivity f - 2) + a * (sensitivity f - 1) * t)) :
    Bound f a (k + t) := by
  intro x S D H ha
  by_contra! hd
  have hm : minimal f x D := by
    by_contra h
    obtain ⟨S', D', H', hS, hD⟩ := nonminimal_step H h
    have := hn x S' D' H' (by omega)
    omega
  let T := good f x S D
  have hl : T.card * t ≤ D.card * (sensitivity f - 2) := by
    calc
      _ = ∑ _i ∈ T, t := by simp
      _ ≤ ∑ i ∈ T, (losses f x D i).card := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨S', D', H', hS, hD, hM⟩ := shift_marked H hm hi
        have := hmk _ S' D' H' (by omega) hM
        omega
      _ ≤ _ := loss_bound H hm T
  have hb := Nat.mul_le_mul_right t (good_bound H)
  rw [Nat.add_mul, ha] at hb
  apply cut D.card hd
  change (good f x S D).card * t ≤ _ at hl
  omega

theorem prev_bound {a k t : ℕ} (hn : Bound f (a + 1) k) (ht : 0 < t)
    (cut : ∀ m : ℕ, k + t < m →
      ¬ ((2 * m) * t ≤ m * (sensitivity f - 2) + a * (sensitivity f - 1) * t)) :
    Bound f a (k + t) :=
  advance hn (fun x S D H ha _ => hn x S D H ha) (by omega) cut

theorem four_caps (hs : sensitivity f = 4) :
    Bound f 0 14 ∧ Bound f 1 12 ∧ Bound f 2 10 ∧ Bound f 3 8 ∧ Bound f 4 6 := by
  obtain ⟨b4,m4⟩ := top_caps (k := 6) hs (by decide)
  have b3 := advance (a := 3) (k := 5) (t := 3) b4 m4 (by decide)
    (by intro m hm hc; rw [hs] at hc; omega)
  have b2 := prev_bound (a := 2) (t := 2) b3 (by decide)
    (by intro m hm hc; rw [hs] at hc; omega)
  have b1 := prev_bound (a := 1) (t := 2) b2 (by decide)
    (by intro m hm hc; rw [hs] at hc; omega)
  have b0 := prev_bound (a := 0) (t := 2) b1 (by decide)
    (by intro m hm hc; rw [hs] at hc; omega)
  exact ⟨b0,b1,b2,b3,b4⟩

theorem five_caps (hs : sensitivity f = 5) :
    Bound f 0 22 ∧ Bound f 1 20 ∧ Bound f 2 18 ∧
    Bound f 3 16 ∧ Bound f 4 13 ∧ Bound f 5 10 := by
  obtain ⟨b5,m5⟩ := top_caps (k := 10) hs (by decide)
  have b4 := advance (a := 4) (k := 9) (t := 4) b5 m5 (by decide)
    (by intro m hm hc; rw [hs] at hc; omega)
  have b3 := prev_bound (a := 3) (t := 3) b4 (by decide)
    (by intro m hm hc; rw [hs] at hc; omega)
  have b2 := prev_bound (a := 2) (t := 2) b3 (by decide)
    (by intro m hm hc; rw [hs] at hc; omega)
  have b1 := prev_bound (a := 1) (t := 2) b2 (by decide)
    (by intro m hm hc; rw [hs] at hc; omega)
  have b0 := prev_bound (a := 0) (t := 2) b1 (by decide)
    (by intro m hm hc; rw [hs] at hc; omega)
  exact ⟨b0,b1,b2,b3,b4,b5⟩

theorem six_caps (hs : sensitivity f = 6) :
    Bound f 0 36 ∧ Bound f 1 33 ∧ Bound f 2 30 ∧ Bound f 3 27 ∧
    Bound f 4 24 ∧ Bound f 5 20 ∧ Bound f 6 15 := by
  obtain ⟨b6,m6⟩ := top_caps (k := 15) hs (by decide)
  have b5 := advance (a := 5) (k := 14) (t := 6) b6 m6 (by decide)
    (by intro m hm hc; rw [hs] at hc; omega)
  have b4 := prev_bound (a := 4) (t := 4) b5 (by decide)
    (by intro m hm hc; rw [hs] at hc; omega)
  have b3 := prev_bound (a := 3) (t := 3) b4 (by decide)
    (by intro m hm hc; rw [hs] at hc; omega)
  have b2 := prev_bound (a := 2) (t := 3) b3 (by decide)
    (by intro m hm hc; rw [hs] at hc; omega)
  have b1 := prev_bound (a := 1) (t := 3) b2 (by decide)
    (by intro m hm hc; rw [hs] at hc; omega)
  have b0 := prev_bound (a := 0) (t := 3) b1 (by decide)
    (by intro m hm hc; rw [hs] at hc; omega)
  exact ⟨b0,b1,b2,b3,b4,b5,b6⟩

def Pack (f : (I → Bool) → Bool) (x : I → Bool) (H : Finset (Finset I)) : Prop :=
  (∀ A ∈ H, ∀ B ∈ H, A ≠ B → Disjoint A B) ∧
  (∀ B ∈ H, B.Nonempty ∧ f (flip x B) ≠ f x)

def cost (H : Finset (Finset I)) : ℕ := ∑ A ∈ H, A.card

def Opt (f : (I → Bool) → Bool) (x : I → Bool) (H : Finset (Finset I)) : Prop :=
  Pack f x H ∧ ∀ y K, Pack f y K → K.card = H.card → cost H ≤ cost K

def layer (H : Finset (Finset I)) (k : ℕ) := H.filter fun A => A.card = k
def singleSet (H : Finset (Finset I)) : Finset I := (layer H 1).biUnion id

variable {H : Finset (Finset I)}

theorem exists_pack {b : ℕ} (hb : 0 < b) (hbs : b ≤ blockSensitivity f) :
    ∃ x H, Pack f x H ∧ H.card = b := by
  by_contra hn
  have hl : blockSensitivity f ≤ b - 1 := by
    unfold blockSensitivity
    apply Finset.sup_le
    intro x _
    unfold blockSensitivityAt
    apply Finset.sup_le
    intro H _
    split_ifs with h
    · by_contra! hbig
      obtain ⟨K, hKH, hK⟩ := Finset.exists_subset_card_eq (show b ≤ H.card by omega)
      exact hn ⟨x, K, ⟨fun A hA B hB => h.1 A (hKH hA) B (hKH hB),
        fun B hB => h.2 B (hKH hB)⟩, hK⟩
    · omega
  omega

theorem exists_opt {b : ℕ} (hb : 0 < b) (hbs : b ≤ blockSensitivity f) :
    ∃ x H, Opt f x H ∧ H.card = b := by
  let Q := fun n : ℕ => ∃ x H, Pack f x H ∧ H.card = b ∧ cost H = n
  have hex : ∃ n, Q n := by
    obtain ⟨x,H,h,hc⟩ := exists_pack hb hbs
    exact ⟨cost H, x, H, h, hc, rfl⟩
  obtain ⟨x,H,h,hc,hN⟩ := Nat.find_spec hex
  refine ⟨x,H,⟨h,?_⟩,hc⟩
  intro y K hK hk
  rw [hN]
  exact Nat.find_min' hex ⟨y,K,hK,hk.trans hc,rfl⟩

theorem no_shorter (O : Opt f x H) {B C : Finset I} (hB : B ∈ H) (hCB : C ⊆ B)
    (hlt : C.card < B.card) (y : I → Bool)
    (rest : ∀ A ∈ H.erase B, f (flip y A) ≠ f y) : f (flip y C) = f y := by
  by_contra hs
  have hn : C.Nonempty := by
    by_contra he
    have := Finset.not_nonempty_iff_eq_empty.mp he
    subst C
    exact hs (congrArg f (flip_nil y))
  have hd {A : Finset I} (hA : A ∈ H.erase B) : Disjoint C A := by
    obtain ⟨hne, ha⟩ := Finset.mem_erase.mp hA
    exact (O.1.1 B hB A ha hne.symm).mono_left hCB
  have hfresh : C ∉ H.erase B := by
    intro hc
    obtain ⟨i,hi⟩ := hn
    exact Finset.disjoint_left.mp (hd hc) hi hi
  let K := insert C (H.erase B)
  have hK : Pack f y K := by
    constructor
    · intro A hA T hT hne
      by_cases ha : A = C
      · subst A
        exact hd ((Finset.mem_insert.mp hT).resolve_left (Ne.symm hne))
      · have ham := (Finset.mem_insert.mp hA).resolve_left ha
        by_cases ht : T = C
        · subst T
          exact (hd ham).symm
        · have htm := (Finset.mem_insert.mp hT).resolve_left ht
          exact O.1.1 A (Finset.mem_erase.mp ham).2 T (Finset.mem_erase.mp htm).2 hne
    · intro A hA
      rcases Finset.mem_insert.mp hA with he | hm
      · simpa only [he] using And.intro hn hs
      · exact ⟨(O.1.2 A (Finset.mem_erase.mp hm).2).1, rest A hm⟩
  have hc : K.card = H.card := by
    rw [show K = insert C (H.erase B) from rfl, Finset.card_insert_of_notMem hfresh]
    exact Finset.card_erase_add_one hB
  have ho := O.2 y K hK hc
  have h1 : cost H = B.card + cost (H.erase B) := by
    calc
      cost H = cost (insert B (H.erase B)) := congrArg cost (Finset.insert_erase hB).symm
      _ = _ := by simp [cost]
  have h2 : cost K = C.card + cost (H.erase B) := by simp [K, cost, hfresh]
  omega

theorem subminimal (O : Opt f x H) {B C : Finset I} (hB : B ∈ H) (hCB : C ⊆ B)
    (hlt : C.card < B.card) : f (flip x C) = f x :=
  no_shorter O hB hCB hlt x fun A hA => (O.1.2 A (Finset.mem_erase.mp hA).2).2

theorem exterior_cap (O : Opt f x H) {A : Finset I} (ha : A ∈ H) :
    (outside f x A).card + A.card ≤ sensitivity f :=
  outside_cap (O.1.2 A ha).2 fun _ hi =>
    subminimal O ha (Finset.erase_subset _ _) (Finset.card_erase_lt_of_mem hi)

theorem covered (O : Opt f x H) :
    H.biUnion id ⊆ singleSet H ∪ H.biUnion (outside f x) := by
  intro i hi
  obtain ⟨B,hB,hi⟩ := Finset.mem_biUnion.mp hi
  change i ∈ B at hi
  by_cases h1 : B.card = 1
  · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨B, Finset.mem_filter.mpr ⟨hB,h1⟩,hi⟩)
  · apply Finset.mem_union_right
    by_contra hnone
    have hpos := Finset.card_pos.mpr (O.1.2 B hB).1
    have hbase : f (flip x {i}) = f x :=
      subminimal O hB (Finset.singleton_subset_iff.mpr hi) (by simp; omega)
    have hrest (A : Finset I) (ha : A ∈ H.erase B) :
        f (flip (flip x {i}) A) ≠ f (flip x {i}) := by
      obtain ⟨hne,hA⟩ := Finset.mem_erase.mp ha
      exact persists (Finset.disjoint_left.mp (O.1.1 B hB A hA hne.symm) hi) (O.1.2 A hA).2
        hbase (fun hh => hnone (Finset.mem_biUnion.mpr ⟨A,hA,hh⟩))
    have he := no_shorter O hB (Finset.erase_subset i B) (Finset.card_erase_lt_of_mem hi)
      (flip x {i}) hrest
    rw [flip_add_back x hi, hbase] at he
    exact (O.1.2 B hB).2 he

theorem support_card (h : Pack f x H) : (H.biUnion id).card = cost H :=
  Finset.card_biUnion h.1

theorem min_support (O : Opt f x H) :
    2 * cost H ≤ H.card * sensitivity f + (singleSet H).card := by
  let E := H.biUnion (outside f x)
  let c := ∑ A ∈ H, (outside f x A).card
  have he : E.card ≤ c := Finset.card_biUnion_le
  have h1 := (Finset.card_le_card (covered O)).trans (Finset.card_union_le _ _)
  rw [support_card O.1] at h1
  change cost H ≤ (singleSet H).card + E.card at h1
  have h2 : c + cost H ≤ H.card * sensitivity f := by
    calc
      _ = ∑ A ∈ H, ((outside f x A).card + A.card) := by simp [cost,c,Finset.sum_add_distrib]
      _ ≤ ∑ _A ∈ H, sensitivity f := Finset.sum_le_sum fun A hA => exterior_cap O hA
      _ = _ := by simp
  omega

theorem small_profile (h : Pack f x H) : Profile f x (singleSet H) (layer H 2) := by
  constructor
  · intro j hj
    obtain ⟨A,hA,hj⟩ := Finset.mem_biUnion.mp hj
    obtain ⟨ha,hc⟩ := Finset.mem_filter.mp hA
    obtain ⟨k,hk⟩ := Finset.card_eq_one.mp hc
    subst A
    have he : j = k := Finset.mem_singleton.mp hj
    subst j
    exact (h.2 _ ha).2
  · intro A hA
    exact (h.2 A (Finset.mem_filter.mp hA).1).2
  · intro A hA
    exact (Finset.mem_filter.mp hA).2
  · intro A hA B hB hn
    exact h.1 A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1 hn
  · intro A hA i hi hs
    obtain ⟨B,hB,hiB⟩ := Finset.mem_biUnion.mp hs
    obtain ⟨ha,ca⟩ := Finset.mem_filter.mp hA
    obtain ⟨hb,cb⟩ := Finset.mem_filter.mp hB
    have hn : A ≠ B := by rintro rfl; omega
    exact Finset.disjoint_left.mp (h.1 A ha B hb hn) hi hiB

theorem layer_size (h : Pack f x H) (k : ℕ) :
    ((layer H k).biUnion id).card = (layer H k).card * k := by
  calc
    _ = ∑ A ∈ layer H k, A.card := by
      apply Finset.card_biUnion
      intro A hA B hB hn
      exact h.1 A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1 hn
    _ = ∑ _A ∈ layer H k, k :=
      Finset.sum_congr rfl fun _ hA => (Finset.mem_filter.mp hA).2
    _ = _ := by simp

theorem marker (H : Finset (Finset I)) (k w : ℕ) :
    (∑ A ∈ H, if A.card = k then w else 0) = (layer H k).card * w := by
  rw [← Finset.sum_filter]
  simp [layer]

theorem lower_all (h : Pack f x H) :
    2 * H.card ≤ cost H + (singleSet H).card ∧
    3 * H.card ≤ cost H + 2 * (singleSet H).card + (layer H 2).card ∧
    4 * H.card ≤ cost H + 3 * (singleSet H).card + 2 * (layer H 2).card + (layer H 3).card := by
  have hs : (singleSet H).card = (layer H 1).card := by simpa [singleSet] using layer_size h 1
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
  unfold cost
  omega

theorem triple_cover (O : Opt f x H) (cap : Bound f (singleSet H).card (layer H 2).card) :
    (layer H 3).biUnion id ⊆
      guards f x (singleSet H) ∪ (layer H 2).biUnion (outside f x) := by
  have h := O.1
  have p := small_profile h
  intro i hi
  obtain ⟨B,hB,hi⟩ := Finset.mem_biUnion.mp hi
  change i ∈ B at hi
  obtain ⟨hb,h3⟩ := Finset.mem_filter.mp hB
  by_contra hv
  have hnG : i ∉ guards f x (singleSet H) := fun hh => hv (Finset.mem_union_left _ hh)
  have hnP : i ∉ (layer H 2).biUnion (outside f x) := fun hh => hv (Finset.mem_union_right _ hh)
  have base : f (flip x {i}) = f x :=
    subminimal O hb (Finset.singleton_subset_iff.mpr hi) (by simp [h3])
  have dis {A : Finset I} (hA : A ∈ layer H 2) : Disjoint B A := by
    obtain ⟨ha,h2⟩ := Finset.mem_filter.mp hA
    exact h.1 B hb A ha (by intro he; rw [he] at h3; omega)
  have sep {k : I} (hk : k ∈ B) : k ∉ singleSet H := by
    intro hs
    obtain ⟨A,hA,hkA⟩ := Finset.mem_biUnion.mp hs
    obtain ⟨ha,h1⟩ := Finset.mem_filter.mp hA
    exact Finset.disjoint_left.mp (h.1 B hb A ha (by rintro rfl; omega)) hk hkA
  let C := B.erase i
  have c2 : C.card = 2 := by simp [C, Finset.card_erase_of_mem hi, h3]
  have hsub : C ⊆ B := Finset.erase_subset _ _
  have fresh : C ∉ layer H 2 := by
    intro hc
    obtain ⟨k,hk⟩ := Finset.card_pos.mp (show 0 < C.card by omega)
    exact Finset.disjoint_left.mp (dis hc) (hsub hk) hk
  have pp : Profile f (flip x {i}) (singleSet H) (insert C (layer H 2)) := by
    constructor
    · intro k hk
      have hn : i ∉ ({k} : Finset I) := by
        intro he
        apply sep hi
        simpa only [Finset.mem_singleton.mp he] using hk
      exact persists hn (p.singles k hk) base (fun he => hnG (Finset.mem_biUnion.mpr ⟨k,hk,he⟩))
    · intro A hA
      rcases Finset.mem_insert.mp hA with he | hm
      · rw [he, show flip (flip x {i}) C = flip x B from flip_add_back x hi, base]
        exact (h.2 B hb).2
      · exact persists (Finset.disjoint_left.mp (dis hm) hi) (p.pairs A hm) base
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

theorem joint_count (O : Opt f x H) (sat : (singleSet H).card = sensitivity f)
    (cap : Bound f (singleSet H).card (layer H 2).card) :
    2 * (layer H 2).card + 3 * (layer H 3).card ≤
      (singleSet H).card * (sensitivity f - 1) + (layer H 2).card * (sensitivity f - 2) := by
  let P2 := (layer H 2).biUnion id
  let P3 := (layer H 3).biUnion id
  let G := guards f x (singleSet H)
  let E := (layer H 2).biUnion (outside f x)
  have hd : Disjoint P2 P3 := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨A,hA,hi⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨B,hB,hj⟩ := Finset.mem_biUnion.mp hj
    obtain ⟨ha,h2⟩ := Finset.mem_filter.mp hA
    obtain ⟨hb,h3⟩ := Finset.mem_filter.mp hB
    exact Finset.disjoint_left.mp (O.1.1 A ha B hb (by rintro rfl; omega)) hi hj
  have sub : P2 ∪ P3 ⊆ G ∪ E := by
    intro i hi
    rcases Finset.mem_union.mp hi with h2 | h3
    · exact Finset.mem_union_left _ (top_cover (small_profile O.1) sat h2)
    · exact triple_cover O cap h3
  have he : E.card ≤ (layer H 2).card * (sensitivity f - 2) := by
    calc
      _ ≤ ∑ A ∈ layer H 2, (outside f x A).card := Finset.card_biUnion_le
      _ ≤ ∑ _A ∈ layer H 2, (sensitivity f - 2) := by
        apply Finset.sum_le_sum
        intro A hA
        obtain ⟨hm,hc⟩ := Finset.mem_filter.mp hA
        have hh := exterior_cap O hm
        rw [hc] at hh
        omega
      _ = _ := by simp
  have hh := (Finset.card_le_card sub).trans (Finset.card_union_le G E)
  rw [Finset.card_union_of_disjoint hd] at hh
  have h2 : P2.card = (layer H 2).card * 2 := layer_size O.1 2
  have h3 : P3.card = (layer H 3).card * 3 := layer_size O.1 3
  have hG : G.card ≤ _ := guards_cap (small_profile O.1)
  omega

theorem four_linear (p : Profile f x S D) (hs : sensitivity f = 4) :
    2 * S.card + D.card ≤ 14 := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := four_caps hs
  have ha := singles_cap p
  specialize h0 _ _ _ p
  specialize h1 _ _ _ p
  specialize h2 _ _ _ p
  specialize h3 _ _ _ p
  specialize h4 _ _ _ p
  omega

theorem five_linear (p : Profile f x S D) (hs : sensitivity f = 5) :
    2 * S.card + D.card ≤ 22 := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := five_caps hs
  have ha := singles_cap p
  specialize h0 _ _ _ p
  specialize h1 _ _ _ p
  specialize h2 _ _ _ p
  specialize h3 _ _ _ p
  specialize h4 _ _ _ p
  specialize h5 _ _ _ p
  omega

theorem six_linear (p : Profile f x S D) (hs : sensitivity f = 6) :
    2 * S.card + D.card ≤ 36 := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := six_caps hs
  have ha := singles_cap p
  specialize h0 _ _ _ p
  specialize h1 _ _ _ p
  specialize h2 _ _ _ p
  specialize h3 _ _ _ p
  specialize h4 _ _ _ p
  specialize h5 _ _ _ p
  specialize h6 _ _ _ p
  omega

theorem four_le_fifteen (hs : sensitivity f = 4) : blockSensitivity f ≤ 15 := by
  by_contra! hbig
  obtain ⟨x,H,O,hb⟩ := exists_opt (f := f) (b := 16) (by decide) (by omega)
  have p := small_profile O.1
  have ha := singles_cap p
  have hd := four_linear p hs
  have hu := min_support O
  obtain ⟨_,hl,ht⟩ := lower_all O.1
  rw [hb,hs] at hu
  rw [hb] at hl ht
  have ha4 : (singleSet H).card = 4 := by omega
  have hd6 : (layer H 2).card = 6 := by omega
  have hcap : Bound f (singleSet H).card (layer H 2).card := by
    rw [ha4,hd6]
    exact (four_caps hs).2.2.2.2
  have hh := joint_count O (ha4.trans hs.symm) hcap
  rw [ha4,hs,hd6] at hh
  omega

theorem small_numeric {s b a N : ℕ} (hs : s ≤ 3) (ha : a ≤ s)
    (hu : 2 * N ≤ b * s + a) (hl : 2 * b ≤ N + a) : b ≤ s ^ 2 := by
  interval_cases s <;> norm_num at * <;> omega

theorem seven_numeric {s a N : ℕ} (hs : 7 ≤ s) (ha : a ≤ s)
    (hl : 2 * (s ^ 2 + 1) ≤ N + a) : 93 ≤ N := by
  have hh := Nat.mul_le_mul_right s hs
  rw [pow_two] at hl
  omega

theorem cutoff (bad : sensitivity f ^ 2 < blockSensitivity f) :
    5 ≤ sensitivity f ∧ 56 ≤ Fintype.card I ∧
    (sensitivity f = 5 → ∃ x H, Opt f x H ∧ H.card = 26 ∧ 56 ≤ cost H ∧ cost H ≤ 67) ∧
    (sensitivity f = 6 → ∃ x H, Opt f x H ∧ H.card = 37 ∧ 75 ≤ cost H ∧ cost H ≤ 114) ∧
    (7 ≤ sensitivity f → 93 ≤ Fintype.card I) := by
  obtain ⟨x,H,O,hb⟩ := exists_opt (f := f) (b := sensitivity f ^ 2 + 1) (by omega) (by omega)
  have p := small_profile O.1
  have ha := singles_cap p
  have hu := min_support O
  obtain ⟨hl,hm,_⟩ := lower_all O.1
  have hN : cost H ≤ Fintype.card I := by
    rw [← support_card O.1]
    exact Finset.card_le_univ _
  have hs : 5 ≤ sensitivity f := by
    by_contra! hsmall
    by_cases hh : sensitivity f = 4
    · have hh' := four_le_fifteen hh
      rw [hh] at bad
      norm_num at bad
      omega
    · have hh' := small_numeric (s := sensitivity f) (by omega) ha hu hl
      omega
  have h5 (hh : sensitivity f = 5) : H.card = 26 ∧ 56 ≤ cost H ∧ cost H ≤ 67 := by
    have hd := five_linear p hh
    rw [hh] at hb hu ha
    norm_num at hb
    omega
  have h6 (hh : sensitivity f = 6) : H.card = 37 ∧ 75 ≤ cost H ∧ cost H ≤ 114 := by
    have hd := six_linear p hh
    rw [hh] at hb hu ha
    norm_num at hb
    omega
  have h7 (hh : 7 ≤ sensitivity f) : 93 ≤ Fintype.card I := by
    rw [hb] at hl
    exact (seven_numeric hh ha hl).trans hN
  refine ⟨hs, ?_, fun hh => ⟨x,H,O,h5 hh⟩, fun hh => ⟨x,H,O,h6 hh⟩, h7⟩
  by_cases e5 : sensitivity f = 5
  · exact (h5 e5).2.1.trans hN
  by_cases e6 : sensitivity f = 6
  · have := (h6 e6).2.1.trans hN
    omega
  have := h7 (by omega)
  omega

end
end PC



end Problem

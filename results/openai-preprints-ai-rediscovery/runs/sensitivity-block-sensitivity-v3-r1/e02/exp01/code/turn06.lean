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
  have he : flip x ∅ = x := by funext i; simp [flip]
  calc
    _ ≤ ∑ j ∈ S, (outside f x {j}).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ S, (sensitivity f - 1) := by
      apply Finset.sum_le_sum
      intro j hj
      have h := outside_cap (f := f) (x := x) (A := {j}) (H.singles j hj) (by
        intro i hi
        have hij : i = j := Finset.mem_singleton.mp hi
        subst i
        simpa only [Finset.erase_singleton] using congrArg f he)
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
  obtain ⟨B, hB, j, hj, hs⟩ := hm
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

end
end PS



end Problem

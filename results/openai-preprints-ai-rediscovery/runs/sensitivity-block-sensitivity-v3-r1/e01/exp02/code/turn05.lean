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


noncomputable def chWt {I : Type} (w : ℕ → ℕ) (F : Finset (Finset I)) : ℕ :=
  ∑ A ∈ F, w A.card

def ChPack {I : Type} (k : ℕ) (f : (I → Bool) → Bool) (x : I → Bool)
    (F : Finset (Finset I)) : Prop :=
  (∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B) ∧
  ∀ A ∈ F, A.Nonempty ∧ A.card ≤ k ∧ f (flip x A) ≠ f x

def ChBest {I : Type} (k : ℕ) (w : ℕ → ℕ) (f : (I → Bool) → Bool)
    (F : Finset (Finset I)) : Prop :=
  ∀ y G, ChPack k f y G → chWt w G ≤ chWt w F

theorem ch_exists_best {I : Type} [Fintype I] (k : ℕ) (w : ℕ → ℕ)
    (f : (I → Bool) → Bool) : ∃ x F, ChPack k f x F ∧ ChBest k w f F := by
  classical
  let T := (Finset.univ : Finset ((I → Bool) × Finset (Finset I))).filter
    fun t => ChPack k f t.1 t.2
  have hempty : ChPack k f (fun _ => false) ∅ := by simp [ChPack]
  have hT : T.Nonempty := ⟨(fun _ => false, ∅), Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hempty⟩⟩
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image T (fun q => chWt w q.2) hT
  refine ⟨t.1, t.2, (Finset.mem_filter.mp ht).2, ?_⟩
  intro y G hG
  exact hmax (y, G) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG⟩)

theorem ch_flip_comm {I : Type} (x : I → Bool) (A B : Finset I) :
    flip (flip x A) B = flip (flip x B) A := by
  classical
  funext j
  by_cases ha : j ∈ A <;> by_cases hb : j ∈ B <;> simp [flip, ha, hb]

theorem ch_flip_erase {I : Type} (x : I → Bool) (B : Finset I) {i : I} (hi : i ∈ B) :
    flip (flip x {i}) (B.erase i) = flip x B := by
  classical
  funext j
  by_cases hj : j = i
  · subst j
    simp [flip, hi]
  · by_cases hb : j ∈ B <;> simp [flip, hj, hb]

theorem ch_unflip_one {I : Type} (x : I → Bool) (B : Finset I) {i : I} (hi : i ∈ B) :
    flip (flip x B) {i} = flip x (B.erase i) := by
  classical
  funext j
  by_cases hj : j = i
  · subst j
    simp [flip, hi]
  · by_cases hb : j ∈ B <;> simp [flip, hj, hb]

theorem ch_compare {I : Type} {k : ℕ} {w : ℕ → ℕ} {f : (I → Bool) → Bool}
    {x y : I → Bool} {F : Finset (Finset I)} {B D : Finset I}
    (hv : ChPack k f x F) (ho : ChBest k w f F) (hB : B ∈ F)
    (hD : D.Nonempty) (hsub : D ⊆ B) (hsens : f (flip y D) ≠ f y)
    (p : Finset I → Prop) [DecidablePred p]
    (hkeep : ∀ A ∈ F.erase B, ¬p A → f (flip y A) ≠ f y) :
    w D.card ≤ w B.card + ∑ A ∈ F, (if p A then w A.card else 0) := by
  classical
  let K := (F.erase B).filter fun A => ¬p A
  have hk (A) (ha : A ∈ K) : A ≠ B ∧ A ∈ F ∧ ¬p A := by
    simpa [K, and_assoc] using ha
  have hdj (A) (ha : A ∈ K) : Disjoint D A := by
    exact (hv.1 B hB A (hk A ha).2.1 (Ne.symm (hk A ha).1)).mono_left hsub
  have hn : D ∉ K := by
    intro hd
    obtain ⟨i, hi⟩ := hD
    exact Finset.disjoint_left.mp (hdj D hd) hi hi
  have hnew : ChPack k f y (insert D K) := by
    constructor
    · intro A ha E he hne
      rcases Finset.mem_insert.mp ha with hAD | hAK
      · subst A
        rcases Finset.mem_insert.mp he with hED | hEK
        · exact (hne hED.symm).elim
        · exact hdj E hEK
      · rcases Finset.mem_insert.mp he with hED | hEK
        · subst E
          exact (hdj A hAK).symm
        · exact hv.1 _ (hk _ hAK).2.1 _ (hk _ hEK).2.1 hne
    · intro A ha
      rcases Finset.mem_insert.mp ha with hAD | hAK
      · subst A
        exact ⟨hD, (Finset.card_le_card hsub).trans (hv.2 B hB).2.1, hsens⟩
      · have hh := hk _ hAK
        exact ⟨(hv.2 _ hh.2.1).1, (hv.2 _ hh.2.1).2.1,
          hkeep _ (Finset.mem_erase.mpr ⟨hh.1, hh.2.1⟩) hh.2.2⟩
  have hm := ho y _ hnew
  simp only [chWt, Finset.sum_insert hn] at hm
  have hsplit : (∑ A ∈ K, w A.card) +
      (∑ A ∈ F.erase B, (if p A then w A.card else 0)) =
      ∑ A ∈ F.erase B, w A.card := by
    simp only [K, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro A _
    by_cases h : p A <;> simp [h]
  have hwhole := Finset.add_sum_erase F (fun A : Finset I => w A.card) hB
  have hle : (∑ A ∈ F.erase B, (if p A then w A.card else 0)) ≤
      ∑ A ∈ F, (if p A then w A.card else 0) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (by simp)
  omega

noncomputable def chOutside {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) (A : Finset I) : Finset I :=
  (Finset.univ.filter fun i => f (flip (flip x A) {i}) ≠ f (flip x A)) \ A

theorem ch_move {I : Type} [Fintype I] {k : ℕ} {w : ℕ → ℕ} {f : (I → Bool) → Bool}
    {x : I → Bool} {F : Finset (Finset I)} {B : Finset I} {i : I}
    (hv : ChPack k f x F) (ho : ChBest k w f F) (hB : B ∈ F) (hi : i ∈ B)
    (hne : (B.erase i).Nonempty) (hbase : f (flip x {i}) = f x) :
    w (B.erase i).card ≤ w B.card + ∑ A ∈ F,
      (if i ∈ chOutside f x A then w A.card else 0) := by
  classical
  apply ch_compare hv ho hB hne (Finset.erase_subset _ _) (y := flip x {i})
  · rw [ch_flip_erase x B hi, hbase]
    exact (hv.2 B hB).2.2
  · intro A ha h
    obtain ⟨hab, haF⟩ := Finset.mem_erase.mp ha
    have hiA : i ∉ A := fun hh =>
      Finset.disjoint_left.mp (hv.1 A haF B hB hab) hh hi
    have heq : f (flip (flip x A) {i}) = f (flip x A) := by
      by_contra hne'
      exact h (by simp [chOutside, hiA, hne'])
    rw [ch_flip_comm, heq, hbase]
    exact (hv.2 A haF).2.2

theorem ch_minimal {I : Type} {k : ℕ} {w : ℕ → ℕ} {f : (I → Bool) → Bool}
    {x : I → Bool} {F : Finset (Finset I)} {A D : Finset I}
    (hv : ChPack k f x F) (ho : ChBest k w f F) (hA : A ∈ F) (hd : D ⊂ A)
    (hw : ∀ j r, 0 < j → j < r → r ≤ k → w r < w j) :
    f (flip x D) = f x := by
  classical
  by_cases hn : D.Nonempty
  · by_contra h
    have hc := ch_compare hv ho hA hn (show D ⊆ A from hd.le) h (fun _ => False)
      (fun B hB _ => (hv.2 B (Finset.mem_of_mem_erase hB)).2.2)
    simp only [if_false, Finset.sum_const_zero, Nat.add_zero] at hc
    exact (Nat.not_lt_of_ge hc) (hw _ _ (Finset.card_pos.mpr hn)
      (Finset.card_lt_card hd) (hv.2 A hA).2.1)
  · have he := Finset.not_nonempty_iff_eq_empty.mp hn
    subst D
    exact congrArg f (show flip x ∅ = x by funext i; simp [flip])

theorem ch_outside_bound {I : Type} [Fintype I] {k : ℕ} {w : ℕ → ℕ}
    {f : (I → Bool) → Bool} {x : I → Bool} {F : Finset (Finset I)} {A : Finset I}
    (hv : ChPack k f x F) (ho : ChBest k w f F) (hA : A ∈ F)
    (hw : ∀ j r, 0 < j → j < r → r ≤ k → w r < w j) :
    (chOutside f x A).card ≤ sensitivity f - A.card := by
  classical
  have hsub : A ⊆ Finset.univ.filter
      (fun i => f (flip (flip x A) {i}) ≠ f (flip x A)) := by
    intro i hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [ch_unflip_one x A hi, ch_minimal hv ho hA (Finset.erase_ssubset hi) hw]
    exact Ne.symm (hv.2 A hA).2.2
  rw [chOutside, Finset.card_sdiff_of_subset hsub]
  apply Nat.sub_le_sub_right
  exact Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ (flip x A))

theorem ch_total {I : Type} [Fintype I] {k : ℕ} {w : ℕ → ℕ}
    {f : (I → Bool) → Bool} {x : I → Bool} {F : Finset (Finset I)}
    (hv : ChPack k f x F) (ho : ChBest k w f F)
    (hw : ∀ j r, 0 < j → j < r → r ≤ k → w r < w j) :
    (∑ B ∈ F.filter (fun B => 1 < B.card), B.card * (w (B.card - 1) - w B.card)) ≤
      ∑ A ∈ F, (sensitivity f - A.card) * w A.card := by
  classical
  let M := F.filter fun B => 1 < B.card
  let U := M.biUnion fun B => B
  let charge := fun (i : I) (A : Finset I) =>
    if i ∈ chOutside f x A then w A.card else 0
  have step (B : Finset I) (hB : B ∈ M) (i : I) (hi : i ∈ B) :
      w (B.card - 1) - w B.card ≤ ∑ A ∈ F, charge i A := by
    have hF : B ∈ F := (Finset.mem_filter.mp hB).1
    have ht : 1 < B.card := (Finset.mem_filter.mp hB).2
    have hne : (B.erase i).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hi]
      omega)
    have hsmall : ({i} : Finset I) ⊂ B := by
      refine lt_of_le_of_ne (Finset.singleton_subset_iff.mpr hi) ?_
      intro he
      rw [← he, Finset.card_singleton] at ht
      omega
    have h := ch_move hv ho hF hi hne (ch_minimal hv ho hF hsmall hw)
    rw [Finset.card_erase_of_mem hi] at h
    dsimp only [charge]
    omega
  calc
    (∑ B ∈ M, B.card * (w (B.card - 1) - w B.card)) =
        ∑ B ∈ M, ∑ _i ∈ B, (w (B.card - 1) - w B.card) := by simp
    _ ≤ ∑ B ∈ M, ∑ i ∈ B, ∑ A ∈ F, charge i A :=
      Finset.sum_le_sum fun B hB => Finset.sum_le_sum fun i hi => step B hB i hi
    _ = ∑ i ∈ U, ∑ A ∈ F, charge i A := by
      symm
      dsimp only [U]
      apply Finset.sum_biUnion
      intro A hA B hB hab
      exact hv.1 A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1 hab
    _ = ∑ A ∈ F, ∑ i ∈ U, charge i A := Finset.sum_comm
    _ ≤ ∑ A ∈ F, (sensitivity f - A.card) * w A.card := by
      apply Finset.sum_le_sum
      intro A hA
      have hsub : U.filter (fun i => i ∈ chOutside f x A) ⊆ chOutside f x A :=
        fun i hi => (Finset.mem_filter.mp hi).2
      calc
        (∑ i ∈ U, charge i A) =
            (U.filter fun i => i ∈ chOutside f x A).card * w A.card := by
          simp only [charge, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          first | rfl | simp
        _ ≤ _ := Nat.mul_le_mul_right _
          ((Finset.card_le_card hsub).trans (ch_outside_bound hv ho hA hw))

theorem ch_singletons_le {I : Type} [Fintype I] {k : ℕ}
    {f : (I → Bool) → Bool} {x : I → Bool} {F : Finset (Finset I)}
    (hv : ChPack k f x F) :
    (F.filter fun A => A.card = 1).card ≤ sensitivity f := by
  classical
  let T := Finset.univ.filter fun i => f (flip x {i}) ≠ f x
  have hsub : F.filter (fun A => A.card = 1) ⊆ T.image (fun i => {i}) := by
    intro A hA
    obtain ⟨haF, ha1⟩ := Finset.mem_filter.mp hA
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp ha1
    refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hi.symm⟩
    rw [← hi]
    exact (hv.2 A haF).2.2
  calc
    _ ≤ (T.image (fun i => ({i} : Finset I))).card := Finset.card_le_card hsub
    _ ≤ T.card := Finset.card_image_le
    _ ≤ sensitivity f := Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ x)

theorem ch_pairs_bound {I : Type} [Fintype I] {f : (I → Bool) → Bool}
    {y : I → Bool} {G : Finset (Finset I)} (hG : ChPack 2 f y G)
    (hs : 2 ≤ sensitivity f) :
    G.card ≤ sensitivity f * (2 * sensitivity f - 1) := by
  classical
  let s := sensitivity f
  let w : ℕ → ℕ := fun r => if r = 1 then s else 1
  have hs' : 1 < s := hs
  have hw : ∀ j r : ℕ, 0 < j → j < r → r ≤ 2 → w r < w j := by
    intro j r hj hjr hr
    have hj' : j = 1 := by omega
    have hr' : r = 2 := by omega
    simpa [w, hj', hr'] using hs'
  obtain ⟨x, F, hv, ho⟩ := ch_exists_best 2 w f
  let S := F.filter fun A => A.card = 1
  let M := F.filter fun B => 1 < B.card
  have hS : S.card ≤ s := ch_singletons_le hv
  have hM (B : Finset I) (hB : B ∈ M) : B.card = 2 := by
    have hgt : 1 < B.card := (Finset.mem_filter.mp hB).2
    have hle := (hv.2 B (Finset.mem_filter.mp hB).1).2.1
    omega
  have hsplit (g : ℕ → ℕ) :
      (∑ A ∈ F, g A.card) = S.card * g 1 + M.card * g 2 := by
    calc
      _ = (∑ _A ∈ S, g 1) + (∑ _A ∈ M, g 2) := by
        simp only [S, M, Finset.sum_filter, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro A hA
        have hpos := Finset.card_pos.mpr (hv.2 A hA).1
        have hle := (hv.2 A hA).2.1
        rcases (show A.card = 1 ∨ A.card = 2 by omega) with hh | hh <;> simp [hh]
      _ = _ := by simp
  have hleft : (∑ B ∈ M, B.card * (w (B.card - 1) - w B.card)) =
      M.card * (2 * (s - 1)) := by
    calc
      _ = ∑ _B ∈ M, 2 * (s - 1) := by
        apply Finset.sum_congr rfl
        intro B hB
        simp [hM B hB, w]
      _ = _ := by simp
  have hbal := ch_total hv ho hw
  change (∑ B ∈ M, B.card * (w (B.card - 1) - w B.card)) ≤
    ∑ A ∈ F, (s - A.card) * w A.card at hbal
  rw [hleft, hsplit (fun r => (s - r) * w r)] at hbal
  have hnum : M.card * (2 * (s - 1)) ≤ S.card * ((s - 1) * s) + M.card * (s - 2) := by
    simpa [w] using hbal
  have hid : 2 * (s - 1) = s + (s - 2) := by omega
  rw [hid, Nat.mul_add, ← Nat.mul_assoc] at hnum
  have hmul : M.card * s ≤ (S.card * (s - 1)) * s := by omega
  have hd : M.card ≤ S.card * (s - 1) := by
    by_contra! hgt
    exact (Nat.not_lt_of_ge hmul)
      (Nat.mul_lt_mul_of_pos_right hgt (show 0 < s by omega))
  calc
    G.card = ∑ _A ∈ G, (1 : ℕ) := by simp
    _ ≤ chWt w G := by
      unfold chWt
      apply Finset.sum_le_sum
      intro A _
      dsimp only [w]
      split <;> omega
    _ ≤ chWt w F := ho y G hG
    _ = S.card * s + M.card := by simpa [chWt, w] using hsplit w
    _ ≤ S.card * s + S.card * (s - 1) := Nat.add_le_add_left hd _
    _ = S.card * (2 * s - 1) := by
      rw [← Nat.mul_add, show s + (s - 1) = 2 * s - 1 by omega]
    _ ≤ s * (2 * s - 1) := Nat.mul_le_mul_right _ hS

theorem ch_three_weight_obstruction (s u v t K : ℕ)
    (hs : 3 ≤ s) (hv : 0 < v) (ht : 0 < t)
    (hK : ∀ a d e : ℕ, a ≤ s →
      d * (2 * u) + e * (3 * v) ≤
        a * ((s - 1) * u) + d * (s * v) + e * (s * t) →
      a * u + d * v + e * t ≤ K * t) :
    s ^ 3 < 6 * K := by
  let m := K * t + 1
  have hmany (z : ℕ) (hz : 0 < z) : ¬ m * z ≤ K * t := by
    have hm : m ≤ m * z := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left m (show 1 ≤ z from hz)
    dsimp only [m] at hm ⊢
    omega
  have h2 : s * v < 2 * u := by
    by_contra! h
    apply hmany v hv
    simpa using hK 0 m 0 (Nat.zero_le _) (by simpa using Nat.mul_le_mul_left m h)
  have h3 : s * t < 3 * v := by
    by_contra! h
    apply hmany t ht
    simpa using hK 0 0 m (Nat.zero_le _) (by simpa using Nat.mul_le_mul_left m h)
  have h1 : s * u ≤ K * t := by simpa using hK s 0 0 le_rfl (by simp)
  have hs' : 0 < s := by omega
  have hprod : s ^ 3 * t < (6 * K) * t := calc
    s ^ 3 * t = s ^ 2 * (s * t) := by ring
    _ < s ^ 2 * (3 * v) := Nat.mul_lt_mul_of_pos_left h3 (by positivity)
    _ = (3 * s) * (s * v) := by ring
    _ < (3 * s) * (2 * u) := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
    _ = 6 * (s * u) := by ring
    _ ≤ 6 * (K * t) := Nat.mul_le_mul_left 6 h1
    _ = (6 * K) * t := by ring
  exact lt_of_not_ge fun h => (Nat.not_lt_of_ge (Nat.mul_le_mul_right t h)) hprod



end Problem

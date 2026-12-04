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

-- library carried over from sensitivity-block-sensitivity-v3-r1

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

-- from e02/library/l00
namespace Problem

noncomputable def orbitQueryCell {I : Type} [Fintype I]
    (x : I → Bool) (T : Finset I) (c : Bool) :
    Finset ((I → Bool) → Bool) := by
  classical
  exact Finset.univ.filter fun g =>
    g x = c ∧ ∀ i ∈ T, g (flip x {i}) ≠ g x

theorem orbitQuery_cutoff {I : Type} [Fintype I]
    (s : ℕ) (w : ((I → Bool) → Bool) → ℝ)
    (hw : ∀ g, 0 ≤ w g)
    (budget : ∀ (x : I → Bool) (T : Finset I), T.card = s → ∀ c : Bool,
      (∑ g ∈ orbitQueryCell x T c,
        w g * ((sensitivityAt g x : ℝ) - (s : ℝ))) ≤ 0) :
    ∀ f, 0 < w f → sensitivity f ≤ s := by
  classical
  intro f hf
  unfold sensitivity
  apply Finset.sup_le
  intro x _
  by_contra! hbad
  let U : Finset I := Finset.univ.filter fun i => f (flip x {i}) ≠ f x
  have hsize : s ≤ U.card := by
    change s ≤ sensitivityAt f x
    exact hbad.le
  obtain ⟨T, hTU, hcard⟩ := Finset.exists_subset_card_eq hsize
  have mem_cell (g : (I → Bool) → Bool) :
      g ∈ orbitQueryCell x T (f x) ↔
        g x = f x ∧ ∀ i ∈ T, g (flip x {i}) ≠ g x := by
    simp only [orbitQueryCell, Finset.mem_filter, Finset.mem_univ, true_and]
  have hfc : f ∈ orbitQueryCell x T (f x) := by
    refine (mem_cell f).mpr ⟨rfl, ?_⟩
    intro i hi
    have hu : i ∈ U := hTU hi
    exact (Finset.mem_filter.mp hu).2
  have hmin (g : (I → Bool) → Bool) (hg : g ∈ orbitQueryCell x T (f x)) :
      s ≤ sensitivityAt g x := by
    rw [← hcard]
    unfold sensitivityAt
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((mem_cell g).mp hg).2 i hi⟩
  have hnon (g : (I → Bool) → Bool) (hg : g ∈ orbitQueryCell x T (f x)) :
      0 ≤ w g * ((sensitivityAt g x : ℝ) - (s : ℝ)) := by
    apply mul_nonneg (hw g) (sub_nonneg.mpr ?_)
    exact_mod_cast hmin g hg
  have hpos : 0 < w f * ((sensitivityAt f x : ℝ) - (s : ℝ)) := by
    apply mul_pos hf (sub_pos.mpr ?_)
    exact_mod_cast hbad
  exact (not_lt_of_ge (budget x T hcard (f x)))
    (lt_of_lt_of_le hpos (Finset.single_le_sum hnon hfc))

end Problem

-- from e04/library/l00
namespace Problem

theorem seven_cycle_budget_contra (p q u v : ℝ)
    (hs : 18 * p ≤ 2) (hp : 18 * (1 - q) ≤ 2)
    (hss : 4 * (q - p) + 15 * (u - p) ≤ 4 * (1 - p))
    (hps : 2 * (q - p) + 15 * (q - v) ≤ 4 * q)
    (hsss : 6 * (v - u) ≤ 4 * (1 - u)) : False := by
  linarith only [hs, hp, hss, hps, hsss]

end Problem

namespace CertificateRefit

/-- At one base-colored input in the face supported on `U`, every opposite
certificate either supplies a sensitive coordinate in its positive part, or
can be reached by setting just its positives outside `U` and clearing just
its guards that were set in the face. -/
theorem simultaneous_refit {I J : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool)
    (B D : J → Finset I)
    (hsep : ∀ j, Disjoint (D j) (B j))
    (hcert : ∀ j (Z : Finset I), B j ⊆ Z → Disjoint (D j) Z →
      f (flip x Z) ≠ f x)
    (U : Finset I) :
    ∃ Y : Finset I, Y ⊆ U ∧ f (flip x Y) = f x ∧ ∀ j,
      (∃ i ∈ B j, i ∈ U ∧ i ∉ Y ∧
        f (flip (flip x Y) {i}) ≠ f (flip x Y)) ∨
      f (flip (flip x Y) ((B j \ U) ∪ (D j ∩ Y))) ≠ f (flip x Y) := by
  classical
  let F := U.powerset.filter fun Z => f (flip x Z) = f x
  have hzero : flip x (∅ : Finset I) = x := by
    funext i
    simp [flip]
  have hF : F.Nonempty := ⟨∅, by simp [F, hzero]⟩
  obtain ⟨Y, hY, hmax⟩ := Finset.exists_max_image F Finset.card hF
  have hYU : Y ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hY).1
  have hc : f (flip x Y) = f x := (Finset.mem_filter.mp hY).2
  have hadd (i : I) (hiU : i ∈ U) (hiY : i ∉ Y) :
      f (flip (flip x Y) {i}) ≠ f (flip x Y) := by
    intro he
    have hs : flip (flip x Y) {i} = flip x (insert i Y) := by
      funext a
      by_cases ha : a = i
      · subst a
        simp [flip, hiY]
      · simp [flip, ha]
    have hm : insert i Y ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hiU hYU), by rw [← hs, he, hc]⟩
    have hh := hmax (insert i Y) hm
    simp [hiY] at hh
  refine ⟨Y, hYU, hc, ?_⟩
  intro j
  by_cases hm : ∃ i ∈ B j, i ∈ U ∧ i ∉ Y
  · obtain ⟨i, hi, hiU, hiY⟩ := hm
    exact Or.inl ⟨i, hi, hiU, hiY, hadd i hiU hiY⟩
  · right
    let Z := (Y \ D j) ∪ (B j \ U)
    have hBZ : B j ⊆ Z := by
      intro i hi
      by_cases hiU : i ∈ U
      · have hiY : i ∈ Y := by
          by_contra hn
          exact hm ⟨i, hi, hiU, hn⟩
        exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
          ⟨hiY, fun hd => Finset.disjoint_left.mp (hsep j) hd hi⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi, hiU⟩)
    have hDZ : Disjoint (D j) Z := by
      apply Finset.disjoint_left.mpr
      intro i hd hz
      rcases Finset.mem_union.mp hz with hl | hr
      · exact (Finset.mem_sdiff.mp hl).2 hd
      · exact Finset.disjoint_left.mp (hsep j) hd (Finset.mem_sdiff.mp hr).1
    have hs : flip (flip x Y) ((B j \ U) ∪ (D j ∩ Y)) = flip x Z := by
      funext i
      by_cases hy : i ∈ Y
      · have hu := hYU hy
        by_cases hd : i ∈ D j <;> simp [flip, Z, hy, hu, hd]
      · by_cases hb : i ∈ B j <;> by_cases hu : i ∈ U <;>
          simp [flip, Z, hy, hb, hu]
    rw [hs, hc]
    exact hcert j Z hBZ hDZ

/-- Cross-certificate conflicts need not be absent. Even if arbitrarily many
other certificates guard a coordinate of `B j`, they do not obstruct the
packing bound unless they guard *two distinct* coordinates of some `B j`. -/
theorem packing_of_at_most_one_guarded_coordinate {I J : Type}
    [Fintype I] [Fintype J]
    (f : (I → Bool) → Bool) (x : I → Bool)
    (B D : J → Finset I) (w : J → ℝ) (d : ℝ)
    (hw : ∀ j, 0 ≤ w j)
    (hcap : ∀ i, (∑ j, if i ∈ B j then w j else 0) ≤ d)
    (hsep : ∀ j, Disjoint (D j) (B j))
    (hcert : ∀ j (Z : Finset I), B j ⊆ Z → Disjoint (D j) Z →
      f (flip x Z) ≠ f x)
    (hthin : ∀ j, (B j ∩ Finset.univ.biUnion D).card ≤ 1) :
    ∃ y : I → Bool, f y = f x ∧
      (∑ j, w j) ≤ d * (sensitivityAt f y : ℝ) := by
  classical
  let G := Finset.univ.biUnion D
  let U := Finset.univ \ G
  obtain ⟨Y, hYU, hc, hfit⟩ := simultaneous_refit f x B D hsep hcert U
  let y := flip x Y
  let T := Finset.univ.filter fun i => f (flip y {i}) ≠ f y
  have hit (j : J) : ∃ i ∈ B j, i ∈ T := by
    rcases hfit j with ⟨i, hi, _, _, hs⟩ | hs
    · exact ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
    · have hDY : D j ∩ Y = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        obtain ⟨hd, hy⟩ := Finset.mem_inter.mp hi
        exact (Finset.mem_sdiff.mp (hYU hy)).2
          (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hd⟩)
      let R := B j \ U
      have hR : R = B j ∩ G := by
        ext i
        simp [R, U]
      have hsmall : R.card ≤ 1 := by rw [hR]; exact hthin j
      have hdiff : f (flip y R) ≠ f y := by simpa [R, y, hDY] using hs
      have hne : R.Nonempty := by
        by_contra hn
        have he := Finset.not_nonempty_iff_eq_empty.mp hn
        have hz : flip y R = y := by funext i; simp [he, flip]
        exact hdiff (congrArg f hz)
      have hone : R.card = 1 := by
        have := Finset.card_pos.mpr hne
        omega
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hone
      have hiR : i ∈ R := by simp [hi]
      exact ⟨i, (Finset.mem_sdiff.mp hiR).1, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa [hi] using hdiff⟩⟩
  choose a haB haT using hit
  refine ⟨y, hc, ?_⟩
  calc
    (∑ j, w j) = ∑ j, ∑ i ∈ T, if a j = i then w j else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      simp [haT j]
    _ = ∑ i ∈ T, ∑ j, if a j = i then w j else 0 := Finset.sum_comm
    _ ≤ ∑ _i ∈ T, d := by
      apply Finset.sum_le_sum
      intro i _
      refine le_trans (Finset.sum_le_sum (g := fun j => if i ∈ B j then w j else 0) ?_) (hcap i)
      intro j _
      by_cases he : a j = i
      · have hb : i ∈ B j := he ▸ haB j
        simp [he, hb]
      · by_cases hb : i ∈ B j <;> simp [he, hb, hw j]
    _ = d * (sensitivityAt f y : ℝ) := by simp [T, sensitivityAt, mul_comm]

end CertificateRefit



end Problem

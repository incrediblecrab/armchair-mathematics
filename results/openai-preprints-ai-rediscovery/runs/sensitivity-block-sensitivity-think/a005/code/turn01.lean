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

namespace PrivateExit

noncomputable def dirs {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (y : I → Bool) : Finset I :=
  Finset.univ.filter fun i => f (flip y {i}) ≠ f y

private theorem mem_dirs {I : Type} [Fintype I]
    {f : (I → Bool) → Bool} {y : I → Bool} {i : I} :
    i ∈ dirs f y ↔ f (flip y {i}) ≠ f y := by
  classical
  simp [dirs]

private noncomputable def face {I : Type} [Fintype I]
    (x : I → Bool) (C : Finset I) : Finset (I → Bool) :=
  Finset.univ.filter fun y => ∀ j ∈ C, y j = x j

private theorem mem_face {I : Type} [Fintype I]
    {x y : I → Bool} {C : Finset I} :
    y ∈ face x C ↔ ∀ j ∈ C, y j = x j := by
  classical
  simp [face]

private theorem shorter {I : Type} (M : Finset I) {j : I} (hj : j ∈ M) :
    (M.erase j).card < M.card := by
  classical
  rw [Finset.card_erase_of_mem hj]
  have hp : 0 < M.card := Finset.card_pos.mpr ⟨j, hj⟩
  omega

private theorem twice {I : Type} (z : I → Bool) (T : Finset I) :
    flip (flip z T) T = z := by
  classical
  funext j
  by_cases hj : j ∈ T <;> simp [flip, hj]

private theorem swapFlips {I : Type} (z : I → Bool) (A B : Finset I) :
    flip (flip z A) B = flip (flip z B) A := by
  classical
  funext j
  by_cases ha : j ∈ A <;> by_cases hb : j ∈ B <;> simp [flip, ha, hb]

private theorem dropBit {I : Type} (z : I → Bool) (T : Finset I)
    {j : I} (hj : j ∈ T) :
    flip (flip z T) {j} = flip z (T.erase j) := by
  classical
  funext v
  by_cases h : v = j
  · subst v
    simp [flip, hj]
  · simp [flip, Finset.mem_erase, h]

private theorem reachable {I : Type} [Fintype I] (z a : I → Bool) :
    ∃ T : Finset I, flip z T = a := by
  classical
  refine ⟨Finset.univ.filter (fun j => z j ≠ a j), ?_⟩
  funext j
  cases hz : z j <;> cases ha : a j <;> simp [flip, hz, ha]

private theorem certificate {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) :
    ∃ C : Finset I, (∀ y ∈ face x C, f y = f x) ∧
      ∀ i ∈ C, ∃ y ∈ face x C, i ∈ dirs f y := by
  classical
  let Q (C : Finset I) := ∀ y ∈ face x C, f y = f x
  have H : ∃ n : ℕ, ∃ C : Finset I, C.card = n ∧ Q C := by
    refine ⟨_, Finset.univ, rfl, ?_⟩
    intro y hy
    exact congrArg f (funext fun j => (mem_face.mp hy) j (Finset.mem_univ _))
  obtain ⟨C, hcard, hc⟩ := Nat.find_spec H
  refine ⟨C, hc, ?_⟩
  intro i hi
  have hnc : ¬ Q (C.erase i) := by
    intro hq
    have hn : Nat.find H ≤ (C.erase i).card :=
      Nat.find_min' H ⟨C.erase i, rfl, hq⟩
    have hlt := shorter C hi
    omega
  change ¬ (∀ z ∈ face x (C.erase i), f z = f x) at hnc
  push_neg at hnc
  obtain ⟨z, hz, hbad⟩ := hnc
  have hd : z i ≠ x i := by
    intro he
    apply hbad
    apply hc z
    apply mem_face.mpr
    intro j hj
    by_cases hji : j = i
    · subst j
      exact he
    · exact (mem_face.mp hz) j (Finset.mem_erase.mpr ⟨hji, hj⟩)
  have hy : flip z {i} ∈ face x C := by
    apply mem_face.mpr
    intro j hj
    by_cases hji : j = i
    · subst j
      have hh : (!(z i)) = x i := by
        cases h1 : z i <;> cases h2 : x i <;> simp_all
      simpa [flip] using hh
    · simpa [flip, hji] using
        (mem_face.mp hz) j (Finset.mem_erase.mpr ⟨hji, hj⟩)
  refine ⟨flip z {i}, hy, mem_dirs.mpr ?_⟩
  rw [twice, hc _ hy]
  exact hbad

-- Project each face point to a nearest point y exposing i. Every differing
-- direction is sensitive at y^i but insensitive at y. In particular a pair
-- of private exits at a fixed y can account for only one distance-two point.
private theorem face_cover {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (C : Finset I) (i : I)
    (hc : ∀ y ∈ face x C, f y = f x)
    (he : ∃ y ∈ face x C, i ∈ dirs f y) :
    (face x C).card ≤
      ∑ y ∈ (face x C).filter (fun y => i ∈ dirs f y),
        2 ^ (dirs f (flip y {i}) \ dirs f y).card := by
  classical
  let E := (face x C).filter (fun y => i ∈ dirs f y)
  let D (y : I → Bool) := dirs f (flip y {i}) \ dirs f y
  change (face x C).card ≤ ∑ y ∈ E, 2 ^ (D y).card
  have cov : face x C ⊆ E.biUnion (fun y => (D y).powerset.image (flip y)) := by
    intro z hz
    obtain ⟨a, ha, hai⟩ := he
    obtain ⟨T, hT⟩ := reachable z a
    have H : ∃ n : ℕ, ∃ M : Finset I, M.card = n ∧ flip z M ∈ E := by
      refine ⟨_, T, rfl, ?_⟩
      rw [hT]
      exact Finset.mem_filter.mpr ⟨ha, hai⟩
    obtain ⟨M, hcard, hM⟩ := Nat.find_spec H
    let y := flip z M
    have hy : y ∈ E := hM
    have hyF : y ∈ face x C := (Finset.mem_filter.mp hy).1
    have hyi : i ∈ dirs f y := (Finset.mem_filter.mp hy).2
    refine Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_image.mpr
      ⟨M, Finset.mem_powerset.mpr ?_, twice z M⟩⟩
    intro j hj
    have hjC : j ∉ C := by
      intro h
      have h1 := (mem_face.mp hz) j h
      have h2 := (mem_face.mp hyF) j h
      have hh : (!(z j)) = z j := by
        simpa [y, flip, hj] using h2.trans h1.symm
      cases h3 : z j <;> simp [h3] at hh
    have hnext : flip y {j} ∈ face x C := by
      apply mem_face.mpr
      intro v hv
      have hvj : v ≠ j := by
        rintro rfl
        exact hjC hv
      simpa [flip, hvj] using (mem_face.mp hyF) v hv
    have hout : flip y {j} ∉ E := by
      intro hh
      change flip (flip z M) {j} ∈ E at hh
      rw [dropBit z M hj] at hh
      have hn : Nat.find H ≤ (M.erase j).card :=
        Nat.find_min' H ⟨M.erase j, rfl, hh⟩
      have hlt := shorter M hj
      omega
    have hstay : f (flip (flip y {j}) {i}) = f (flip y {j}) := by
      by_contra hn
      exact hout (Finset.mem_filter.mpr ⟨hnext, mem_dirs.mpr hn⟩)
    have hsame : f (flip y {j}) = f y := (hc _ hnext).trans (hc _ hyF).symm
    apply Finset.mem_sdiff.mpr
    constructor
    · apply mem_dirs.mpr
      rw [swapFlips y ({i} : Finset I) {j}, hstay, hsame]
      exact (mem_dirs.mp hyi).symm
    · exact fun h => (mem_dirs.mp h) hsame
  calc
    (face x C).card ≤ (E.biUnion (fun y => (D y).powerset.image (flip y))).card :=
      Finset.card_le_card cov
    _ ≤ ∑ y ∈ E, ((D y).powerset.image (flip y)).card := by
      apply Finset.card_biUnion_le
    _ ≤ ∑ y ∈ E, 2 ^ (D y).card := by
      apply Finset.sum_le_sum
      intro y _
      simpa only [Finset.card_powerset] using
        (Finset.card_image_le :
          ((D y).powerset.image (flip y)).card ≤ (D y).powerset.card)

-- A packing forces a single same-color vertex with a large two-step score.
-- The exponent counts private directions, not the neighbor's sensitivity:
-- even large sensitivities need not cost anything if the directions persist.
theorem fractional_two_step_witness {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (w : Finset I → ℝ)
    (hw : ∀ B, 0 ≤ w B)
    (hs : ∀ B, 0 < w B → f (flip x B) ≠ f x) :
    ∃ y, f y = f x ∧
      (∑ B : Finset I, w B) ≤
        ∑ i ∈ dirs f y,
          (∑ B : Finset I, if i ∈ B then w B else 0) *
            (2 : ℝ) ^ (dirs f (flip y {i}) \ dirs f y).card := by
  classical
  obtain ⟨C, hc, he⟩ := certificate f x
  let F := face x C
  let load (i : I) : ℝ := ∑ B : Finset I, if i ∈ B then w B else 0
  let p (y : I → Bool) (i : I) : ℝ :=
    (2 : ℝ) ^ (dirs f (flip y {i}) \ dirs f y).card
  let amt (y : I → Bool) (i : I) : ℝ :=
    if i ∈ dirs f y then load i * p y i else 0
  have hl (i : I) : 0 ≤ load i := by
    apply Finset.sum_nonneg
    intro B _
    split
    · exact hw B
    · exact le_rfl
  have hC : (∑ B : Finset I, w B) ≤ ∑ i ∈ C, load i := by
    calc
      _ ≤ ∑ B : Finset I, ∑ i ∈ C, (if i ∈ B then w B else 0) := by
        apply Finset.sum_le_sum
        intro B _
        by_cases hp : 0 < w B
        · have hit : ∃ i ∈ C, i ∈ B := by
            by_contra! hmiss
            apply hs B hp
            apply hc
            apply mem_face.mpr
            intro j hj
            simp [flip, hmiss j hj]
          obtain ⟨i, hi, hib⟩ := hit
          have hnon (j : I) (_ : j ∈ C) : 0 ≤ (if j ∈ B then w B else 0) := by
            split
            · exact hw B
            · exact le_rfl
          simpa only [if_pos hib] using Finset.single_le_sum hnon hi
        · have hzero := le_antisymm (le_of_not_gt hp) (hw B)
          simp [hzero]
      _ = _ := Finset.sum_comm
  have hcharge (i : I) (hi : i ∈ C) :
      (F.card : ℝ) ≤ ∑ y ∈ F, (if i ∈ dirs f y then p y i else 0) := by
    have hnat := face_cover f x C i hc (he i hi)
    have hr : (F.card : ℝ) ≤ ∑ y ∈ F.filter (fun y => i ∈ dirs f y), p y i := by
      dsimp only [F, p]
      exact_mod_cast hnat
    simpa only [Finset.sum_filter] using hr
  have hcoll : (F.card : ℝ) * (∑ B : Finset I, w B) ≤
      ∑ y ∈ F, ∑ i ∈ C, amt y i := by
    calc
      _ ≤ (F.card : ℝ) * (∑ i ∈ C, load i) :=
        mul_le_mul_of_nonneg_left hC (by positivity)
      _ = ∑ i ∈ C, load i * (F.card : ℝ) := by
        rw [mul_comm, Finset.sum_mul]
      _ ≤ ∑ i ∈ C, ∑ y ∈ F, amt y i := by
        apply Finset.sum_le_sum
        intro i hi
        simpa only [amt, Finset.mul_sum, mul_ite, mul_zero] using
          mul_le_mul_of_nonneg_left (hcharge i hi) (hl i)
      _ = _ := Finset.sum_comm
  have hx : x ∈ F := mem_face.mpr fun _ _ => rfl
  have hex : ∃ y ∈ F, (∑ B : Finset I, w B) ≤ ∑ i ∈ C, amt y i := by
    by_contra! hall
    have hlt : (∑ y ∈ F, ∑ i ∈ C, amt y i) <
        ∑ _y ∈ F, (∑ B : Finset I, w B) :=
      Finset.sum_lt_sum (fun y hy => (hall y hy).le) ⟨x, hx, hall x hx⟩
    exact (not_lt_of_ge hcoll) (by simpa only [Finset.sum_const, nsmul_eq_mul] using hlt)
  obtain ⟨y, hy, hscore⟩ := hex
  refine ⟨y, hc y hy, hscore.trans ?_⟩
  change (∑ i ∈ C, amt y i) ≤ ∑ i ∈ dirs f y, load i * p y i
  calc
    _ = ∑ i ∈ C.filter (fun i => i ∈ dirs f y), load i * p y i := by
      rw [Finset.sum_filter]
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        exact (Finset.mem_filter.mp hi).2
      · intro i _ _
        exact mul_nonneg (hl i) (by dsimp only [p]; positivity)

end PrivateExit



end Problem

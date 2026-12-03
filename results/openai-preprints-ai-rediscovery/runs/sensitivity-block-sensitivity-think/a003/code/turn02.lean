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

private noncomputable def ocPins {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : Finset I :=
  Finset.univ.filter fun i => f (flip x {i}) = false

private theorem oc_back {I : Type} (x : I → Bool) (i : I) :
    flip (flip x {i}) {i} = x := by
  classical
  funext k
  by_cases hk : k = i <;> simp [flip, hk]

private theorem oc_comm {I : Type} (x : I → Bool) (i j : I) :
    flip (flip x {i}) {j} = flip (flip x {j}) {i} := by
  classical
  funext k
  simp only [flip, Finset.mem_singleton]
  split_ifs <;> rfl

private theorem oc_two {I : Type} [Fintype I] {f : (I → Bool) → Bool}
    (hs : ∀ z, f z = false → sensitivityAt f z ≤ 1)
    {z : I → Bool} (hz : f z = false) {i j : I} (hij : i ≠ j)
    (hi : f (flip z {i}) = true) (hj : f (flip z {j}) = true) : False := by
  classical
  let U := Finset.univ.filter fun k => f (flip z {k}) ≠ f z
  have hU : U.card ≤ 1 := hs z hz
  have hsub : ({i, j} : Finset I) ⊆ U := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> simp [U, hi, hj, hz]
  have hle := Finset.card_le_card hsub
  have hp : ({i, j} : Finset I).card = 2 := by simp [hij]
  omega

private theorem oc_square {I : Type} [Fintype I] {f : (I → Bool) → Bool}
    (hs : ∀ z, f z = false → sensitivityAt f z ≤ 1)
    {z : I → Bool} {i j : I} (hz : f z = true)
    (hi : f (flip z {i}) = true) (hj : f (flip z {j}) = true) :
    f (flip (flip z {i}) {j}) = true := by
  classical
  by_cases he : i = j
  · subst j
    simpa only [oc_back] using hz
  · cases hh : f (flip (flip z {i}) {j}) with
    | true => rfl
    | false =>
      exact (oc_two hs hh he
        (by simpa only [oc_comm z i j, oc_back] using hj)
        (by simpa only [oc_back] using hi)).elim

private theorem oc_step {I : Type} [Fintype I] {f : (I → Bool) → Bool}
    (hs : ∀ z, f z = false → sensitivityAt f z ≤ 1)
    {z : I → Bool} {i : I} (hz : f z = true) (hi : f (flip z {i}) = true) :
    ocPins f (flip z {i}) = ocPins f z := by
  classical
  ext j
  simp only [ocPins, Finset.mem_filter, Finset.mem_univ, true_and]
  have h₁ : f (flip z {j}) = true → f (flip (flip z {i}) {j}) = true :=
    oc_square hs hz hi
  have h₂ : f (flip (flip z {i}) {j}) = true → f (flip z {j}) = true := by
    intro h
    have hh := oc_square hs (z := flip z {i}) (i := i) (j := j) hi
      (by simpa only [oc_back] using hz) h
    simpa only [oc_back] using hh
  cases ha : f (flip z {j}) <;>
    cases hb : f (flip (flip z {i}) {j}) <;> simp_all

private theorem oc_free {I : Type} [Fintype I] {f : (I → Bool) → Bool}
    (hs : ∀ z, f z = false → sensitivityAt f z ≤ 1)
    {z : I → Bool} (hz : f z = true) (S : Finset I)
    (hS : ∀ i ∈ S, i ∉ ocPins f z) :
    f (flip z S) = true ∧ ocPins f (flip z S) = ocPins f z := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have e : flip z (∅ : Finset I) = z := by funext k; simp [flip]
    exact e.symm ▸ And.intro hz (rfl : ocPins f z = ocPins f z)
  | @insert i T hi ih =>
    have ht := ih (fun k hk => hS k (Finset.mem_insert_of_mem hk))
    have hni : i ∉ ocPins f (flip z T) := by
      rw [ht.2]
      exact hS i (Finset.mem_insert_self _ _)
    have hv : f (flip (flip z T) {i}) = true := by
      cases he : f (flip (flip z T) {i}) with
      | true => rfl
      | false => exact (hni (by simp [ocPins, he])).elim
    have e : flip z (insert i T) = flip (flip z T) {i} := by
      funext k
      by_cases hk : k = i
      · subst k
        simp [flip, hi]
      · simp [flip, hk]
    rw [e]
    exact ⟨hv, (oc_step hs ht.1 hv).trans ht.2⟩

private theorem oc_cert {I : Type} [Fintype I] {f : (I → Bool) → Bool}
    (hs : ∀ z, f z = false → sensitivityAt f z ≤ 1)
    {z v : I → Bool} (hz : f z = true)
    (ha : ∀ i ∈ ocPins f z, v i = z i) :
    f v = true ∧ ocPins f v = ocPins f z := by
  classical
  let S := Finset.univ.filter fun i => z i ≠ v i
  have e : flip z S = v := by
    funext i
    cases h₁ : z i <;> cases h₂ : v i <;> simp [flip, S, h₁, h₂]
  have hh := oc_free hs hz S (by
    intro i hi hip
    exact (Finset.mem_filter.mp hi).2 (ha i hip).symm)
  simpa only [e] using hh

private noncomputable def ocConflicts {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (y z : I → Bool) : Finset I :=
  Finset.univ.filter fun i => i ∈ ocPins f y ∧ i ∈ ocPins f z ∧ y i ≠ z i

private theorem oc_neg {a b : Bool} (h : a ≠ b) : (!a) = b := by
  cases a <;> cases b <;> simp_all

private theorem oc_diff {I : Type} {f : (I → Bool) → Bool} {a b : I → Bool}
    (ha : f a = false) (hb : f b = true) : ∃ i, a i ≠ b i := by
  classical
  by_contra! he
  have e := congrArg f (funext he)
  simp [ha, hb] at e

private theorem oc_three {I : Type} [Fintype I] {f : (I → Bool) → Bool}
    (hs : ∀ z, f z = false → sensitivityAt f z ≤ 1)
    {y z : I → Bool} (hy : f y = true) (hz : f z = true)
    (hsep : ∃ i ∈ ocPins f y, y i ≠ z i) :
    3 ≤ (ocConflicts f y z).card := by
  classical
  let v : I → Bool := fun i => if i ∈ ocPins f y then y i else z i
  let u : I → Bool := fun i => if i ∈ ocPins f z then z i else v i
  have hv := oc_cert hs hy (v := v) (fun i hi => by simp [v, hi])
  have hu := oc_cert hs hz (v := u) (fun i hi => by simp [u, hi])
  have diff (i : I) : v i ≠ u i ↔ i ∈ ocConflicts f y z := by
    by_cases hyi : i ∈ ocPins f y <;> by_cases hzi : i ∈ ocPins f z <;>
      simp [v, u, ocConflicts, hyi, hzi]
  obtain ⟨i, hik⟩ : ∃ i, i ∈ ocConflicts f y z := by
    by_contra hnone
    have e : v = u := by
      funext i
      by_contra hd
      exact hnone ⟨i, (diff i).mp hd⟩
    have ep := hv.2.symm.trans ((congrArg (ocPins f) e).trans hu.2)
    obtain ⟨i, hi, hne⟩ := hsep
    have hi' : i ∈ ocPins f z := by simpa only [← ep] using hi
    exact hnone ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hi', hne⟩⟩
  have hip : i ∈ ocPins f y := (Finset.mem_filter.mp hik).2.1
  have hiv : i ∈ ocPins f v := by simpa only [hv.2] using hip
  let w := flip v {i}
  have hw : f w = false := (Finset.mem_filter.mp hiv).2
  have wi : w i = u i := by simpa [w, flip] using oc_neg ((diff i).mpr hik)
  obtain ⟨j, hj⟩ := oc_diff hw hu.1
  have hji : j ≠ i := by rintro rfl; exact hj wi
  have hjk : j ∈ ocConflicts f y z :=
    (diff j).mp (by simpa [w, flip, hji] using hj)
  have hw' : f (flip w {j}) = false := by
    cases hh : f (flip w {j}) with
    | false => rfl
    | true =>
      exact (oc_two hs hw hji.symm
        (by simpa only [w, oc_back] using hv.1) hh).elim
  have si : flip w {j} i = u i := by simpa [flip, hji.symm] using wi
  have sj : flip w {j} j = u j := by simpa [flip] using oc_neg hj
  obtain ⟨k, hk⟩ := oc_diff hw' hu.1
  have hki : k ≠ i := by rintro rfl; exact hk si
  have hkj : k ≠ j := by rintro rfl; exact hk sj
  have hkk : k ∈ ocConflicts f y z :=
    (diff k).mp (by simpa [w, flip, hki, hkj] using hk)
  have inc : ({i, j, k} : Finset I) ⊆ ocConflicts f y z := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact hik
    · exact hjk
    · exact hkk
  have hc : ({i, j, k} : Finset I).card = 3 := by
    simp [hji.symm, hki.symm, hkj.symm]
  simpa only [hc] using Finset.card_le_card inc

theorem oneSide_fractional_charge {I J : Type} [Fintype I] [Fintype J]
    (f : (I → Bool) → Bool)
    (hs : ∀ z, f z = false → sensitivityAt f z ≤ 1)
    (x : I → Bool) (hx : f x = false)
    (B : J → Finset I) (hon : ∀ j, f (flip x (B j)) = true)
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (load : ∀ i, (∑ j, if i ∈ B j then w j else 0) ≤ 1) :
    3 * (∑ j, w j) * ((∑ j, w j) - 1) ≤
      2 * ∑ j, w j *
        (((Finset.univ.filter fun i : I =>
          f (flip (flip x (B j)) {i}) = false) \ B j).card : ℝ) := by
  classical
  let y (j : J) := flip x (B j)
  let T (j : J) := ocPins f (y j) \ B j
  let D (j k : J) : ℝ := (((T j).filter fun i => i ∈ B k).card : ℝ)
  let W := ∑ j, w j
  have dge (j k : J) : 0 ≤ D j k := by dsimp only [D]; positivity
  have pair (j k : J) (hsep : ∃ i ∈ ocPins f (y j), y j i ≠ y k i) :
      3 ≤ D j k + D k j := by
    have hsub : ocConflicts f (y j) (y k) ⊆
        ((T j).filter fun i => i ∈ B k) ∪ ((T k).filter fun i => i ∈ B j) := by
      intro i hi
      obtain ⟨hp, hq, hn⟩ := (Finset.mem_filter.mp hi).2
      by_cases hj : i ∈ B j <;> by_cases hk : i ∈ B k
      · exact (hn (by simp [y, flip, hj, hk])).elim
      · simp [T, hp, hq, hj, hk]
      · simp [T, hp, hq, hj, hk]
      · exact (hn (by simp [y, flip, hj, hk])).elim
    have hh := (oc_three hs (hon j) (hon k) hsep).trans
      ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
    dsimp only [D]
    exact_mod_cast hh
  have low (j : J) : 3 * (W - 1) ≤ ∑ k, w k * (D j k + D k j) := by
    obtain ⟨i, hip, hix⟩ : ∃ i ∈ ocPins f (y j), y j i ≠ x i := by
      by_contra! hn
      have hf : f x = true :=
        (oc_cert hs (hon j) (v := x) (fun i hi => (hn i hi).symm)).1
      simp [hx] at hf
    have per (k : J) :
        3 * w k - 3 * (if i ∈ B k then w k else 0) ≤ w k * (D j k + D k j) := by
      by_cases hk : i ∈ B k
      · simp only [hk, ite_true, sub_self]
        exact mul_nonneg (hw k) (add_nonneg (dge j k) (dge k j))
      · have sep : ∃ l ∈ ocPins f (y j), y j l ≠ y k l :=
          ⟨i, hip, by simpa [y, flip, hk] using hix⟩
        calc
          _ = w k * 3 := by simp [hk, mul_comm]
          _ ≤ _ := mul_le_mul_of_nonneg_left (pair j k sep) (hw k)
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun k _ => per k)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hh
    have hi := load i
    dsimp only [W]
    linarith
  have dsum (j k : J) : D j k = ∑ i ∈ T j, if i ∈ B k then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp [D]
  have high (j : J) : (∑ k, w k * D j k) ≤ ((T j).card : ℝ) := by
    calc
      _ = ∑ i ∈ T j, ∑ k, if i ∈ B k then w k else 0 := by
        simp only [dsum, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : i ∈ B k <;> simp [hk]
      _ ≤ ∑ _i ∈ T j, (1 : ℝ) := Finset.sum_le_sum fun i _ => load i
      _ = _ := by simp
  have rev : (∑ j, w j * ∑ k, w k * D k j) = ∑ j, w j * ∑ k, w k * D j k := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  change 3 * W * (W - 1) ≤ 2 * ∑ j, w j * ((T j).card : ℝ)
  calc
    _ = ∑ j, w j * (3 * (W - 1)) := by
      rw [← Finset.sum_mul]
      dsimp only [W]
      ring
    _ ≤ ∑ j, w j * (∑ k, w k * (D j k + D k j)) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (low j) (hw j)
    _ = 2 * ∑ j, w j * ∑ k, w k * D j k := by
      simp only [mul_add, Finset.sum_add_distrib, rev, two_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (high j) (hw j))
      (by norm_num)

/-- A normalized weighted seed with rejecting sensitivity at most one cannot
violate the quadratic fractional criterion: its mass is at most
`1 + (2/3) * L * (L-1)`, which is at most `L²` for `L ≥ 1`. -/
theorem oneSide_weighted_packing_bound {I J : Type} [Fintype I] [Fintype J]
    (f : (I → Bool) → Bool)
    (hs : ∀ z, f z = false → sensitivityAt f z ≤ 1)
    (hzero : f (fun _ => false) = false)
    (B : J → Finset I) (hon : ∀ j, f (flip (fun _ => false) (B j)) = true)
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (load : ∀ i, (∑ j, if i ∈ B j then w j else 0) ≤ 1)
    (q L : ℝ) (hq : 0 < q) (hL : 1 ≤ L)
    (budget : ∀ z : I → Bool,
      (∑ i : I, if f (flip z {i}) ≠ f z then (if z i = true then q else 1) else 0) ≤
        L * (if f z = true then q else 1)) :
    (∑ j, w j) ≤ 1 + (2 / 3 : ℝ) * L * (L - 1) := by
  classical
  let x : I → Bool := fun _ => false
  let y (j : J) := flip x (B j)
  let T (j : J) := ocPins f (y j) \ B j
  let M (z : I → Bool) (i : I) : ℝ :=
    if f (flip z {i}) ≠ f z then (if z i = true then q else 1) else 0
  have h0 : f x = false := hzero
  have hy (j : J) : f (y j) = true := hon j
  have mn (z : I → Bool) (i : I) : 0 ≤ M z i := by
    dsimp only [M]
    split_ifs <;> first | exact hq.le | norm_num
  have hb (j : J) : (∑ i, M (y j) i) ≤ L * q := by
    simpa [M, hy j] using budget (y j)
  have hLL : 0 ≤ L * (L - 1) := mul_nonneg (by linarith) (sub_nonneg.mpr hL)
  have capAt (j : J) : ((T j).card : ℝ) ≤ L * (L - 1) := by
    by_cases ht : (T j).Nonempty
    · obtain ⟨i, hi⟩ := ht
      have hp : i ∈ ocPins f (y j) := (Finset.mem_sdiff.mp hi).1
      have hn : i ∉ B j := (Finset.mem_sdiff.mp hi).2
      have hiy : y j i = false := by simp [y, x, flip, hn]
      let z := flip (y j) {i}
      have hz : f z = false := (Finset.mem_filter.mp hp).2
      have hzi : z i = true := by simp [z, flip, hiy]
      have hback : f (flip z {i}) = true := by simpa only [z, oc_back] using hy j
      have hqL : q ≤ L := calc
        q = M z i := by simp [M, hback, hz, hzi]
        _ ≤ ∑ t, M z t :=
          Finset.single_le_sum (fun t _ => mn z t) (Finset.mem_univ i)
        _ ≤ L := by simpa [M, hz] using budget z
      obtain ⟨a, hap, hab⟩ : ∃ a ∈ ocPins f (y j), a ∈ B j := by
        by_contra! h
        have hh := (oc_cert hs (hy j) (v := x) (by
          intro a ha
          simp [y, flip, h a ha])).1
        simp [h0] at hh
      have count :
          (∑ t : I, ((if t = a then q else 0) + (if t ∈ T j then (1 : ℝ) else 0))) ≤
            ∑ t, M (y j) t := by
        apply Finset.sum_le_sum
        intro t _
        by_cases hta : t = a
        · subst t
          have haT : a ∉ T j := fun hh => (Finset.mem_sdiff.mp hh).2 hab
          have hfa : f (flip (y j) {a}) = false := (Finset.mem_filter.mp hap).2
          have hya : y j a = true := by simp [y, x, flip, hab]
          simp [haT, M, hy j, hfa, hya]
        · by_cases htT : t ∈ T j
          · have hpt : t ∈ ocPins f (y j) := (Finset.mem_sdiff.mp htT).1
            have hnt : t ∉ B j := (Finset.mem_sdiff.mp htT).2
            have hft : f (flip (y j) {t}) = false := (Finset.mem_filter.mp hpt).2
            have hyt : y j t = false := by simp [y, x, flip, hnt]
            simp [hta, htT, M, hy j, hft, hyt]
          · simpa only [if_neg hta, if_neg htT, add_zero] using mn (y j) t
      have he : (Finset.univ.filter fun t => t ∈ T j) = T j := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hsum : (∑ t : I, if t ∈ T j then (1 : ℝ) else 0) = ((T j).card : ℝ) := by
        rw [← Finset.sum_filter, he] <;> simp
      rw [Finset.sum_add_distrib, hsum] at count
      have hc : q + ((T j).card : ℝ) ≤ L * q := by
        simpa using count.trans (hb j)
      calc
        _ ≤ (L - 1) * q := by linarith only [hc]
        _ ≤ (L - 1) * L := mul_le_mul_of_nonneg_left hqL (sub_nonneg.mpr hL)
        _ = _ := mul_comm _ _
    · have he := Finset.not_nonempty_iff_eq_empty.mp ht
      simpa only [he, Finset.card_empty, Nat.cast_zero] using hLL
  let W := ∑ j, w j
  have charge : 3 * W * (W - 1) ≤ 2 * ∑ j, w j * ((T j).card : ℝ) :=
    oneSide_fractional_charge f hs x h0 B hon w hw load
  have cap : (∑ j, w j * ((T j).card : ℝ)) ≤ W * (L * (L - 1)) := by
    dsimp only [W]
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (capAt j) (hw j)
  change W ≤ 1 + (2 / 3 : ℝ) * L * (L - 1)
  by_cases hW : 0 < W
  · have hc : W * (3 * (W - 1)) ≤ W * (2 * (L * (L - 1))) := by
      calc
        _ = 3 * W * (W - 1) := by ring
        _ ≤ 2 * (W * (L * (L - 1))) :=
          charge.trans (mul_le_mul_of_nonneg_left cap (by norm_num))
        _ = _ := by ring
    by_contra! h
    have hstrict : 2 * (L * (L - 1)) < 3 * (W - 1) := by linarith only [h]
    exact (not_lt_of_ge hc) (mul_lt_mul_of_pos_left hstrict hW)
  · linarith only [not_lt.mp hW, hLL]



end Problem

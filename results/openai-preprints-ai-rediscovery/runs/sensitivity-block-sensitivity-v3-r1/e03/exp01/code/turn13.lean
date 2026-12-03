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

namespace OneSide

noncomputable def turn {I : Type} (x : I → Bool) (i : I) := flip x {i}

noncomputable def fixedDirs {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) : Finset I :=
  Finset.univ.filter fun i => f (turn x i) = false

theorem turn_twice {I : Type} (x : I → Bool) (i : I) :
    turn (turn x i) i = x := by
  classical
  funext k
  by_cases hk : k = i <;> simp [turn,flip,hk]

theorem turn_comm {I : Type} (x : I → Bool) (i j : I) :
    turn (turn x i) j = turn (turn x j) i := by
  classical
  funext k
  by_cases hi : k = i <;> by_cases hj : k = j <;> simp_all [turn,flip]

theorem two_true {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (cap : ∀ x, f x = false → sensitivityAt f x ≤ 1)
    (x : I → Bool) {i j : I} (hne : i ≠ j)
    (hi : f (turn x i) = true) (hj : f (turn x j) = true) :
    f x = true := by
  classical
  cases h : f x with
  | true => rfl
  | false =>
    let U := Finset.univ.filter fun k => f (flip x {k}) ≠ f x
    have incl : ({i,j} : Finset I) ⊆ U := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with hki | hkj
      · subst k
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change f (turn x i) ≠ f x
          simp [hi,h]⟩
      · subst k
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change f (turn x j) ≠ f x
          simp [hj,h]⟩
    have hh := (Finset.card_le_card incl).trans (cap x h)
    simp [hne] at hh

theorem square_true {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (cap : ∀ x, f x = false → sensitivityAt f x ≤ 1)
    (x : I → Bool) {i j : I} (hne : i ≠ j)
    (hi : f (turn x i) = true) (hj : f (turn x j) = true) :
    f (turn (turn x j) i) = true := by
  apply two_true f cap _ hne
  · simpa only [turn_twice] using hj
  · rw [turn_comm x j i,turn_twice]
    exact hi

theorem fixed_step {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (cap : ∀ x, f x = false → sensitivityAt f x ≤ 1)
    (x : I → Bool) (j : I) (hx : f x = true) (hj : f (turn x j) = true) :
    fixedDirs f (turn x j) = fixedDirs f x := by
  classical
  ext i
  simp only [fixedDirs, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases he : i = j
  · subst i
    simp [turn_twice,hx,hj]
  have fw := square_true f cap x he
  have bw := square_true f cap (turn x j) he
  rw [turn_twice] at bw
  cases ha : f (turn x i) <;> cases hb : f (turn (turn x j) i) <;> simp_all

theorem cube_fill {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (cap : ∀ x, f x = false → sensitivityAt f x ≤ 1)
    (x : I → Bool) (hx : f x = true) (z : I → Bool)
    (agree : ∀ i ∈ fixedDirs f x, z i = x i) :
    f z = true ∧ fixedDirs f z = fixedDirs f x := by
  classical
  have fill (T : Finset I) (free : ∀ i ∈ T, i ∉ fixedDirs f x) :
      f (flip x T) = true ∧ fixedDirs f (flip x T) = fixedDirs f x := by
    induction T using Finset.induction_on with
    | empty =>
      have he : flip x (∅ : Finset I) = x := by funext i; simp [flip]
      simpa only [he] using And.intro hx (rfl : fixedDirs f x = fixedDirs f x)
    | @insert i T hi ih =>
      obtain ⟨ht,hd⟩ := ih (fun k hk => free k (Finset.mem_insert_of_mem hk))
      have hf := free i (Finset.mem_insert_self i T)
      rw [← hd] at hf
      have ht' : f (turn (flip x T) i) = true := by simpa [fixedDirs] using hf
      have he : flip x (insert i T) = turn (flip x T) i := by
        funext k
        by_cases hk : k = i <;> simp [turn,flip,hk,hi]
      rw [he]
      exact ⟨ht',(fixed_step f cap _ i ht ht').trans hd⟩
  let D := Finset.univ.filter fun i => x i ≠ z i
  have he : flip x D = z := by
    funext i
    cases ha : x i <;> cases hb : z i <;> simp [flip,D,ha,hb]
  rw [← he]
  exact fill D fun i hi hfix => (Finset.mem_filter.mp hi).2 (agree i hfix).symm

noncomputable def charge {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x y : I → Bool) : ℕ :=
  ((fixedDirs f x).filter fun i => y i = true).card

theorem missed_charge {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (base : f (fun _ => false) = false)
    (cap : ∀ x, f x = false → sensitivityAt f x ≤ 1)
    (x y : I → Bool) (hx : f x = true) (hy : f y = true)
    (miss : charge f x y = 0) : 2 ≤ charge f y x := by
  classical
  have empty : ((fixedDirs f x).filter fun i => y i = true) = ∅ :=
    Finset.card_eq_zero.mp miss
  have off (i : I) (hi : i ∈ fixedDirs f x) : y i = false := by
    cases he : y i with
    | false => rfl
    | true =>
      have h : i ∈ (fixedDirs f x).filter (fun k => y k = true) :=
        Finset.mem_filter.mpr ⟨hi,he⟩
      rw [empty] at h
      contradiction
  let w (i : I) := if i ∈ fixedDirs f x then x i else y i
  obtain ⟨hw,fw⟩ := cube_fill f cap x hx w (fun i hi => by simp [w,hi])
  have mismatch (i : I) (hne : w i ≠ y i) : i ∈ fixedDirs f x ∧ x i = true := by
    by_cases hi : i ∈ fixedDirs f x
    · exact ⟨hi,by simpa [w,hi,off i hi] using hne⟩
    · simp [w,hi] at hne
  by_contra! hsmall
  have lone : (((fixedDirs f y).filter fun i => x i = true).card) ≤ 1 := by
    change charge f y x ≤ 1
    omega
  by_cases agree : ∀ i ∈ fixedDirs f y, w i = y i
  · have eq := (cube_fill f cap y hy w agree).2
    have he : fixedDirs f y = fixedDirs f x := eq.symm.trans fw
    have ht := (cube_fill f cap y hy (fun _ => false) (fun i hi =>
      (off i (he ▸ hi)).symm)).1
    simp [base] at ht
  · push Not at agree
    obtain ⟨i,hi,hd⟩ := agree
    obtain ⟨hix,hit⟩ := mismatch i hd
    have ht : f (turn w i) = true := by
      apply (cube_fill f cap y hy _ ?_).1
      intro j hj
      by_cases ji : j = i
      · subst j
        simp [turn,flip,w,hix,hit,off i hix]
      · have same : w j = y j := by
          by_contra hne
          exact ji (Finset.card_le_one.mp lone _ (Finset.mem_filter.mpr
            ⟨hj,(mismatch j hne).2⟩) _ (Finset.mem_filter.mpr ⟨hi,hit⟩))
        simpa [turn,flip,ji] using same
    have hiw : i ∈ fixedDirs f w := fw.symm ▸ hix
    have hf : f (turn w i) = false := (Finset.mem_filter.mp hiw).2
    simp [ht] at hf

theorem fractional_one_side {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    {b d v : ℕ} (B : Fin b → Finset I)
    (base : f (fun _ => false) = false)
    (cap : ∀ x, f x = false → sensitivityAt f x ≤ 1)
    (width : ∀ x, f x = true → sensitivityAt f x ≤ v)
    (hit : ∀ j, f (flip (fun _ => false) (B j)) = true)
    (load : ∀ i, Fintype.card {j : Fin b // i ∈ B j} ≤ d) : b ≤ d*v := by
  classical
  let X (j : Fin b) := flip (fun _ => false) (B j)
  let c (j l : Fin b) := charge f (X j) (X l)
  have pair (j l : Fin b) : 2 ≤ c j l + c l j := by
    have h₁ : c j l = 0 → 2 ≤ c l j :=
      missed_charge f base cap _ _ (hit j) (hit l)
    have h₂ : c l j = 0 → 2 ≤ c j l :=
      missed_charge f base cap _ _ (hit l) (hit j)
    omega
  have row (j : Fin b) : ∑ l : Fin b, c j l ≤ d*v := by
    have sz : (fixedDirs f (X j)).card ≤ v := by
      apply le_trans _ (width (X j) (hit j))
      unfold sensitivityAt
      apply Finset.card_le_card
      intro i hi
      have hf : f (turn (X j) i) = false := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change f (turn (X j) i) ≠ f (X j)
        simp [hf,show f (X j) = true from hit j]⟩
    calc
      _ = ∑ l : Fin b, ∑ i ∈ fixedDirs f (X j), (if i ∈ B l then 1 else 0 : ℕ) := by
        apply Finset.sum_congr rfl
        intro l _
        simp [c,charge,Finset.card_filter,X,flip]
      _ = ∑ i ∈ fixedDirs f (X j), ∑ l : Fin b, (if i ∈ B l then 1 else 0 : ℕ) :=
        Finset.sum_comm
      _ ≤ ∑ _i ∈ fixedDirs f (X j), d := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [Fintype.card_subtype,Finset.card_filter] using load i
      _ = (fixedDirs f (X j)).card * d := by simp
      _ ≤ d*v := by simpa [Nat.mul_comm] using Nat.mul_le_mul_right d sz
  have total : (∑ j : Fin b, ∑ l : Fin b, c j l) ≤ b*(d*v) := by
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin b))) (fun j _ => row j)
  have rev : (∑ j : Fin b, ∑ l : Fin b, c l j) = ∑ j : Fin b, ∑ l : Fin b, c j l :=
    Finset.sum_comm
  have count : (∑ _j : Fin b, ∑ _l : Fin b, (2:ℕ)) ≤
      ∑ j : Fin b, ∑ l : Fin b, (c j l + c l j) :=
    Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => pair j l
  simp only [Finset.sum_add_distrib,rev] at count
  have hh : b*(b*2) ≤ b*(d*v) + b*(d*v) := by
    simpa using count.trans (Nat.add_le_add total total)
  by_contra! bad
  have pos : 0 < b := by omega
  nlinarith [Nat.mul_lt_mul_of_pos_left bad pos]

end OneSide



end Problem

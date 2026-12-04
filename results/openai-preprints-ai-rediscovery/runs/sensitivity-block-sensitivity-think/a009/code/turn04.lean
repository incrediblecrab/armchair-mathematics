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

-- from e05/library/l00
namespace DoubleSlice

def d₀ (f : BitVec 8) : BitVec 8 :=
  f ^^^ (((f &&& 0x55) <<< 1) ||| ((f >>> 1) &&& 0x55))

def d₁ (f : BitVec 8) : BitVec 8 :=
  f ^^^ (((f &&& 0x33) <<< 2) ||| ((f >>> 2) &&& 0x33))

def d₂ (f : BitVec 8) : BitVec 8 :=
  f ^^^ (((f &&& 0x0f) <<< 4) ||| ((f >>> 4) &&& 0x0f))

def fits (f h : BitVec 8) : Prop :=
  let a := d₀ f
  let b := d₁ f
  let c := d₂ f
  let two := (a &&& b) ||| (a &&& c) ||| (b &&& c)
  let e := f ^^^ h
  ((~~~f) &&& (two ||| (e &&& (a ||| b ||| c)))) = 0 ∧
    (f &&& ((a &&& b &&& c) ||| (e &&& two))) = 0

def literal (f : BitVec 8) : Prop :=
  f = 0xaa ∨ f = 0x55 ∨ f = 0xcc ∨ f = 0x33 ∨ f = 0xf0 ∨ f = 0x0f

theorem frozen_or_empty_boundary (f h : BitVec 8)
    (hf : fits f h) (hh : fits h f) :
    f = h ∨ (f = 0 ∧ (h = 0xff ∨ literal h)) ∨
      (h = 0 ∧ (f = 0xff ∨ literal f)) := by
  unfold fits d₀ d₁ d₂ at hf hh
  unfold literal
  bv_decide

theorem fixed_slice_misses_direction (f : BitVec 8) (hf : fits f f) :
    d₀ f = 0 ∨ d₁ f = 0 ∨ d₂ f = 0 := by
  unfold fits d₀ d₁ d₂ at hf
  unfold d₀ d₁ d₂
  bv_decide

theorem three_regions_contra (a b c e A B C : ℝ)
    (ha : 1/4 ≤ a) (hb : 1/4 ≤ b) (hc : 1/4 ≤ c)
    (he : 0 ≤ e) (hvol : a+b+c+e ≤ 1)
    (hA : 2*a*(1-a) ≤ A) (hB : 2*b*(1-b) ≤ B) (hC : 2*c*(1-c) ≤ C)
    (hbd : A+B+C ≤ 4*e) : False := by
  have lower (x : ℝ) (hl : 1/4 ≤ x) (hu : x ≤ 1/2) :
      3/8 ≤ 2*x*(1-x) := by
    have p := mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 3/4-x by linarith)
    nlinarith only [p]
  have la := lower a ha (by linarith)
  have lb := lower b hb (by linarith)
  have lc := lower c hc (by linarith)
  linarith only [ha,hb,hc,hvol,hA,hB,hC,hbd,la,lb,lc]

end DoubleSlice

set_option maxHeartbeats 3000000 in
/-- At weighted budget `(3, 3/2)`, three accepting singletons at a rejecting
empty input force every unit-load fractional packing to have mass at most
`15/2`. Every accepting block avoiding the three singletons uses at least
two of their at most nine sensitive addition coordinates. -/
theorem three_singletons_fractional_cut {I : Type} [Fintype I] [DecidableEq I]
    (g : Finset I → Bool)
    (budget : ∀ X : Finset I,
      2 * ((Finset.univ \ X).filter (fun k => g (insert k X) ≠ g X)).card +
      3 * (X.filter (fun k => g (X.erase k) ≠ g X)).card ≤
        (if g X then 9 else 6))
    (hzero : g ∅ = false)
    (P : Finset I) (hp : P.card = 3) (acc : ∀ a ∈ P, g {a} = true)
    (F : Finset (Finset I)) (w : Finset I → ℝ)
    (accepts : ∀ B ∈ F, g B = true) (nonneg : ∀ B ∈ F, 0 ≤ w B)
    (load : ∀ i : I, (∑ B ∈ F, if i ∈ B then w B else 0) ≤ 1) :
    (∑ B ∈ F, w B) ≤ 15 / 2 := by
  classical
  let up (X : Finset I) := (Finset.univ \ X).filter (fun k => g (insert k X) ≠ g X)
  let down (X : Finset I) := X.filter (fun k => g (X.erase k) ≠ g X)
  let H := P.biUnion (fun a => up {a})
  have cap (X : Finset I) :
      2 * (up X).card + 3 * (down X).card ≤ (if g X then 9 else 6) := budget X
  have frozen (X : Finset I) (hd : (if g X then 3 else 2) ≤ (down X).card)
      (i : I) : g (insert i X) = g X := by
    by_cases hi : i ∈ X
    · rw [Finset.insert_eq_of_mem hi]
    by_contra hn
    have hm : i ∈ up X := Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩, hn⟩
    have hpos := Finset.card_pos.mpr (show (up X).Nonempty from ⟨i, hm⟩)
    have hb := cap X
    cases e : g X <;> simp [e] at hd hb <;> omega
  have guardBound (a : I) (ha : a ∈ P) : (up {a}).card ≤ 3 := by
    have hm : a ∈ down {a} := Finset.mem_filter.mpr
      ⟨by simp, by simp [hzero, acc a ha]⟩
    have hd := Finset.card_pos.mpr (show (down {a}).Nonempty from ⟨a, hm⟩)
    have hb := cap {a}
    simp [acc a ha] at hb
    omega
  have hH : H.card ≤ 9 := calc
    H.card ≤ ∑ a ∈ P, (up {a}).card := by apply Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ P, 3 := Finset.sum_le_sum guardBound
    _ = 9 := by simp [hp]
  have clean_one (a : I) (ha : a ∈ P) (r : I) (hr : r ∉ H) :
      g (insert r {a}) = true := by
    by_cases e : r = a
    · simpa [e] using acc a ha
    by_contra hn
    apply hr
    apply Finset.mem_biUnion.mpr
    refine ⟨a, ha, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simpa using e⟩
    · simpa only [acc a ha] using hn
  have small_good (a : I) (ha : a ∈ P) (D : Finset I)
      (clean : ∀ r ∈ D, r ∉ H) (hs : D.card ≤ 1) : g (insert a D) = true := by
    by_cases hD : D = ∅
    · simpa [hD] using acc a ha
    obtain ⟨r, hr⟩ := Finset.nonempty_iff_ne_empty.mpr hD
    have eqD : ({r} : Finset I) = D :=
      Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hr) (by simpa using hs)
    have e : insert a D = insert r {a} := by
      rw [← eqD]
      ext z
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [e]
    exact clean_one a ha r (clean r hr)
  have cover : ∀ m : ℕ, ∀ B : Finset I, B.card = m → g B = true →
      2 ≤ 2 * (P ∩ B).card + (H ∩ B).card := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro B hm hB
      by_contra! bad
      have avoid (i : I) (hi : i ∈ B) : i ∉ P := by
        intro h
        have hc := Finset.card_pos.mpr
          (show (P ∩ B).Nonempty from ⟨i, Finset.mem_inter.mpr ⟨h, hi⟩⟩)
        omega
      have del (i : I) (hi : i ∈ B) : g (B.erase i) = false := by
        cases he : g (B.erase i) with
        | false => rfl
        | true =>
          exfalso
          have hpos := Finset.card_pos.mpr (show B.Nonempty from ⟨i, hi⟩)
          have hlt : (B.erase i).card < m := by rw [Finset.card_erase_of_mem hi]; omega
          have prev := ih (B.erase i).card hlt (B.erase i) rfl he
          have monoCard (D : Finset I) : (D ∩ B.erase i).card ≤ (D ∩ B).card := by
            apply Finset.card_le_card
            intro z hz
            obtain ⟨hd, he'⟩ := Finset.mem_inter.mp hz
            exact Finset.mem_inter.mpr ⟨hd, (Finset.mem_erase.mp he').2⟩
          have hp' := monoCard P
          have hh' := monoCard H
          omega
      have subDown : B ⊆ down B := by
        intro i hi
        exact Finset.mem_filter.mpr ⟨hi, by simp [del i hi, hB]⟩
      have bdown := Finset.card_le_card subDown
      have hb := cap B
      simp [hB] at hb
      have bsize : B.card ≤ 3 := by omega
      have bne : B ≠ ∅ := by
        intro e
        simp [e, hzero] at hB
      obtain ⟨k, hk, clean⟩ : ∃ k ∈ B, ∀ r ∈ B.erase k, r ∉ H := by
        by_cases hit : ∃ j ∈ B, j ∈ H
        · obtain ⟨j, hj, hjH⟩ := hit
          refine ⟨j, hj, ?_⟩
          intro r hr hrH
          obtain ⟨hne, hrB⟩ := Finset.mem_erase.mp hr
          have sub : ({r, j} : Finset I) ⊆ H ∩ B := by
            intro t ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨hrH, hrB⟩
            · exact Finset.mem_inter.mpr ⟨hjH, hj⟩
          have hc := Finset.card_le_card sub
          have ht : ({r, j} : Finset I).card = 2 := by simp [hne]
          omega
        · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr bne
          exact ⟨j, hj, fun r hr hrH => hit ⟨r, (Finset.mem_erase.mp hr).2, hrH⟩⟩
      let R := B.erase k
      have hRB : R ⊆ B := Finset.erase_subset _ _
      have hrc : R.card = B.card - 1 := Finset.card_erase_of_mem hk
      have hR : g R = false := del k hk
      have topEq : insert k R = B := Finset.insert_erase hk
      have raiseA (a : I) (ha : a ∈ P) : g (insert a R) = true := by
        by_cases small : R.card ≤ 1
        · exact small_good a ha R clean small
        have bigB : 3 ≤ B.card := by omega
        have lockB := frozen B (by simpa [hB] using bigB.trans bdown) a
        cases hy : g (insert a R) with
        | true => rfl
        | false =>
          exfalso
          have sub : R ⊆ down (insert a R) := by
            intro r hr
            have har : a ≠ r := by
              rintro rfl
              exact avoid a (hRB hr) ha
            have trim : (insert a R).erase r = insert a (R.erase r) := by
              ext t
              simp only [Finset.mem_insert, Finset.mem_erase]
              grind
            have hc : (R.erase r).card ≤ 1 := by rw [Finset.card_erase_of_mem hr]; omega
            have hg := small_good a ha (R.erase r)
              (fun j hj => clean j (Finset.mem_erase.mp hj).2) hc
            exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hr, by simp [trim, hg, hy]⟩
          have hd : 2 ≤ (down (insert a R)).card :=
            le_trans (by omega : 2 ≤ R.card) (Finset.card_le_card sub)
          have lockR := frozen (insert a R) (by simpa [hy] using hd) k
          rw [Finset.insert_comm k a R, topEq, lockB, hB, hy] at lockR
          contradiction
      have sub : insert k P ⊆ up R := by
        intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [R]⟩,
            by rw [topEq, hB, hR]; decide⟩
        · have nt : t ∉ R := fun hr => avoid t (hRB hr) ht
          exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, nt⟩,
            by rw [raiseA t ht, hR]; decide⟩
      have hc := Finset.card_le_card sub
      have four : (insert k P).card = 4 := by simp [avoid k hk, hp]
      have hbr := cap R
      simp [hR] at hbr
      omega
  have countLoad (D : Finset I) :
      (∑ B ∈ F, ((D ∩ B).card : ℝ) * w B) ≤ (D.card : ℝ) := by
    calc
      _ = ∑ B ∈ F, ∑ i ∈ D, (if i ∈ B then w B else 0) := by
        apply Finset.sum_congr rfl
        intro B _
        have filt : D.filter (fun i => i ∈ B) = D ∩ B := by ext i; simp
        simp only [← Finset.sum_filter, filt, Finset.sum_const, nsmul_eq_mul]
      _ = ∑ i ∈ D, ∑ B ∈ F, (if i ∈ B then w B else 0) := Finset.sum_comm
      _ ≤ ∑ _i ∈ D, (1 : ℝ) := Finset.sum_le_sum (fun i _ => load i)
      _ = _ := by simp
  have charged : 2 * (∑ B ∈ F, w B) ≤
      2 * (∑ B ∈ F, ((P ∩ B).card : ℝ) * w B) +
          (∑ B ∈ F, ((H ∩ B).card : ℝ) * w B) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro B hBF
    have hn := cover B.card B rfl (accepts B hBF)
    have hr : (2 : ℝ) ≤ 2 * ((P ∩ B).card : ℝ) + ((H ∩ B).card : ℝ) := by
      exact_mod_cast hn
    calc
      2 * w B ≤ (2 * ((P ∩ B).card : ℝ) + ((H ∩ B).card : ℝ)) * w B :=
        mul_le_mul_of_nonneg_right hr (nonneg B hBF)
      _ = _ := by ring
  have hp' : (P.card : ℝ) = 3 := by exact_mod_cast hp
  have hh' : (H.card : ℝ) ≤ 9 := by exact_mod_cast hH
  linarith only [charged, countLoad P, countLoad H, hp', hh']



end Problem

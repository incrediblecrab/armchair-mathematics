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

namespace FaceSeed

def parents {I : Type} [DecidableEq I] (g : Finset I → Bool)
    (X : Finset I) (v : Bool) : Finset I :=
  X.filter fun i => g (X.erase i) = v

def deletionOK {I : Type} [DecidableEq I] (g : Finset I → Bool)
    (X : Finset I) : Prop :=
  (parents g X (!(g X))).card ≤ if g X then 3 else 2

def falls {I : Type} [DecidableEq I] (g : Finset I → Bool)
    (X : Finset I) : Finset I :=
  X.filter fun i => g (X.erase i) ≠ g X

def delCap (c : Bool) : ℕ := if c then 3 else 2
def costCap (c : Bool) : ℕ := if c then 9 else 6

structure Star {I : Type} [DecidableEq I] (g : Finset I → Bool)
    (X D U : Finset I) (c : Bool) : Prop where
  center : g X = c
  down_mem : D ⊆ X
  up_out : ∀ i ∈ U, i ∉ X
  down_val : ∀ i ∈ D, g (X.erase i) = !c
  up_val : ∀ i ∈ U, g (insert i X) = !c

def LegalOn {I : Type} [DecidableEq I] (g : Finset I → Bool) (J : Finset I) : Prop :=
  ∀ (X D U : Finset I) (c : Bool), X ⊆ J → U ⊆ J → Star g X D U c →
    3 * D.card + 2 * U.card ≤ costCap c

def iterateSeed {I : Type} [DecidableEq I] (seed : Finset I → Bool)
    (k : ℕ) : Finset I → Bool :=
  Nat.rec seed (fun _ h X =>
    if X.card ≤ 5 then seed X else decide (2 < (parents h X true).card)) k

def decode {I : Type} [DecidableEq I] (seed : Finset I → Bool) (X : Finset I) : Bool :=
  iterateSeed seed X.card X

theorem decode_small {I : Type} [DecidableEq I] (seed : Finset I → Bool)
    (X : Finset I) (hx : X.card ≤ 5) : decode seed X = seed X := by
  have h (k : ℕ) : iterateSeed seed k X = seed X := by
    cases k with
    | zero => rfl
    | succ k =>
      change (if X.card ≤ 5 then seed X else _) = seed X
      rw [if_pos hx]
  exact h _

private theorem decode_rule {I : Type} [DecidableEq I] (seed : Finset I → Bool)
    (X : Finset I) (hx : ¬ X.card ≤ 5) :
    decode seed X = decide (2 < (parents (decode seed) X true).card) := by
  let k := X.card - 1
  have hk : X.card = k + 1 := by dsimp only [k]; omega
  have same : parents (iterateSeed seed k) X true = parents (decode seed) X true := by
    unfold parents
    apply Finset.filter_congr
    intro i hi
    have h : (X.erase i).card = k := by rw [Finset.card_erase_of_mem hi, hk]; omega
    simp only [decode, h]
  change iterateSeed seed X.card X = _
  conv_lhs => rw [hk]
  change (if X.card ≤ 5 then seed X else decide (2 < (parents (iterateSeed seed k) X true).card)) = _
  rw [if_neg hx, same]

private theorem split_count {I : Type} [DecidableEq I]
    (S : Finset I) (p : I → Bool) :
    (S.filter fun i => p i = false).card +
      (S.filter fun i => p i = true).card = S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    cases h : p i <;> simp [Finset.filter_insert, h, hi] <;> omega

private theorem face_del {I : Type} [DecidableEq I] (g : Finset I → Bool)
    (J : Finset I) (law : LegalOn g J) (X : Finset I) (hx : X ⊆ J) :
    deletionOK g X := by
  let D := parents g X (!(g X))
  have s : Star g X D ∅ (g X) :=
    ⟨rfl, fun _ hi => (Finset.mem_filter.mp hi).1, by simp,
      fun _ hi => (Finset.mem_filter.mp hi).2, by simp⟩
  have h : 3 * D.card ≤ costCap (g X) := by
    simpa using law X D ∅ (g X) hx (by simp) s
  change D.card ≤ if g X then 3 else 2
  cases e : g X <;> simp [e, costCap] at h ⊢ <;> omega

/-- All completions of the same low-weight trace agree on their common face.
No compatibility data for higher-weight labels have to be supplied. -/
theorem forced_on_face {I : Type} [DecidableEq I] (seed g : Finset I → Bool)
    (J : Finset I) (low : ∀ X ⊆ J, X.card ≤ 5 → g X = seed X) (law : LegalOn g J) :
    ∀ X ⊆ J, decode seed X = g X := by
  have aux (n : ℕ) : ∀ X : Finset I, X.card = n → X ⊆ J → decode seed X = g X := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro X hn hX
      by_cases hx : X.card ≤ 5
      · exact (decode_small seed X hx).trans (low X hX hx).symm
      have same : parents (decode seed) X true = parents g X true := by
        unfold parents
        apply Finset.filter_congr
        intro i hi
        have lt : (X.erase i).card < n := by
          rw [Finset.card_erase_of_mem hi, ← hn]
          omega
        rw [ih _ lt (X.erase i) rfl (fun _ ht => hX (Finset.mem_of_mem_erase ht))]
      rw [decode_rule seed X hx, same]
      have ok := face_del g J law X hX
      have size : (parents g X false).card + (parents g X true).card = X.card :=
        split_count X (fun i => g (X.erase i))
      cases e : g X with
      | false =>
        have hb : (parents g X true).card ≤ 2 := by simpa [deletionOK, e] using ok
        simp [Nat.not_lt_of_ge hb]
      | true =>
        have hb : (parents g X false).card ≤ 3 := by simpa [deletionOK, e] using ok
        simp [show 2 < (parents g X true).card by omega]
  exact fun X hx => aux _ X rfl hx

set_option maxHeartbeats 1500000 in
private theorem parent_gap {I : Type} [DecidableEq I]
    (g : Finset I → Bool) (X : Finset I) (big : 12 < X.card)
    (ok : ∀ i ∈ X, deletionOK g (X.erase i)) :
    (parents g X true).card ≤ 2 ∨ (parents g X false).card ≤ 3 := by
  classical
  let Y := parents g X true
  let N := parents g X false
  let e (i j : I) := g ((X.erase i).erase j)
  have ymem {i : I} (hi : i ∈ Y) : i ∈ X ∧ g (X.erase i) = true :=
    Finset.mem_filter.mp hi
  have nmem {j : I} (hj : j ∈ N) : j ∈ X ∧ g (X.erase j) = false :=
    Finset.mem_filter.mp hj
  have distinct {i j : I} (hi : i ∈ Y) (hj : j ∈ N) : i ≠ j := by
    rintro rfl
    have h := (nmem hj).2
    simp [(ymem hi).2] at h
  have row (i : I) (hi : i ∈ Y) :
      (N.filter fun j => e i j = false).card ≤ 3 := by
    have sub : (N.filter fun j => e i j = false) ⊆ parents g (X.erase i) false := by
      intro j hj
      obtain ⟨hn, he⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨(distinct hi hn).symm, (nmem hn).1⟩, he⟩
    exact (Finset.card_le_card sub).trans
      (by simpa [deletionOK, (ymem hi).2] using ok i (ymem hi).1)
  have col (j : I) (hj : j ∈ N) :
      (Y.filter fun i => e i j = true).card ≤ 2 := by
    have sub : (Y.filter fun i => e i j = true) ⊆ parents g (X.erase j) true := by
      intro i hi
      obtain ⟨hy, he⟩ := Finset.mem_filter.mp hi
      have swap : (X.erase i).erase j = (X.erase j).erase i := by
        ext t
        simp [and_left_comm]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨distinct hy hj, (ymem hy).1⟩,
          by simpa only [e, swap] using he⟩
    exact (Finset.card_le_card sub).trans
      (by simpa [deletionOK, (nmem hj).2] using ok j (nmem hj).1)
  have cross : Y.card * N.card ≤ Y.card * 3 + N.card * 2 := by
    calc
      Y.card * N.card = ∑ i ∈ Y,
          ((N.filter fun j => e i j = false).card +
           (N.filter fun j => e i j = true).card) := by simp [split_count]
      _ = (∑ i ∈ Y, (N.filter fun j => e i j = false).card) +
          (∑ i ∈ Y, (N.filter fun j => e i j = true).card) :=
            Finset.sum_add_distrib
      _ = (∑ i ∈ Y, (N.filter fun j => e i j = false).card) +
          (∑ j ∈ N, (Y.filter fun i => e i j = true).card) := by
            congr 1
            simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
            exact Finset.sum_comm
      _ ≤ (∑ _i ∈ Y, 3) + (∑ _j ∈ N, 2) :=
            Nat.add_le_add (Finset.sum_le_sum row) (Finset.sum_le_sum col)
      _ = _ := by simp
  have size : N.card + Y.card = X.card := split_count X (fun i => g (X.erase i))
  change Y.card ≤ 2 ∨ N.card ≤ 3
  by_contra! h
  obtain ⟨u, hu⟩ : ∃ u, Y.card = 3 + u := ⟨Y.card - 3, by omega⟩
  obtain ⟨v, hv⟩ : ∃ v, N.card = 4 + v := ⟨N.card - 4, by omega⟩
  rw [hu, hv] at cross size
  nlinarith only [cross, size, big, Nat.zero_le (u*v)]

private theorem stays {I : Type} [DecidableEq I] (g : Finset I → Bool)
    {X : Finset I} {j : I} (hj : j ∈ X) (hn : j ∉ falls g X) :
    g (X.erase j) = g X := by
  by_contra h
  exact hn (Finset.mem_filter.mpr ⟨hj, h⟩)

set_option maxHeartbeats 2000000 in
private theorem mixed_from_faces {I : Type} [DecidableEq I] (g : Finset I → Bool)
    (budget : ∀ X, (falls g X).card ≤ delCap (g X))
    (near : ∀ (X D U : Finset I) (c : Bool), (X ∪ U).card ≤ 12 →
      Star g X D U c → 3 * D.card + 2 * U.card ≤ costCap c) :
    ∀ (X D U : Finset I) (c : Bool), Star g X D U c →
      3 * D.card + 2 * U.card ≤ costCap c := by
  classical
  suffices aux : ∀ n : ℕ, ∀ (Z D U : Finset I) (c : Bool), Z.card = n →
      Star g Z D U c → 3 * D.card + 2 * U.card ≤ costCap c from
    fun X D U c => aux _ X D U c rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Z D₀ U₀ c hn s₀
    by_contra! bad
    let D := falls g Z
    have hd : D.card ≤ delCap c := by simpa only [s₀.center] using budget Z
    have sub : D₀ ⊆ D := by
      intro i hi
      apply Finset.mem_filter.mpr
      refine ⟨s₀.down_mem hi, ?_⟩
      rw [s₀.down_val i hi, s₀.center]
      cases c <;> decide
    have hlim : 3 * D.card ≤ costCap c := by
      cases c <;> simp [delCap, costCap] at hd ⊢ <;> omega
    let p := (costCap c - 3 * D.card) / 2 + 1
    have hp : p ≤ U₀.card := by
      have := Finset.card_le_card sub
      dsimp only [p]
      omega
    obtain ⟨U, hU, hcount⟩ := Finset.exists_subset_card_eq hp
    have viol : costCap c < 3 * D.card + 2 * U.card := by
      rw [hcount]
      dsimp only [p]
      omega
    have opp {a b : Bool} (h : a ≠ b) : a = !b := by
      cases a <;> cases b <;> simp_all
    have s : Star g Z D U c :=
      ⟨s₀.center, fun _ hi => (Finset.mem_filter.mp hi).1,
        fun i hi => s₀.up_out i (hU hi),
        fun _ hi => (opp (Finset.mem_filter.mp hi).2).trans (congrArg Bool.not s₀.center),
        fun i hi => s₀.up_val i (hU hi)⟩
    by_cases close : (Z ∪ U).card ≤ 12
    · exact (not_lt_of_ge (near Z D U c close s)) viol
    let B := D.biUnion fun i => falls g (Z.erase i)
    let E := U.biUnion fun i => (falls g (insert i Z)).erase i
    have hb : B.card ≤ D.card * delCap (!c) := by
      calc
        B.card ≤ ∑ i ∈ D, (falls g (Z.erase i)).card := by apply Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ D, delCap (!c) := by
          apply Finset.sum_le_sum
          intro i hi
          simpa only [s.down_val i hi] using budget (Z.erase i)
        _ = _ := by simp
    have he : E.card ≤ U.card * (delCap (!c) - 1) := by
      calc
        E.card ≤ ∑ i ∈ U, ((falls g (insert i Z)).erase i).card := by
          apply Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ U, (delCap (!c) - 1) := by
          apply Finset.sum_le_sum
          intro i hi
          have hm : i ∈ falls g (insert i Z) := by
            apply Finset.mem_filter.mpr
            refine ⟨Finset.mem_insert_self _ _, ?_⟩
            rw [Finset.erase_insert (s.up_out i hi), s.center, s.up_val i hi]
            cases c <;> decide
          rw [Finset.card_erase_of_mem hm]
          exact Nat.sub_le_sub_right
            (by simpa only [s.up_val i hi] using budget (insert i Z)) 1
        _ = _ := by simp
    have width : D.card + D.card * delCap (!c) +
        U.card * (delCap (!c) - 1) + U.card ≤ 12 := by
      rw [hcount]
      dsimp only [p]
      cases c <;> simp [delCap, costCap] at hd ⊢ <;> omega
    obtain ⟨j, hj, hjfree⟩ : ∃ j ∈ Z, j ∉ (D ∪ B) ∪ E := by
      by_contra! hall
      have hsub : Z ⊆ (D ∪ B) ∪ E := hall
      have h₁ := Finset.card_le_card hsub
      have h₂ := Finset.card_union_le (D ∪ B) E
      have h₃ := Finset.card_union_le D B
      have h₄ := Finset.card_union_le Z U
      omega
    simp only [Finset.mem_union, not_or] at hjfree
    have hstay : g (Z.erase j) = g Z := stays g hj hjfree.1.1
    have dij {i : I} (hi : i ∈ D) : i ≠ j := by
      rintro rfl
      exact hjfree.1.1 hi
    have shifted : Star g (Z.erase j) D U c := by
      refine ⟨hstay.trans s.center,
        fun i hi => Finset.mem_erase.mpr ⟨dij hi, s.down_mem hi⟩,
        fun i hi hm => s.up_out i hi (Finset.mem_of_mem_erase hm), ?_, ?_⟩
      · intro i hi
        have hnf : j ∉ falls g (Z.erase i) :=
          fun hf => hjfree.1.2 (Finset.mem_biUnion.mpr ⟨i, hi, hf⟩)
        have hji : j ∈ Z.erase i := Finset.mem_erase.mpr ⟨(dij hi).symm, hj⟩
        have swap : (Z.erase j).erase i = (Z.erase i).erase j := by
          ext t
          simp [and_left_comm]
        rw [swap, stays g hji hnf, s.down_val i hi]
      · intro i hi
        have hji : j ≠ i := fun eq => s.up_out i hi (eq ▸ hj)
        have hnf : j ∉ falls g (insert i Z) :=
          fun hf => hjfree.2 (Finset.mem_biUnion.mpr
            ⟨i, hi, Finset.mem_erase.mpr ⟨hji, hf⟩⟩)
        have hmem : j ∈ insert i Z := Finset.mem_insert_of_mem hj
        have swap : insert i (Z.erase j) = (insert i Z).erase j := by
          ext t
          simp only [Finset.mem_insert, Finset.mem_erase]
          grind
        rw [swap, stays g hmem hnf, s.up_val i hi]
    have lt : (Z.erase j).card < n := by
      rw [Finset.card_erase_of_mem hj, ← hn]
      have hp' := Finset.card_pos.mpr ⟨j, hj⟩
      omega
    exact (not_lt_of_ge (ih _ lt (Z.erase j) D U c rfl shifted)) viol

/-- Exact search criterion for the weighted target `(L,q) = (3,3/2)`.
Only weights zero through five are free variables. It suffices that each
coordinate face on at most twelve coordinates admits its own completion
of those variables; the face completions need not be supplied consistently.
`decode` then constructs the global table and preserves every low-weight pin. -/
theorem twelve_coordinate_test {I : Type} [Fintype I] [DecidableEq I]
    (seed : Finset I → Bool) :
    LegalOn (decode seed) Finset.univ ↔
      ∀ J : Finset I, J.card ≤ 12 → ∃ h : Finset I → Bool,
        (∀ X ⊆ J, X.card ≤ 5 → h X = seed X) ∧ LegalOn h J := by
  classical
  constructor
  · intro law J _
    refine ⟨decode seed, fun X _ => decode_small seed X, ?_⟩
    intro X D U c _ _ s
    exact law X D U c (Finset.subset_univ _) (Finset.subset_univ _) s
  · intro search
    let g := decode seed
    have localLaw (J : Finset I) (hj : J.card ≤ 12) : LegalOn g J := by
      obtain ⟨h, low, law⟩ := search J hj
      have agree := forced_on_face seed h J low law
      intro X D U c hx hu s
      apply law X D U c hx hu
      refine ⟨(agree X hx).symm.trans s.center, s.down_mem, s.up_out, ?_, ?_⟩
      · intro i hi
        exact (agree _ (fun _ ht => hx (Finset.mem_of_mem_erase ht))).symm.trans (s.down_val i hi)
      · intro i hi
        have hsub : insert i X ⊆ J := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact hu hi
          · exact hx hz
        exact (agree _ hsub).symm.trans (s.up_val i hi)
    have allDel (n : ℕ) : ∀ X : Finset I, X.card = n → deletionOK g X := by
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro X hn
        by_cases hx : X.card ≤ 12
        · exact face_del g X (localLaw X hx) X (fun _ h => h)
        have gap := parent_gap g X (by omega) (by
          intro i hi
          have lt : (X.erase i).card < n := by
            rw [Finset.card_erase_of_mem hi, ← hn]
            omega
          exact ih _ lt _ rfl)
        have rule : g X = decide (2 < (parents g X true).card) := decode_rule seed X (by omega)
        unfold deletionOK
        rw [rule]
        by_cases ha : (parents g X true).card ≤ 2
        · simpa [Nat.not_lt_of_ge ha] using ha
        · simpa [lt_of_not_ge ha] using gap.resolve_left ha
    have budget (X : Finset I) : (falls g X).card ≤ delCap (g X) := by
      have eq : falls g X = parents g X (!(g X)) := by
        ext i
        simp only [falls, parents, Finset.mem_filter]
        cases g (X.erase i) <;> cases g X <;> simp
      rw [eq]
      exact allDel _ X rfl
    intro X D U c _ _ s
    apply mixed_from_faces g budget _ X D U c s
    intro Z A V b small st
    exact localLaw (Z ∪ V) small Z A V b
      (fun _ ht => Finset.mem_union_left _ ht) (fun _ ht => Finset.mem_union_right _ ht) st

end FaceSeed



end Problem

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

namespace BallSeed

def parents {I : Type} [DecidableEq I] (g : Finset I → Bool)
    (X : Finset I) (v : Bool) : Finset I :=
  X.filter fun i => g (X.erase i) = v

def deletionOK {I : Type} [DecidableEq I] (a b : ℕ)
    (g : Finset I → Bool) (X : Finset I) : Prop :=
  (parents g X (!(g X))).card ≤ if g X then b else a

private theorem split_count {I : Type} [DecidableEq I]
    (S : Finset I) (p : I → Bool) :
    (S.filter fun i => p i = false).card +
      (S.filter fun i => p i = true).card = S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    cases h : p i <;> simp [Finset.filter_insert, h, hi] <;> omega

set_option maxHeartbeats 1500000 in
private theorem parent_gap {I : Type} [DecidableEq I]
    (a b : ℕ) (g : Finset I → Bool) (X : Finset I)
    (big : a + b + a*b + 1 < X.card)
    (ok : ∀ i ∈ X, deletionOK a b g (X.erase i)) :
    (parents g X true).card ≤ a ∨ (parents g X false).card ≤ b := by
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
      (N.filter fun j => e i j = false).card ≤ b := by
    have sub : (N.filter fun j => e i j = false) ⊆ parents g (X.erase i) false := by
      intro j hj
      obtain ⟨hn, he⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨(distinct hi hn).symm, (nmem hn).1⟩, he⟩
    exact (Finset.card_le_card sub).trans
      (by simpa [deletionOK, (ymem hi).2] using ok i (ymem hi).1)
  have col (j : I) (hj : j ∈ N) :
      (Y.filter fun i => e i j = true).card ≤ a := by
    have sub : (Y.filter fun i => e i j = true) ⊆ parents g (X.erase j) true := by
      intro i hi
      obtain ⟨hy, he⟩ := Finset.mem_filter.mp hi
      have swap : (X.erase i).erase j = (X.erase j).erase i := by
        ext t
        simp [and_left_comm, and_comm, and_assoc]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨distinct hy hj, (ymem hy).1⟩,
          by simpa only [e, swap] using he⟩
    exact (Finset.card_le_card sub).trans
      (by simpa [deletionOK, (nmem hj).2] using ok j (nmem hj).1)
  have cross : Y.card * N.card ≤ Y.card * b + N.card * a := by
    calc
      Y.card * N.card = ∑ i ∈ Y,
          ((N.filter fun j => e i j = false).card +
           (N.filter fun j => e i j = true).card) := by
             simp [split_count, nsmul_eq_mul]
      _ = (∑ i ∈ Y, (N.filter fun j => e i j = false).card) +
          (∑ i ∈ Y, (N.filter fun j => e i j = true).card) :=
            Finset.sum_add_distrib
      _ = (∑ i ∈ Y, (N.filter fun j => e i j = false).card) +
          (∑ j ∈ N, (Y.filter fun i => e i j = true).card) := by
            congr 1
            simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
            exact Finset.sum_comm
      _ ≤ (∑ _i ∈ Y, b) + (∑ _j ∈ N, a) :=
            Nat.add_le_add (Finset.sum_le_sum row) (Finset.sum_le_sum col)
      _ = _ := by simp [nsmul_eq_mul]
  have size : N.card + Y.card = X.card :=
    split_count X (fun i => g (X.erase i))
  change Y.card ≤ a ∨ N.card ≤ b
  by_contra! h
  obtain ⟨u, hu⟩ : ∃ u, Y.card = a + 1 + u :=
    ⟨Y.card - (a+1), by omega⟩
  obtain ⟨v, hv⟩ : ∃ v, N.card = b + 1 + v :=
    ⟨N.card - (b+1), by omega⟩
  rw [hu, hv] at cross size
  nlinarith only [cross, size, big, Nat.zero_le (u*v)]

def fill {I : Type} [DecidableEq I] (a R : ℕ)
    (seed : Finset I → Bool) (k : ℕ) : Finset I → Bool :=
  Nat.rec seed (fun t g X =>
    if X.card ≤ R+t then g X else decide (a < (parents g X true).card)) k

/-- At the weighted search target `(L,q) = (3,3/2)`, take `a = 2`, `b = 3`:
a radius-12 seed respecting the deletion budgets always completes explicitly,
in any dimension, without a deletion-budget failure. This does not yet
certify the mixed addition/deletion stars of the completed table. -/
theorem deletion_seed_completion {I : Type} [Fintype I] [DecidableEq I]
    (a b R : ℕ) (seed : Finset I → Bool)
    (hR : a + b + a*b + 1 ≤ R)
    (hs : ∀ X, X.card ≤ R → deletionOK a b seed X) :
    (∀ X, X.card ≤ R → fill a R seed (Fintype.card I) X = seed X) ∧
    ∀ X, deletionOK a b (fill a R seed (Fintype.card I)) X := by
  have stages (k : ℕ) :
      (∀ X, X.card ≤ R → fill a R seed k X = seed X) ∧
      ∀ X, X.card ≤ R+k → deletionOK a b (fill a R seed k) X := by
    induction k with
    | zero => exact ⟨fun _ _ => rfl, hs⟩
    | succ k ih =>
      let g := fill a R seed k
      let g' := fill a R seed (k+1)
      have rule (X : Finset I) : g' X =
          if X.card ≤ R+k then g X else decide (a < (parents g X true).card) := rfl
      have old (X : Finset I) (hx : X.card ≤ R+k) : g' X = g X := by
        rw [rule, if_pos hx]
      refine ⟨fun X hx => (old X (by omega)).trans (ih.1 X hx), ?_⟩
      intro X hx
      change deletionOK a b g' X
      have small (i : I) (hi : i ∈ X) : (X.erase i).card ≤ R+k := by
        rw [Finset.card_erase_of_mem hi]
        omega
      have same (v : Bool) : parents g' X v = parents g X v := by
        unfold parents
        apply Finset.filter_congr
        intro i hi
        rw [old _ (small i hi)]
      unfold deletionOK
      rw [same]
      by_cases ho : X.card ≤ R+k
      · rw [old X ho]
        exact ih.2 X ho
      · have gap := parent_gap a b g X (by omega)
            (fun i hi => ih.2 _ (small i hi))
        rw [rule, if_neg ho]
        by_cases ha : (parents g X true).card ≤ a
        · simpa [Nat.not_lt_of_ge ha] using ha
        · simpa [lt_of_not_ge ha] using gap.resolve_left ha
  obtain ⟨agree, ok⟩ := stages (Fintype.card I)
  exact ⟨agree, fun X => ok X (by have := Finset.card_le_univ X; omega)⟩

end BallSeed



end Problem

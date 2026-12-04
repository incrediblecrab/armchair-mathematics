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

namespace NegativeEdgeScreen

variable {n : ℕ}

def up (g : Finset (Fin n) → Bool) (X : Finset (Fin n)) :=
  Finset.univ.filter fun i => i ∉ X ∧ g (insert i X) ≠ g X

def down (g : Finset (Fin n) → Bool) (X : Finset (Fin n)) :=
  X.filter fun i => g (X.erase i) ≠ g X

/-- A negative edge in direction `j` has a small negative edge in the same
direction below it. Its lower endpoint also contains a small accepting set. -/
theorem negative_edge_core (g : Finset (Fin n) → Bool) (r : ℕ)
    (hfalse : ∀ X, g X = false → (down g X).card ≤ 2)
    (hbad : ∀ X, g X = true → ∀ j, j ∉ X → g (insert j X) = false →
      (down g X).card ≤ r)
    (j : Fin n) (X : Finset (Fin n)) :
    j ∉ X → g X = true → g (insert j X) = false →
    ∃ Z ⊆ X, g Z = true ∧ g (insert j Z) = false ∧ Z.card ≤ r + 1 ∧
      ∃ T ⊆ Z, T.card ≤ r ∧ g T = true := by
  classical
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    intro hj hx hy
    by_cases step : ∃ a ∈ X, g (X.erase a) = true ∧
        g (insert j (X.erase a)) = false
    · obtain ⟨a, ha, ht, hf⟩ := step
      obtain ⟨Z, hZ, rest⟩ := ih (X.erase a) (Finset.erase_ssubset ha)
        (fun h => hj (Finset.mem_of_mem_erase h)) ht hf
      exact ⟨Z, hZ.trans (Finset.erase_subset _ _), rest⟩
    let E := X \ down g X
    have keep (a : Fin n) (ha : a ∈ E) : g (X.erase a) = true := by
      obtain ⟨haX, hnot⟩ := Finset.mem_sdiff.mp ha
      by_contra hn
      exact hnot (Finset.mem_filter.mpr ⟨haX, by simpa only [hx] using hn⟩)
    have sub : insert j E ⊆ down g (insert j X) := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,
          by simp [Finset.erase_insert hj, hx, hy]⟩
      · have haX := (Finset.mem_sdiff.mp ha).1
        have haj : a ≠ j := by rintro rfl; exact hj haX
        have he : (insert j X).erase a = insert j (X.erase a) := by
          ext v
          simp only [Finset.mem_erase, Finset.mem_insert]
          grind
        have lift : g (insert j (X.erase a)) = true := by
          cases hf : g (insert j (X.erase a)) with
          | false => exact (step ⟨a, haX, keep a ha, hf⟩).elim
          | true => rfl
        exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem haX, by simp [he, lift, hy]⟩
    have hjE : j ∉ E := fun h => hj (Finset.mem_sdiff.mp h).1
    have he1 : E.card + 1 ≤ (down g (insert j X)).card := by
      simpa [hjE] using Finset.card_le_card sub
    have he2 : E.card = X.card - (down g X).card :=
      Finset.card_sdiff_of_subset (show down g X ⊆ X from Finset.filter_subset _ _)
    have hd := hbad X hx j hj hy
    have hf := hfalse (insert j X) hy
    refine ⟨X, fun _ h => h, hx, hy, by omega, ?_⟩
    by_cases hc : X.card ≤ r
    · exact ⟨X, fun _ h => h, hc, hx⟩
    · obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < E.card by omega)
      have haX := (Finset.mem_sdiff.mp ha).1
      refine ⟨X.erase a, Finset.erase_subset _ _, ?_, keep a ha⟩
      rw [Finset.card_erase_of_mem haX]
      omega

private theorem disjoint_sub {X Y H : Finset (Fin n)} (hs : X ⊆ Y)
    (hd : Disjoint Y H) : Disjoint X H :=
  Finset.disjoint_left.mpr fun _ hi => Finset.disjoint_left.mp hd (hs hi)

/-- A transversal of the accepting sets of size at most `r` extends, at
cost at most `k`, to a transversal of *every* accepting set. -/
theorem extend_small_transversal (g : Finset (Fin n) → Bool) (r k : ℕ)
    (hzero : g ∅ = false)
    (hfalse : ∀ X, g X = false → (down g X).card ≤ 2)
    (hbad : ∀ X, g X = true → ∀ j, j ∉ X → g (insert j X) = false →
      (down g X).card ≤ r)
    (hup : ∀ X, g X = false → (up g X).card ≤ k)
    (H : Finset (Fin n))
    (small : ∀ T, T.card ≤ r → g T = true → ¬Disjoint T H) :
    ∃ K : Finset (Fin n), H ⊆ K ∧ K.card ≤ H.card + k ∧
      ∀ X, g X = true → ¬Disjoint X K := by
  classical
  have mono (S : Finset (Fin n)) :
      Disjoint S H → ∀ A ⊆ S, g A = true → g S = true := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      intro hd A hAS hA
      by_cases h : S ⊆ A
      · have e : A = S := Finset.ext fun _ => ⟨fun hi => hAS hi, fun hi => h hi⟩
        exact e ▸ hA
      obtain ⟨j, hjs, hja⟩ := Finset.not_subset.mp h
      have sub : A ⊆ S.erase j := by
        intro a ha
        exact Finset.mem_erase.mpr ⟨by rintro rfl; exact hja ha, hAS ha⟩
      have ht := ih (S.erase j) (Finset.erase_ssubset hjs)
        (disjoint_sub (Finset.erase_subset _ _) hd) A sub hA
      cases hs : g S with
      | true => rfl
      | false =>
        have hz : g (insert j (S.erase j)) = false := by
          simpa only [Finset.insert_erase hjs] using hs
        obtain ⟨Z, hZ, _, _, _, T, hT, hc, htrue⟩ :=
          negative_edge_core g r hfalse hbad j (S.erase j) (by simp) ht hz
        exact (small T hc htrue
          (disjoint_sub (hT.trans (hZ.trans (Finset.erase_subset _ _))) hd)).elim
  let pool := Finset.univ.filter fun M : Finset (Fin n) => Disjoint M H ∧ g M = false
  have hemp : (∅ : Finset (Fin n)) ∈ pool :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hzero]⟩
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image pool (fun S => S.card) ⟨_, hemp⟩
  obtain ⟨hdM, hfM⟩ := (Finset.mem_filter.mp hM).2
  refine ⟨H ∪ up g M, (fun _ hi => Finset.mem_union_left _ hi),
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left (hup M hfM) _), ?_⟩
  intro X hx hd
  have sub : X ⊆ M := by
    intro i hi
    by_contra hin
    have hiH : i ∉ H := fun h => Finset.disjoint_left.mp hd hi (Finset.mem_union_left _ h)
    have hiU : i ∉ up g M := fun h => Finset.disjoint_left.mp hd hi (Finset.mem_union_right _ h)
    have hz : g (insert i M) = false := by
      by_contra hn
      exact hiU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin, by simpa only [hfM] using hn⟩)
    have hid : Disjoint (insert i M) H := by
      apply Finset.disjoint_left.mpr
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hiH
      · exact Finset.disjoint_left.mp hdM ha
    have him : insert i M ∈ pool := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hid, hz⟩
    have hm := hmax (insert i M) him
    change (insert i M).card ≤ M.card at hm
    rw [Finset.card_insert_of_notMem hin] at hm
    omega
  have ht := mono M hdM X sub hx
  simp [hfM] at ht

def Budget (g : Finset (Fin n) → Bool) (q : ℝ) : Prop :=
  ∀ X, ((up g X).card : ℝ) + q * ((down g X).card : ℝ) ≤
    if g X = true then 3 * q else 3

/-- At budget three, for every `q > 1` (including the two-deletion
threshold `q = 3/2`), mass greater than nine forces an accepting singleton
or pair outside *every* six coordinates. In particular four disjoint
small blocks can be chosen greedily. -/
theorem small_block_outside_of_mass (g : Finset (Fin n) → Bool) (q : ℝ)
    (hq : 1 < q) (hb : Budget g q) (hzero : g ∅ = false)
    (w : Finset (Fin n) → ℝ) (hw : ∀ X, 0 ≤ w X)
    (hz : ∀ X, g X = false → w X = 0)
    (load : ∀ i : Fin n, (∑ X : Finset (Fin n), if i ∈ X then w X else 0) ≤ 1)
    (H : Finset (Fin n)) (mass : (H.card : ℝ) + 3 < ∑ X, w X) :
    ∃ T : Finset (Fin n), T.card ≤ 2 ∧ g T = true ∧ Disjoint T H := by
  classical
  have hq0 : 0 ≤ q := by linarith
  have three (X : Finset (Fin n)) (hc : 3 ≤ (down g X).card) :
      3 * q ≤ q * ((down g X).card : ℝ) := by
    have hr : (3 : ℝ) ≤ (down g X).card := by exact_mod_cast hc
    simpa only [mul_comm q (3 : ℝ)] using mul_le_mul_of_nonneg_left hr hq0
  have reject (X : Finset (Fin n)) (hx : g X = false) :
      ((up g X).card : ℝ) + q * ((down g X).card : ℝ) ≤ 3 := by
    simpa [hx] using hb X
  have hd (X : Finset (Fin n)) (hx : g X = false) : (down g X).card ≤ 2 := by
    by_contra! h
    have ha : (0 : ℝ) ≤ (up g X).card := by positivity
    linarith [reject X hx, three X (by omega)]
  have hu (X : Finset (Fin n)) (hx : g X = false) : (up g X).card ≤ 3 := by
    have hn : 0 ≤ q * ((down g X).card : ℝ) := mul_nonneg hq0 (by positivity)
    have hc : ((up g X).card : ℝ) ≤ 3 := by linarith [reject X hx]
    exact_mod_cast hc
  have ha (X : Finset (Fin n)) (hx : g X = true) (j : Fin n) (hj : j ∉ X)
      (hf : g (insert j X) = false) : (down g X).card ≤ 2 := by
    have hm : j ∈ up g X := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, by simp [hf, hx]⟩
    have hp : (0 : ℝ) < (up g X).card := by
      exact_mod_cast (Finset.card_pos.mpr ⟨j, hm⟩ : 0 < (up g X).card)
    have b : ((up g X).card : ℝ) + q * ((down g X).card : ℝ) ≤ 3 * q := by
      simpa [hx] using hb X
    by_contra! h
    linarith [three X (by omega)]
  by_contra hn
  obtain ⟨K, _, hc, hit⟩ := extend_small_transversal g 2 3 hzero hd ha hu H
    (fun T ht hg hdis => hn ⟨T, ht, hg, hdis⟩)
  have bound : (∑ X, w X) ≤ (K.card : ℝ) := calc
    _ ≤ ∑ X : Finset (Fin n), ∑ i ∈ K, (if i ∈ X then w X else 0) := by
      apply Finset.sum_le_sum
      intro X _
      cases he : g X with
      | false => simp [hz X he]
      | true =>
        obtain ⟨i, hi, hiX⟩ : ∃ i ∈ K, i ∈ X := by
          by_contra h
          exact hit X he (Finset.disjoint_left.mpr fun i hX hK => h ⟨i, hK, hX⟩)
        have non (j : Fin n) (_ : j ∈ K) : 0 ≤ (if j ∈ X then w X else 0) := by
          split_ifs
          · exact hw X
          · exact le_rfl
        simpa [hiX] using Finset.single_le_sum non hi
    _ = ∑ i ∈ K, ∑ X : Finset (Fin n), (if i ∈ X then w X else 0) := Finset.sum_comm
    _ ≤ ∑ _i ∈ K, (1 : ℝ) := Finset.sum_le_sum fun i _ => load i
    _ = _ := by simp
  have hkr : (K.card : ℝ) ≤ (H.card : ℝ) + 3 := by exact_mod_cast hc
  exact (not_lt_of_ge (bound.trans hkr)) mass

end NegativeEdgeScreen



end Problem

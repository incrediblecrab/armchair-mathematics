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

namespace ThreeHalvesSearch

def adds {n : ℕ} (g : Finset (Fin n) → Bool) (X : Finset (Fin n)) :=
  Finset.univ.filter fun i => i ∉ X ∧ g (insert i X) ≠ g X

def dels {n : ℕ} (g : Finset (Fin n) → Bool) (X : Finset (Fin n)) :=
  X.filter fun i => g (X.erase i) ≠ g X

/-- The weighted sensitivity budget `(L,q) = (3,3/2)`, scaled by two. -/
def Budget {n : ℕ} (g : Finset (Fin n) → Bool) : Prop :=
  ∀ X, 2 * (adds g X).card + 3 * (dels g X).card ≤
    if g X = true then 9 else 6

def outside {n : ℕ} (A : Finset (Fin n)) : Finset (Fin n) := Finset.univ \ A

def swaps {n : ℕ} (g : Finset (Fin n) → Bool) (A : Finset (Fin n)) (a : Fin n) :=
  (outside A).filter fun i => g (insert i (A.erase a)) = true

private theorem card_count {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ x ∈ s, (if p x then 1 else 0 : ℕ) := by
  calc
    _ = ∑ _x ∈ s.filter p, (1 : ℕ) := by simp
    _ = _ := by rw [Finset.sum_filter]

/-- Covering the rejecting double extensions suffices when all single extensions accept. -/
theorem double_extension_certificate {n : ℕ} (g : Finset (Fin n) → Bool)
    (hb : Budget g) (A K : Finset (Fin n)) (hA : g A = true)
    (hone : ∀ i, i ∉ A → g (insert i A) = true)
    (hpair : ∀ i j, i ∉ A → j ∉ A → i ≠ j →
      g (insert j (insert i A)) = false → i ∈ K ∨ j ∈ K) :
    ∀ X, A ⊆ X → Disjoint X K → g X = true := by
  classical
  intro X
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    intro hAX hd
    by_contra hx
    have hz : g X = false := by cases he : g X <;> simp_all
    have hsub : X \ A ⊆ dels g X := by
      intro i hi
      obtain ⟨hiX, hiA⟩ := Finset.mem_sdiff.mp hi
      have hAX' : A ⊆ X.erase i := by
        intro a ha
        exact Finset.mem_erase.mpr ⟨by rintro rfl; exact hiA ha, hAX ha⟩
      have hd' : Disjoint (X.erase i) K := by
        apply Finset.disjoint_left.mpr
        intro a ha hk
        exact (Finset.disjoint_left.mp hd) (Finset.mem_of_mem_erase ha) hk
      have he := ih (X.erase i) (Finset.erase_ssubset hiX) hAX' hd'
      exact Finset.mem_filter.mpr ⟨hiX, by simp [he, hz]⟩
    have hcard := Finset.card_le_card hsub
    have hbudget : 2 * (adds g X).card + 3 * (dels g X).card ≤ 6 := by
      simpa [hz] using hb X
    have hu : (X \ A) ∪ A = X := by
      ext v
      simp only [Finset.mem_union, Finset.mem_sdiff]
      by_cases hv : v ∈ A
      · simp [hv, hAX hv]
      · simp [hv]
    have hc : (X \ A).card = 0 ∨ (X \ A).card = 1 ∨ (X \ A).card = 2 := by omega
    rcases hc with hc | hc | hc
    · have he : A = X := by simpa [Finset.card_eq_zero.mp hc] using hu
      exact hx (he ▸ hA)
    · obtain ⟨i, ei⟩ := Finset.card_eq_one.mp hc
      have hi : i ∈ X \ A := by simp [ei]
      have he : insert i A = X := by simpa [ei] using hu
      exact hx (he ▸ hone i (Finset.mem_sdiff.mp hi).2)
    · obtain ⟨i, j, hij, eij⟩ := Finset.card_eq_two.mp hc
      have hi : i ∈ X \ A := by simp [eij]
      have hj : j ∈ X \ A := by simp [eij]
      have he : insert j (insert i A) = X := by
        calc
          _ = (X \ A) ∪ A := by ext v; simp [eij, or_assoc, or_comm, or_left_comm]
          _ = X := hu
      obtain h | h := hpair i j (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).2
        hij (by simpa only [he] using hz)
      · exact (Finset.disjoint_left.mp hd) (Finset.mem_sdiff.mp hi).1 h
      · exact (Finset.disjoint_left.mp hd) (Finset.mem_sdiff.mp hj).1 h

theorem swap_budget {n : ℕ} (g : Finset (Fin n) → Bool) (hb : Budget g)
    (A : Finset (Fin n)) (hA : g A = true) (a : Fin n) (ha : a ∈ A)
    (hp : g (A.erase a) = false) : (swaps g A a).card ≤ 2 := by
  classical
  have hs : insert a (swaps g A a) ⊆ adds g (A.erase a) := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp,
        by simp [Finset.insert_erase ha, hA, hp]⟩
    · obtain ⟨hi', hg⟩ := Finset.mem_filter.mp hi
      have hiA : i ∉ A := by simpa [outside] using hi'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun h => hiA (Finset.mem_of_mem_erase h), by simp [hg, hp]⟩
  have hn : a ∉ swaps g A a := by simp [swaps, outside, ha]
  have hc : (swaps g A a).card + 1 ≤ (adds g (A.erase a)).card := by
    simpa [hn] using Finset.card_le_card hs
  have hb' : 2 * (adds g (A.erase a)).card + 3 * (dels g (A.erase a)).card ≤ 6 := by
    simpa [hp] using hb (A.erase a)
  omega

/-- At the two-deletion threshold, any accepting triple with rejecting predecessors
has an accepting certificate using at most three negative coordinates. Each negative
coordinate costs two accepting single-coordinate replacements of the triple. -/
theorem triple_swap_certificate {n : ℕ} (g : Finset (Fin n) → Bool) (hb : Budget g)
    (A : Finset (Fin n)) (hsize : A.card = 3) (hA : g A = true)
    (hpred : ∀ a ∈ A, g (A.erase a) = false) :
    ∃ K : Finset (Fin n), Disjoint A K ∧ K.card ≤ 3 ∧
      2 * K.card ≤ ∑ a ∈ A, (swaps g A a).card ∧
      ∀ X, A ⊆ X → Disjoint X K → g X = true := by
  classical
  have hd : A ⊆ dels g A := by
    intro a ha
    exact Finset.mem_filter.mpr ⟨ha, by simp [hpred a ha, hA]⟩
  have hdcard := Finset.card_le_card hd
  have hbA : 2 * (adds g A).card + 3 * (dels g A).card ≤ 9 := by
    simpa [hA] using hb A
  have hone (i : Fin n) (hi : i ∉ A) : g (insert i A) = true := by
    by_contra hn
    have hm : i ∈ adds g A := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hi, by simpa [hA] using hn⟩
    have hc := Finset.card_pos.mpr ⟨i, hm⟩
    omega
  let N (i : Fin n) := adds g (insert i A)
  let lo (i : Fin n) : Prop := ∃ j ∈ N i, i < j
  let up (i : Fin n) : Prop := ∃ j ∈ N i, j < i
  let L := (outside A).filter lo
  let R := (outside A).filter up
  -- A vertex used by both ordered covers has two distinct rejecting neighbors.
  -- This requires at least two deletions of the original triple to stop being sensitive.
  have localCharge (i : Fin n) (hi : i ∈ outside A) :
      (if lo i then 1 else 0 : ℕ) + (if up i then 1 else 0) ≤
        ∑ a ∈ A, (if g (insert i (A.erase a)) = true then 1 else 0 : ℕ) := by
    have hiA : i ∉ A := by simpa [outside] using hi
    let T := A.filter fun a => g (insert i (A.erase a)) = true
    have hT : T ⊆ A := Finset.filter_subset _ _
    have hs : A \ T ⊆ dels g (insert i A) := by
      intro a ha
      obtain ⟨haA, han⟩ := Finset.mem_sdiff.mp ha
      have hai : a ≠ i := by rintro rfl; exact hiA haA
      have he : (insert i A).erase a = insert i (A.erase a) := by
        ext v
        simp only [Finset.mem_erase, Finset.mem_insert]
        grind
      refine Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem haA, ?_⟩
      rw [he, hone i hiA]
      exact fun h => han (Finset.mem_filter.mpr ⟨haA, h⟩)
    have hc := Finset.card_le_card hs
    rw [Finset.card_sdiff_of_subset hT, hsize] at hc
    have hb' : 2 * (N i).card + 3 * (dels g (insert i A)).card ≤ 9 := by
      simpa [N, hone i hiA] using hb (insert i A)
    have hdeg : (if lo i then 1 else 0 : ℕ) + (if up i then 1 else 0) ≤
        (N i).card := by
      by_cases hl : lo i <;> by_cases hr : up i
      · obtain ⟨j, hj, hij⟩ := hl
        obtain ⟨k, hk, hki⟩ := hr
        have hne : j ≠ k := ne_of_gt (lt_trans hki hij)
        have htwo : 1 < (N i).card := Finset.one_lt_card.mpr ⟨j, hj, k, hk, hne⟩
        have hl' : lo i := ⟨j, hj, hij⟩
        have hr' : up i := ⟨k, hk, hki⟩
        simp [hl', hr']; omega
      · obtain ⟨j, hj, hij⟩ := hl
        have hl' : lo i := ⟨j, hj, hij⟩
        have hp : 0 < (N i).card := Finset.card_pos.mpr ⟨j, hj⟩
        simpa [hl', hr] using hp
      · obtain ⟨j, hj, hji⟩ := hr
        have hr' : up i := ⟨j, hj, hji⟩
        have hp : 0 < (N i).card := Finset.card_pos.mpr ⟨j, hj⟩
        simpa [hl, hr'] using hp
      · simp [hl, hr]
    have ht : (if lo i then 1 else 0 : ℕ) + (if up i then 1 else 0) ≤ 2 := by
      split_ifs <;> decide
    have hcharge : (if lo i then 1 else 0 : ℕ) + (if up i then 1 else 0) ≤ T.card := by
      omega
    simpa only [T, card_count] using hcharge
  have total : L.card + R.card ≤ ∑ a ∈ A, (swaps g A a).card := calc
    _ = ∑ i ∈ outside A, ((if lo i then 1 else 0 : ℕ) + (if up i then 1 else 0)) := by
      simp only [L, R, card_count, Finset.sum_add_distrib]
    _ ≤ ∑ i ∈ outside A, ∑ a ∈ A,
        (if g (insert i (A.erase a)) = true then 1 else 0 : ℕ) :=
      Finset.sum_le_sum localCharge
    _ = ∑ a ∈ A, ∑ i ∈ outside A,
        (if g (insert i (A.erase a)) = true then 1 else 0 : ℕ) := Finset.sum_comm
    _ = _ := by simp only [swaps, card_count]
  have six : ∑ a ∈ A, (swaps g A a).card ≤ 6 := calc
    _ ≤ ∑ _a ∈ A, (2 : ℕ) := Finset.sum_le_sum fun a ha =>
      swap_budget g hb A hA a ha (hpred a ha)
    _ = 6 := by simp [hsize]
  have both (i j : Fin n) (hia : i ∉ A) (hja : j ∉ A) (hij : i ≠ j)
      (hz : g (insert j (insert i A)) = false) :
      (i ∈ L ∨ j ∈ L) ∧ (i ∈ R ∨ j ∈ R) := by
    have hz' : g (insert i (insert j A)) = false := by
      simpa only [Finset.insert_comm j i A] using hz
    have hjN : j ∈ N i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simp [Ne.symm hij, hja], by simp [hz, hone i hia]⟩
    have hiN : i ∈ N j := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simp [hij, hia], by simp [hz', hone j hja]⟩
    have hiV : i ∈ outside A := by simpa [outside] using hia
    have hjV : j ∈ outside A := by simpa [outside] using hja
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨Or.inl (Finset.mem_filter.mpr ⟨hiV, j, hjN, h⟩),
        Or.inr (Finset.mem_filter.mpr ⟨hjV, i, hiN, h⟩)⟩
    · exact ⟨Or.inr (Finset.mem_filter.mpr ⟨hjV, i, hiN, h⟩),
        Or.inl (Finset.mem_filter.mpr ⟨hiV, j, hjN, h⟩)⟩
  obtain ⟨K, hKV, hcost, hpair⟩ :
      ∃ K : Finset (Fin n), K ⊆ outside A ∧
        2 * K.card ≤ ∑ a ∈ A, (swaps g A a).card ∧
        ∀ i j, i ∉ A → j ∉ A → i ≠ j → g (insert j (insert i A)) = false →
          i ∈ K ∨ j ∈ K := by
    by_cases h : L.card ≤ R.card
    · exact ⟨L, Finset.filter_subset _ _, by omega,
        fun i j hi hj hn hz => (both i j hi hj hn hz).1⟩
    · exact ⟨R, Finset.filter_subset _ _, by omega,
        fun i j hi hj hn hz => (both i j hi hj hn hz).2⟩
  refine ⟨K, Finset.disjoint_left.mpr ?_, by omega, hcost,
    double_extension_certificate g hb A K hA hone hpair⟩
  intro i hi hk
  have hn : i ∉ A := by simpa [outside] using hKV hk
  exact hn hi

end ThreeHalvesSearch



end Problem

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

set_option maxHeartbeats 2000000 in
/-- On a face with accepting base and accepting single additions, the
minimal rejecting pairs determine the entire face unless there is a
four-coordinate return. It suffices to check returns on three-edge stars:
their center belongs to every rejecting pair on the four coordinates. -/
theorem forbidden_pairs_star_test {I : Type} [Fintype I] [DecidableEq I]
    (g : Finset I → Bool)
    (budget : ∀ X : Finset I,
      2 * ((Finset.univ \ X).filter (fun k => g (insert k X) ≠ g X)).card +
      3 * (X.filter (fun k => g (X.erase k) ≠ g X)).card ≤
        (if g X then 9 else 6))
    (A T : Finset I) (hAT : Disjoint A T) (E : Finset (Finset I))
    (pairs : ∀ B ∈ E, B.card = 2)
    (small : ∀ S ⊆ T, S.card ≤ 2 →
      (g (A ∪ S) = false ↔ ∃ B ∈ E, B ⊆ S))
    (stars : ∀ S ⊆ T, S.card = 4 →
      3 ≤ (E.filter fun B => B ⊆ S).card →
      (∃ c ∈ S, ∀ B ∈ E, B ⊆ S → c ∈ B) → g (A ∪ S) = false) :
    ∀ S ⊆ T, g (A ∪ S) = false ↔ ∃ B ∈ E, B ⊆ S := by
  classical
  let up (Y : Finset I) := (Finset.univ \ Y).filter (fun k => g (insert k Y) ≠ g Y)
  let down (Y : Finset I) := Y.filter (fun k => g (Y.erase k) ≠ g Y)
  have cap (Y : Finset I) :
      2 * (up Y).card + 3 * (down Y).card ≤ (if g Y then 9 else 6) := budget Y
  have trim (R : Finset I) (hR : R ⊆ T) (k : I) (hk : k ∈ R) :
      (A ∪ R).erase k = A ∪ R.erase k := by
    have hn : k ∉ A := fun ha => Finset.disjoint_left.mp hAT ha (hR hk)
    ext z
    simp only [Finset.mem_union, Finset.mem_erase]
    grind
  have keep {B R : Finset I} {k : I} (h : B ⊆ R) (hn : k ∉ B) :
      B ⊆ R.erase k := by
    intro z hz
    refine Finset.mem_erase.mpr ⟨?_, h hz⟩
    rintro rfl
    exact hn hz
  have outside {R B : Finset I} (h : ¬ R ⊆ B) : ∃ k ∈ R, k ∉ B := by
    by_contra he
    apply h
    intro k hk
    by_contra hn
    exact he ⟨k, hk, hn⟩
  suffices H : ∀ m : ℕ, ∀ S ⊆ T, S.card = m →
      (g (A ∪ S) = false ↔ ∃ B ∈ E, B ⊆ S) from fun S hS => H _ S hS rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro S hS hm
    by_cases tiny : S.card ≤ 2
    · exact small S hS tiny
    have recurs (R : Finset I) (hR : R ⊆ S) (hlt : R.card < S.card) :
        g (A ∪ R) = false ↔ ∃ B ∈ E, B ⊆ R :=
      ih R.card (by omega) R (hR.trans hS) rfl
    have shorter (k : I) (hk : k ∈ S) : (S.erase k).card < S.card := by
      rw [Finset.card_erase_of_mem hk]
      omega
    constructor
    · intro hz
      by_contra hn
      have sub : S ⊆ down (A ∪ S) := by
        intro k hk
        have hd := Finset.erase_subset k S
        refine Finset.mem_filter.mpr ⟨Finset.mem_union_right A hk, ?_⟩
        rw [trim S hS k hk, hz]
        intro he
        obtain ⟨B, hB, hBR⟩ := (recurs _ hd (shorter k hk)).mp he
        exact hn ⟨B, hB, hBR.trans hd⟩
      have hc := Finset.card_le_card sub
      have hb := cap (A ∪ S)
      simp only [hz, Bool.false_eq_true, ite_false] at hb
      omega
    · rintro ⟨B, hB, hBS⟩
      cases he : g (A ∪ S) with
      | false => rfl
      | true =>
        exfalso
        have hb := cap (A ∪ S)
        simp only [he, ite_true] at hb
        have sensitive (k : I) (hk : k ∈ S) (D : Finset I) (hD : D ∈ E)
            (hDS : D ⊆ S) (hn : k ∉ D) : k ∈ down (A ∪ S) := by
          have hz := (recurs _ (Finset.erase_subset k S) (shorter k hk)).mpr
            ⟨D, hD, keep hDS hn⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_union_right A hk,
            by rw [trim S hS k hk, hz, he]; decide⟩
        -- A predecessor with exactly one forbidden pair cannot return:
        -- deleting either member accepts, exhausting its rejecting budget.
        have unique_impossible (k : I) (hk : k ∈ S) (hkeep : B ⊆ S.erase k)
            (uniq : ∀ D ∈ E, D ⊆ S.erase k → D = B) : False := by
          let R := S.erase k
          have hRS : R ⊆ S := Finset.erase_subset k S
          have hlt : R.card < S.card := shorter k hk
          have hz := (recurs R hRS hlt).mpr ⟨B, hB, hkeep⟩
          have sub : B ⊆ down (A ∪ R) := by
            intro a ha
            have haR : a ∈ R := hkeep ha
            have hd := Finset.erase_subset a R
            refine Finset.mem_filter.mpr ⟨Finset.mem_union_right A haR, ?_⟩
            rw [trim R (hRS.trans hS) a haR, hz]
            intro hfalse
            obtain ⟨D, hD, hDR⟩ := (recurs _ (hd.trans hRS)
              (lt_of_le_of_lt (Finset.card_le_card hd) hlt)).mp hfalse
            have eqD := uniq D hD (hDR.trans hd)
            have haD : a ∈ D := eqD.symm ▸ ha
            exact (Finset.mem_erase.mp (hDR haD)).1 rfl
          have hka : k ∉ A := fun ha => Finset.disjoint_left.mp hAT ha (hS hk)
          have nk : k ∉ A ∪ R := by simp [R, hka]
          have ins : insert k (A ∪ R) = A ∪ S := by
            ext z
            simp only [R, Finset.mem_insert, Finset.mem_union, Finset.mem_erase]
            grind
          have hkup : k ∈ up (A ∪ R) :=
            Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, nk⟩,
              by rw [ins, he, hz]; decide⟩
          have hp : 0 < (up (A ∪ R)).card := Finset.card_pos.mpr ⟨k, hkup⟩
          have hc := Finset.card_le_card sub
          have hsB := pairs B hB
          have hr := cap (A ∪ R)
          simp only [hz, Bool.false_eq_true, ite_false] at hr
          omega
        have hsB := pairs B hB
        obtain ⟨j, hj, hjB⟩ := outside (R := S) (B := B) (by
          intro h
          have := Finset.card_le_card h
          omega)
        by_cases three : S.card ≤ 3
        · have hsR : (S.erase j).card = 2 := by rw [Finset.card_erase_of_mem hj]; omega
          have hBR := keep hBS hjB
          have eqB : B = S.erase j := Finset.eq_of_subset_of_card_le hBR (by omega)
          apply unique_impossible j hj hBR
          intro D hD hDR
          have hsz := pairs D hD
          exact (Finset.eq_of_subset_of_card_le hDR (by omega)).trans eqB.symm
        obtain ⟨c, hcS, hcd⟩ := outside (R := S) (B := down (A ∪ S)) (by
          intro h
          have := Finset.card_le_card h
          omega)
        have center (D : Finset I) (hD : D ∈ E) (hDS : D ⊆ S) : c ∈ D := by
          by_contra hn
          exact hcd (sensitive c hcS D hD hDS hn)
        by_cases another : ∃ C ∈ E, C ⊆ S ∧ C ≠ B
        · obtain ⟨C, hC, hCS, hCB⟩ := another
          have hsC := pairs C hC
          have hcB := center B hB hBS
          have hcC := center C hC hCS
          have sub : S.erase c ⊆ down (A ∪ S) := by
            intro k hk
            obtain ⟨hne, hkS⟩ := Finset.mem_erase.mp hk
            by_cases hkb : k ∈ B
            · apply sensitive k hkS C hC hCS
              intro hkc
              have both (D : Finset I) (hkd : k ∈ D) (hcd' : c ∈ D)
                  (hsd : D.card = 2) : ({k,c} : Finset I) = D := by
                apply Finset.eq_of_subset_of_card_le
                · intro z hz
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl <;> assumption
                · simp [hsd, hne]
              exact hCB ((both C hkc hcC hsC).symm.trans (both B hkb hcB hsB))
            · exact sensitive k hkS B hB hBS hkb
          have hc := Finset.card_le_card sub
          rw [Finset.card_erase_of_mem hcS] at hc
          have four : S.card = 4 := by omega
          let F := E.filter fun D => D ⊆ S
          by_cases big : 3 ≤ F.card
          · have hz := stars S hS four big ⟨c, hcS, center⟩
            simp [he] at hz
          · obtain ⟨a, haC, hanB⟩ := outside (R := C) (B := B) (by
              intro h
              exact hCB (Finset.eq_of_subset_of_card_le h (by omega)))
            apply unique_impossible a (hCS haC) (keep hBS hanB)
            intro D hD hDR
            have hDC : D ≠ C := by
              rintro rfl
              exact (Finset.mem_erase.mp (hDR haC)).1 rfl
            by_contra hDB
            have hDF : D ∈ F := Finset.mem_filter.mpr
              ⟨hD, hDR.trans (Finset.erase_subset _ _)⟩
            have hBF : B ∈ F := Finset.mem_filter.mpr ⟨hB, hBS⟩
            have hCF : C ∈ F := Finset.mem_filter.mpr ⟨hC, hCS⟩
            have hsub : ({D,C,B} : Finset (Finset I)) ⊆ F := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl <;> assumption
            have hcard := Finset.card_le_card hsub
            have hthree : ({D,C,B} : Finset (Finset I)).card = 3 := by
              simp [hDC, hDB, hCB]
            omega
        · apply unique_impossible j hj (keep hBS hjB)
          intro D hD hDR
          by_contra hn
          exact another ⟨D, hD, hDR.trans (Finset.erase_subset j S), hn⟩



end Problem

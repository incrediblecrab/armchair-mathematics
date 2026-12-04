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

namespace PivotPeel

open scoped Classical BigOperators

variable {I J : Type} [Fintype I] [Fintype J]

noncomputable def edge (f : (I → Bool) → Bool) (x : I → Bool) (i : I) : Bool :=
  decide (f (flip x {i}) ≠ f x)

noncomputable def star (f : (I → Bool) → Bool) (x : I → Bool) (F : Finset I) :
    Finset I :=
  F.filter fun i => edge f x i = true

noncomputable def contained (B : J → Finset I) (F : Finset I) : Finset J :=
  Finset.univ.filter fun j => B j ⊆ F

/-- All first differences are constant on the indicated coordinate face. -/
def AffineOn (g : (I → Bool) → Bool) (x : I → Bool) (H : Finset I) : Prop :=
  ∀ A ⊆ H, ∀ i ∈ H,
    (g (flip (flip x A) {i}) = g (flip x A)) ↔ (g (flip x {i}) = g x)

private theorem emp (x : I → Bool) : flip x (∅ : Finset I) = x := by
  funext k
  simp [flip]

private theorem undo (x : I → Bool) (A : Finset I) : flip (flip x A) A = x := by
  classical
  funext k
  by_cases h : k ∈ A <;> simp [flip, h]

private theorem swap (x : I → Bool) (A B : Finset I) :
    flip (flip x A) B = flip (flip x B) A := by
  classical
  funext k
  by_cases h : k ∈ A <;> by_cases q : k ∈ B <;> simp [flip, h, q]

private theorem add_bit (x : I → Bool) {A : Finset I} {p : I} (hp : p ∉ A) :
    flip x (insert p A) = flip (flip x A) {p} := by
  classical
  funext i
  by_cases e : i = p
  · subst i
    simp [flip, hp]
  · simp [flip, e]

private theorem back (f : (I → Bool) → Bool) (x : I → Bool) (p : I) :
    edge f (flip x {p}) p = edge f x p := by
  unfold edge
  rw [undo]
  by_cases h : f x = f (flip x {p})
  · simp [h]
  · simp [h, Ne.symm h]

private theorem square (f : (I → Bool) → Bool) (x : I → Bool) (p i : I) :
    (edge f (flip x {i}) p = edge f x p) ↔
    (edge f (flip x {p}) i = edge f x i) := by
  unfold edge
  rw [swap x ({i} : Finset I) {p}]
  cases f x <;> cases f (flip x {i}) <;> cases f (flip x {p}) <;>
    cases f (flip (flip x {p}) {i}) <;> decide

private theorem insSub {E F : Finset I} {p : I} (hp : p ∈ F) (h : E ⊆ F) :
    insert p E ⊆ F := by
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl | hi
  · exact hp
  · exact h hi

private theorem addOne (w : I → ℕ) {E F : Finset I} {p : I}
    (sub : E ⊆ F) (hp : p ∈ F) (out : p ∉ E) :
    w p + (∑ i ∈ E, w i) ≤ ∑ i ∈ F, w i := by
  classical
  simpa [out] using
    (Finset.sum_le_sum_of_subset_of_nonneg (f := w) (insSub hp sub)
      (fun _ _ _ => Nat.zero_le _))

private theorem addTwo (w : I → ℕ) {E F : Finset I} {p i : I}
    (sub : E ⊆ F) (hp : p ∈ F) (hi : i ∈ F) (hne : p ≠ i)
    (outp : p ∉ E) (outi : i ∉ E) :
    w p + (w i + ∑ k ∈ E, w k) ≤ ∑ k ∈ F, w k := by
  classical
  simpa [outi] using addOne w (insSub hi sub) hp
    (show p ∉ insert i E by simp [hne, outp])

private theorem discard (B : J → Finset I) (w : I → ℕ)
    (load : ∀ i, (Finset.univ.filter fun j : J => i ∈ B j).card ≤ w i ^ 2)
    (F R K : Finset I) (cover : ∀ i ∈ F, i ∉ R → i ∈ K) :
    (contained B F).card ≤ (contained B R).card + ∑ i ∈ K, w i ^ 2 := by
  classical
  let N := fun i : I => Finset.univ.filter fun j : J => i ∈ B j
  have sub : contained B F ⊆ contained B R ∪ K.biUnion N := by
    intro j hj
    have jf : B j ⊆ F := (Finset.mem_filter.mp hj).2
    apply Finset.mem_union.mpr
    by_cases jr : B j ⊆ R
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, jr⟩)
    · right
      by_contra hn
      apply jr
      intro i hij
      by_contra hout
      exact hn (Finset.mem_biUnion.mpr ⟨i, cover i (jf hij) hout,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩)
  have hc : (K.biUnion N).card ≤ ∑ i ∈ K, (N i).card := by
    apply Finset.card_biUnion_le
  exact (Finset.card_le_card sub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left
      (hc.trans (Finset.sum_le_sum fun i _ => load i)) _))

private theorem allocation (r t d : ℕ) :
    r ^ 2 + r * (t+d) + d * (t+d) + t ^ 2 ≤ (r+(t+d)) ^ 2 := by
  nlinarith only [Nat.zero_le (r*(t+d)), Nat.zero_le (t*d)]

/-- A violating coordinate-price packing descends to a proper root face if a
maximal-price sensitive pivot has affine derivative on the root-insensitive
coordinates. The blocks kept on the smaller face are unchanged, so any
sensitivity pins on them are preserved. No degree assumption is needed. -/
set_option maxHeartbeats 1600000 in
theorem peel_affine_pivot
    (f : (I → Bool) → Bool) (x : I → Bool) (B : J → Finset I)
    (F : Finset I) (w : I → ℕ) (s : ℕ) (p : I)
    (load : ∀ i, (Finset.univ.filter fun j : J => i ∈ B j).card ≤ w i ^ 2)
    (budget : ∀ A ⊆ F, (∑ i ∈ star f (flip x A) F, w i) ≤ s)
    (excess : s ^ 2 < (contained B F).card)
    (hp : p ∈ star f x F)
    (largest : ∀ i ∈ star f x F, w i ≤ w p)
    (aff : AffineOn (fun z => edge f z p) x (F \ star f x F)) :
    ∃ R ⊆ F, p ∉ R ∧ ∃ t : ℕ,
      (∀ A ⊆ R, (∑ i ∈ star f (flip x A) R, w i) ≤ t) ∧
      t ^ 2 < (contained B R).card := by
  classical
  let H := F \ star f x F
  let T := H.filter fun i => edge f (flip x {p}) i = true
  let R := H \ T
  let C := (star f x F).erase p
  have hpF : p ∈ F := (Finset.mem_filter.mp hp).1
  have ep : edge f x p = true := (Finset.mem_filter.mp hp).2
  have hRH : R ⊆ H := fun _ hi => (Finset.mem_sdiff.mp hi).1
  have hHF : H ⊆ F := fun _ hi => (Finset.mem_sdiff.mp hi).1
  have hRF : R ⊆ F := hRH.trans hHF
  have pH : p ∉ H := fun h => (Finset.mem_sdiff.mp h).2 hp
  have pR : p ∉ R := fun h => pH (hRH h)
  have pT : p ∉ T := fun h => pH (Finset.mem_filter.mp h).1
  have pC : p ∉ C := by simp [C]
  have dark (i : I) (hi : i ∈ H) : edge f x i = false := by
    cases e : edge f x i with
    | false => rfl
    | true => exact ((Finset.mem_sdiff.mp hi).2
        (Finset.mem_filter.mpr ⟨hHF hi, e⟩)).elim
  have stable (i : I) (hi : i ∈ R) : edge f (flip x {p}) i = edge f x i := by
    rw [dark i (hRH hi)]
    cases e : edge f (flip x {p}) i with
    | false => rfl
    | true => exact ((Finset.mem_sdiff.mp hi).2
        (Finset.mem_filter.mpr ⟨hRH hi, e⟩)).elim
  have flat (A : Finset I) (hA : A ⊆ R) (i : I) (hi : i ∈ R) :
      edge f (flip (flip x A) {i}) p = edge f (flip x A) p :=
    (aff A (hA.trans hRH) i (hRH hi)).2 ((square f x p i).2 (stable i hi))
  have stay : ∀ A : Finset I, A ⊆ R → edge f (flip x A) p = true := by
    intro A
    induction A using Finset.induction_on with
    | empty => intro _; simpa only [emp] using ep
    | @insert i A hi ih =>
      intro h
      have hA : A ⊆ R := fun k hk => h (Finset.mem_insert.mpr (.inr hk))
      rw [add_bit x hi, flat A hA i (h (Finset.mem_insert_self i A))]
      exact ih hA
  obtain ⟨A, ha, hmax⟩ := Finset.exists_max_image R.powerset
    (fun D => ∑ i ∈ star f (flip x D) R, w i)
    (show R.powerset.Nonempty from ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩)
  have hAR := Finset.mem_powerset.mp ha
  let y := flip x A
  let W := star f y R
  let t := ∑ i ∈ W, w i
  have small : ∀ D ⊆ R, (∑ i ∈ star f (flip x D) R, w i) ≤ t :=
    fun D hD => hmax D (Finset.mem_powerset.mpr hD)
  have by₀ : (∑ i ∈ star f y F, w i) ≤ s := budget A (hAR.trans hRF)
  have by₁ : (∑ i ∈ star f (flip y {p}) F, w i) ≤ s := by
    have eq : flip x (insert p A) = flip y {p} := add_bit x (fun h => pR (hAR h))
    rw [← eq]
    exact budget _ (insSub hpF (hAR.trans hRF))
  have w₀ : W ⊆ star f y F := by
    intro i hi
    obtain ⟨hr, he⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hRF hr, he⟩
  have w₁ : W ⊆ star f (flip y {p}) F := by
    intro i hi
    obtain ⟨hr, he⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hRF hr, ((square f y p i).1 (flat A hAR i hr)).trans he⟩
  have py₀ : p ∈ star f y F := Finset.mem_filter.mpr ⟨hpF, stay A hAR⟩
  have py₁ : p ∈ star f (flip y {p}) F :=
    Finset.mem_filter.mpr ⟨hpF, (back f y p).trans (stay A hAR)⟩
  have pW : p ∉ W := fun h => pR (Finset.mem_filter.mp h).1
  have rt : w p + t ≤ s := (addOne w w₀ py₀ pW).trans by₀
  have priceT (i : I) (hi : i ∈ T) : w i ≤ s - w p - t := by
    obtain ⟨ih, ei⟩ := Finset.mem_filter.mp hi
    have ne : p ≠ i := fun e => pT (e ▸ hi)
    have iw : i ∉ W := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hi
    have cross : edge f (flip y {p}) i ≠ edge f y i := by
      intro h
      have eq := (square f x p i).1
        ((aff A (hAR.trans hRH) i ih).1 ((square f y p i).2 h))
      rw [ei, dark i ih] at eq
      contradiction
    have bound : w p + (w i + t) ≤ s := by
      by_cases ey : edge f y i = true
      · exact (addTwo w w₀ py₀ (Finset.mem_filter.mpr ⟨hHF ih, ey⟩) ne pW iw).trans by₀
      · have ey' : edge f (flip y {p}) i = true := by
          cases h : edge f y i <;> cases h' : edge f (flip y {p}) i <;> simp_all
        exact (addTwo w w₁ py₁ (Finset.mem_filter.mpr ⟨hHF ih, ey'⟩) ne pW iw).trans by₁
    omega
  have rootBudget : (∑ i ∈ star f x F, w i) ≤ s := by
    simpa only [emp] using budget ∅ (Finset.empty_subset F)
  have mateBudget : (∑ i ∈ star f (flip x {p}) F, w i) ≤ s :=
    budget {p} (Finset.singleton_subset_iff.mpr hpF)
  have mateP : p ∈ star f (flip x {p}) F :=
    Finset.mem_filter.mpr ⟨hpF, (back f x p).trans ep⟩
  have csum : w p + (∑ i ∈ C, w i) ≤ s :=
    (addOne w (fun _ h => Finset.mem_of_mem_erase h) hp pC).trans rootBudget
  have tsum : w p + (∑ i ∈ T, w i) ≤ s :=
    (addOne w (fun _ h => Finset.mem_filter.mpr
      ⟨hHF (Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2⟩) mateP pT).trans mateBudget
  have cSq : (∑ i ∈ C, w i ^ 2) ≤ w p * (s-w p) := by
    calc
      _ ≤ ∑ i ∈ C, w p * w i := Finset.sum_le_sum fun i hi => by
        simpa [pow_two] using Nat.mul_le_mul_right (w i) (largest i (Finset.mem_of_mem_erase hi))
      _ = w p * (∑ i ∈ C, w i) := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have tSq : (∑ i ∈ T, w i ^ 2) ≤ (s-w p-t) * (s-w p) := by
    calc
      _ ≤ ∑ i ∈ T, (s-w p-t) * w i := Finset.sum_le_sum fun i hi => by
        simpa [pow_two] using Nat.mul_le_mul_right (w i) (priceT i hi)
      _ = (s-w p-t) * (∑ i ∈ T, w i) := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have rootSq : (∑ i ∈ star f x F, w i ^ 2) = w p ^ 2 + ∑ i ∈ C, w i ^ 2 := by
    calc
      _ = ∑ i ∈ insert p C, w i ^ 2 := by rw [show insert p C = star f x F from Finset.insert_erase hp]
      _ = _ := by simp [pC]
  have first := discard B w load F H (star f x F) (by
    intro i hi hn
    by_contra h
    exact hn (Finset.mem_sdiff.mpr ⟨hi,h⟩))
  have second := discard B w load H R T (by
    intro i hi hn
    by_contra h
    exact hn (Finset.mem_sdiff.mpr ⟨hi,h⟩))
  rw [rootSq] at first
  have scores := allocation (w p) t (s-w p-t)
  rw [show t+(s-w p-t) = s-w p by omega, show w p+(s-w p) = s by omega] at scores
  refine ⟨R, hRF, pR, t, small, ?_⟩
  omega

end PivotPeel



end Problem

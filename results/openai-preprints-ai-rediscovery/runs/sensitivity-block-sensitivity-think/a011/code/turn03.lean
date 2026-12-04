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

namespace TraceReplay

variable {I : Type} [DecidableEq I]

private def predBad (T : Finset I) (F : Finset I → Bool) (c : Bool) : Finset T :=
  Finset.univ.filter fun i : T => F (T.erase i.val) ≠ c

private def stage (k : ℕ) (seed : Finset I → Bool) : ℕ → Finset I → Bool
  | 0 => seed
  | m + 1 => fun T =>
      if T.card ≤ 2 * k then seed T
      else decide ((predBad T (stage k seed m) true).card ≤ k)

/-- Reconstruct a candidate table using only its entries on layers `0` through `2*k`. -/
def build (k : ℕ) (seed : Finset I → Bool) (T : Finset I) : Bool :=
  stage k seed T.card T

private theorem build_rule (k : ℕ) (seed : Finset I → Bool) (T : Finset I) :
    build k seed T =
      if T.card ≤ 2 * k then seed T
      else decide ((predBad T (build k seed) true).card ≤ k) := by
  change stage k seed T.card T = _
  cases e : T.card with
  | zero => simp [stage]
  | succ m =>
    have same : predBad T (stage k seed m) true = predBad T (build k seed) true := by
      ext i
      have hi : (T.erase i.val).card = m := by
        simp [Finset.card_erase_of_mem i.property, e]
      simp only [predBad, Finset.mem_filter, Finset.mem_univ, true_and, build, hi]
    simp only [stage, same, e]

theorem build_on_trace (k : ℕ) (seed : Finset I → Bool) (T : Finset I)
    (h : T.card ≤ 2 * k) : build k seed T = seed T := by
  rw [build_rule, if_pos h]

private theorem forced (k : ℕ) (seed : Finset I → Bool) (T : Finset I)
    (h : 2 * k < T.card) (c : Bool) (hc : (predBad T (build k seed) c).card ≤ k) :
    build k seed T = c := by
  rw [build_rule, if_neg (Nat.not_le_of_gt h)]
  cases c with
  | true => simp [hc]
  | false =>
    have hn : ¬ (predBad T (build k seed) true).card ≤ k := by
      intro ht
      have sub : (Finset.univ : Finset T) ⊆
          predBad T (build k seed) false ∪ predBad T (build k seed) true := by
        intro i _
        cases hi : build k seed (T.erase i.val) <;> simp [predBad, hi]
      have sz := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
      rw [Finset.card_univ, Fintype.card_coe] at sz
      omega
    simp [hn]

noncomputable def zeros (T : Finset I) (x : T → Bool) : Finset I := by
  classical
  exact T.filter fun a => ∃ h : a ∈ T, x ⟨a, h⟩ = false

noncomputable def face (F : Finset I → Bool) (T : Finset I) (x : T → Bool) : Bool :=
  F (zeros T x)

private theorem zeros_sub (T : Finset I) (x : T → Bool) : zeros T x ⊆ T :=
  Finset.filter_subset _ _

private theorem in_zeros (T : Finset I) (x : T → Bool) {a : I} (ha : a ∈ T) :
    a ∈ zeros T x ↔ x ⟨a, ha⟩ = false := by
  classical
  constructor
  · intro h
    obtain ⟨_, hv⟩ := (Finset.mem_filter.mp h).2
    exact hv
  · intro h
    exact Finset.mem_filter.mpr ⟨ha, ha, h⟩

private theorem zeros_origin (T : Finset I) : zeros T (fun _ => false) = T := by
  apply Finset.Subset.antisymm (zeros_sub ..)
  intro a ha
  exact (in_zeros _ _ ha).mpr rfl

private theorem zeros_single_flip (T : Finset I) (i : T) :
    zeros T (flip (fun _ => false) {i}) = T.erase i.val := by
  classical
  ext a
  by_cases ha : a ∈ T
  · rw [in_zeros _ _ ha]
    by_cases e : a = i.val
    · subst a
      simp [flip]
    · have ne : (⟨a, ha⟩ : T) ≠ i := fun h => e (congrArg Subtype.val h)
      simp [flip, ne, e, ha]
  · exact iff_of_false (fun h => ha (zeros_sub _ _ h))
      (fun h => ha (Finset.mem_erase.mp h).2)

private theorem erase_facet (F : Finset I → Bool) (T : Finset I) (k : ℕ)
    (x : T → Bool) (i : T) (hx : x i = true)
    (H : sensitivity (face F (T.erase i.val)) ≤ k) :
    ((Finset.univ.filter fun j : T => face F T (flip x {j}) ≠ face F T x).erase i).card ≤ k := by
  classical
  let U := T.erase i.val
  let emb : U ↪ T :=
    ⟨fun b => ⟨b.val, (Finset.mem_erase.mp b.property).2⟩,
      fun _ _ h => Subtype.ext (congrArg Subtype.val h)⟩
  let y : U → Bool := fun b => x (emb b)
  have sync (v : T → Bool) (hv : v i = true) :
      zeros U (fun b => v (emb b)) = zeros T v := by
    apply Finset.Subset.antisymm
    · intro a ha
      have hu := zeros_sub U _ ha
      have ht := (Finset.mem_erase.mp hu).2
      exact (in_zeros T _ ht).mpr ((in_zeros U _ hu).mp ha)
    · intro a ha
      have ht := zeros_sub T v ha
      have hh := (in_zeros T v ht).mp ha
      have hn : a ≠ i.val := by
        intro he
        subst a
        change v i = false at hh
        simp [hv] at hh
      have hu : a ∈ U := Finset.mem_erase.mpr ⟨hn, ht⟩
      exact (in_zeros U _ hu).mpr hh
  have commute (a : U) :
      (fun b => flip x {emb a} (emb b)) = flip y {a} := by
    funext b
    by_cases e : b = a
    · subst b
      simp [flip, y]
    · have he : emb b ≠ emb a := fun h => e (emb.injective h)
      simp [flip, y, e, he]
  let Z := Finset.univ.filter fun a : U => face F U (flip y {a}) ≠ face F U y
  have cap : Z.card ≤ k :=
    (show sensitivityAt (face F U) y ≤ sensitivity (face F U) from
      Finset.le_sup (f := sensitivityAt (face F U)) (Finset.mem_univ y)).trans H
  apply le_trans (Finset.card_le_card (t := Z.image emb) ?_) (Finset.card_image_le.trans cap)
  intro j hj
  obtain ⟨hne, hd⟩ := Finset.mem_erase.mp hj
  have hn : j.val ≠ i.val := fun h => hne (Subtype.ext h)
  let a : U := ⟨j.val, Finset.mem_erase.mpr ⟨hn, j.property⟩⟩
  have ha : emb a = j := rfl
  have ht : flip x {emb a} i = true := by simp [flip, ha, Ne.symm hne, hx]
  refine Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ha⟩
  change F (zeros U (flip y {a})) ≠ F (zeros U y)
  rw [← commute a, sync _ ht, sync x hx, ha]
  exact (Finset.mem_filter.mp hd).2

/-- A seed for a cap-`k` table can be replayed in arbitrary dimension. It suffices
to check the explicitly reconstructed tables on faces of at most `(k+1)^2` coordinates.
In particular, no guesses for the upper layers are needed. -/
theorem replay_of_small_faces (k : ℕ) (seed : Finset I → Bool)
    (check : ∀ T : Finset I, T.card ≤ (k + 1)^2 →
      sensitivity (face (build k seed) T) ≤ k) :
    ∀ T : Finset I, sensitivity (face (build k seed) T) ≤ k := by
  classical
  let F := build k seed
  suffices main : ∀ n : ℕ, ∀ T : Finset I, T.card = n → sensitivity (face F T) ≤ k from
    fun T => main T.card T rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T hT
    by_cases small : T.card ≤ (k + 1)^2
    · exact check T small
    have big : (k + 1)^2 < Fintype.card T := by
      rw [Fintype.card_coe]
      omega
    have prev (i : T) : sensitivity (face F (T.erase i.val)) ≤ k := by
      apply ih (T.erase i.val).card _ _ rfl
      rw [← hT]
      exact Finset.card_lt_card (Finset.erase_ssubset i.property)
    obtain ⟨g, agree, hg⟩ := CornerFill.fill_origin_of_positive_facets k big (face F T)
      (fun x i hi => erase_facet F T k x i hi (prev i))
    let o : T → Bool := fun _ => false
    let c := g o
    have hg₀ : sensitivityAt g o ≤ k :=
      (Finset.le_sup (f := sensitivityAt g) (Finset.mem_univ o)).trans hg
    have eq : predBad T F c =
        Finset.univ.filter fun i : T => g (flip o {i}) ≠ g o := by
      ext i
      have hn : flip o {i} ≠ o := by
        intro he
        simpa [o, flip] using congrFun he i
      have he := agree (flip o {i}) hn
      change g (flip o {i}) = F (zeros T (flip (fun _ => false) {i})) at he
      rw [zeros_single_flip] at he
      simp only [predBad, Finset.mem_filter, Finset.mem_univ, true_and, he, c]
    have hc : (predBad T F c).card ≤ k := by
      rw [eq]
      exact hg₀
    have high : 2*k < T.card := by
      have hlt : (k + 1)^2 < T.card := Nat.lt_of_not_ge small
      nlinarith [Nat.zero_le (k*k)]
    have pick := forced k seed T high c hc
    have same : face F T = g := by
      funext x
      by_cases hx : x = o
      · subst x
        change F (zeros T (fun _ => false)) = c
        rw [zeros_origin]
        exact pick
      · exact (agree x hx).symm
    rw [same]
    exact hg

end TraceReplay



end Problem

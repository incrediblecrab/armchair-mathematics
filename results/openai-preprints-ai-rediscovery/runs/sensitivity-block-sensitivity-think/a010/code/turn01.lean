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

namespace GuardMass

noncomputable def load {I J : Type*} [DecidableEq I] [Fintype J]
    (w : J → ℝ) (D : J → Finset I) (i : I) : ℝ :=
  ∑ a, if i ∈ D a then w a else 0

private theorem load_nonneg {I J : Type*} [DecidableEq I] [Fintype J]
    {w : J → ℝ} (hw : ∀ a, 0 ≤ w a) (D : J → Finset I) (i : I) :
    0 ≤ load w D i := by
  unfold load
  apply Finset.sum_nonneg
  intro a _
  split_ifs <;> simp [hw]

private theorem incidence_swap {I J : Type*} [DecidableEq I] [Fintype I] [Fintype J]
    (w : J → ℝ) (D : J → Finset I) (p : I → ℝ) :
    (∑ a, w a * ∑ i ∈ D a, p i) = ∑ i, p i * load w D i := by
  classical
  calc
    _ = ∑ a, ∑ i : I, if i ∈ D a then w a * p i else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      have hf : Finset.univ.filter (fun i => i ∈ D a) = D a := by
        ext i
        simp
      rw [Finset.mul_sum, ← Finset.sum_filter, hf]
    _ = ∑ i : I, ∑ a : J, if i ∈ D a then w a * p i else 0 := Finset.sum_comm
    _ = _ := by
      simp only [load, Finset.mul_sum, mul_ite, mul_zero, mul_comm]

private def mark {I : Type*} [DecidableEq I] (K : Finset I) (i : I) : ℝ :=
  if i ∈ K then 1 else 0

private theorem mark_nonneg {I : Type*} [DecidableEq I] (K : Finset I) (i : I) :
    0 ≤ mark K i := by
  unfold mark
  split_ifs <;> norm_num

private theorem mark_sum {I : Type*} [DecidableEq I] [Fintype I]
    (K : Finset I) (p : I → ℝ) :
    (∑ i, mark K i * p i) = ∑ i ∈ K, p i := by
  classical
  have hf : Finset.univ.filter (fun i => i ∈ K) = K := by ext i; simp
  simp only [mark, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter, hf]

private theorem mark_hit {I : Type*} [DecidableEq I] {U K : Finset I}
    (h : ¬ Disjoint U K) : 1 ≤ ∑ i ∈ U, mark K i := by
  obtain ⟨i, hi, hk⟩ := Finset.not_disjoint_iff.mp h
  calc
    (1 : ℝ) = mark K i := by simp [mark, hk]
    _ ≤ _ := Finset.single_le_sum (fun j _ => mark_nonneg K j) hi

/-- A guard cut that costs at most `c` gives a global fractional bound, even
when the positive blocks overlap. At `s = 3`, `c = 2` and at most two guards
per block, it gives `(W - 3) * (W - 2) ≤ 4 * W` for `W ≥ 2`, excluding `W ≥ 9`. -/
theorem fractional_guard_cut {I J : Type*} [DecidableEq I] [Fintype I] [Fintype J]
    (w : J → ℝ) (B G : J → Finset I) (s c : ℕ)
    (hw : ∀ a, 0 ≤ w a) (hload : ∀ i, load w B i ≤ 1)
    (hfree : ∀ H : Finset I, ∃ T : Finset I, T.card ≤ s ∧
      ∀ a, G a ⊆ H → ¬ Disjoint (B a) (H ∪ T))
    (hcut : ∀ a, ∀ g ∈ G a, ∃ K : Finset I, K.card ≤ c ∧
      ∀ b, ¬ Disjoint (B b) K ∨ ¬ Disjoint (G b) (insert g (B a))) :
    ((∑ a, w a) - (s : ℝ)) * max 0 ((∑ a, w a) - (c : ℝ)) ≤
      2 * ∑ a, w a * ((G a).card : ℝ) := by
  classical
  let W := ∑ a, w a
  change (W - (s : ℝ)) * max 0 (W - (c : ℝ)) ≤ _
  by_cases hc : W ≤ (c : ℝ)
  · rw [max_eq_left (sub_nonpos.mpr hc), mul_zero]
    exact mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun a _ => mul_nonneg (hw a) (Nat.cast_nonneg _))
  have hc' : 0 ≤ W - (c : ℝ) := by linarith
  rw [max_eq_right hc']
  let d := (W - (c : ℝ)) / 2
  have hd : 0 ≤ d := by dsimp [d]; linarith
  have cut_cost (K D : Finset I)
      (hit : ∀ b, ¬ Disjoint (B b) K ∨ ¬ Disjoint (G b) D) :
      W ≤ (K.card : ℝ) + ∑ i ∈ D, load w G i := by
    calc
      W ≤ ∑ b, (w b * (∑ i ∈ B b, mark K i) + w b * (∑ i ∈ G b, mark D i)) := by
        apply Finset.sum_le_sum
        intro b _
        have hnB := Finset.sum_nonneg (s := B b) (fun i _ => mark_nonneg K i)
        have hnG := Finset.sum_nonneg (s := G b) (fun i _ => mark_nonneg D i)
        have hone : 1 ≤ (∑ i ∈ B b, mark K i) + ∑ i ∈ G b, mark D i := by
          rcases hit b with h | h
          · linarith [mark_hit h]
          · linarith [mark_hit h]
        simpa only [mul_one, mul_add] using mul_le_mul_of_nonneg_left hone (hw b)
      _ = (∑ i ∈ K, load w B i) + ∑ i ∈ D, load w G i := by
        rw [Finset.sum_add_distrib, incidence_swap, incidence_swap, mark_sum, mark_sum]
      _ ≤ _ := by
        have hK : (∑ i ∈ K, load w B i) ≤ ∑ _i ∈ K, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => hload i
        simpa using add_le_add_left hK (∑ i ∈ D, load w G i) |>.trans_eq
          (add_comm _ _)
  let H := Finset.univ.filter fun i => d ≤ load w G i
  obtain ⟨T, hTs, hT⟩ := hfree H
  let p := fun i => load w G i + d * mark T i
  have hp (i : I) : 0 ≤ p i :=
    add_nonneg (load_nonneg hw G i) (mul_nonneg hd (mark_nonneg T i))
  have hprice (a : J) : d ≤ ∑ i ∈ B a, p i := by
    by_cases hit : Disjoint (B a) (H ∪ T)
    · have ex : ∃ g ∈ G a, g ∉ H := by
        by_contra! hh
        exact hT a (fun i hi => hh i hi) hit
      obtain ⟨g, hg, hout⟩ := ex
      have low : load w G g ≤ d := by
        apply le_of_not_ge
        intro h
        exact hout (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      obtain ⟨K, hK, hKB⟩ := hcut a g hg
      have hcost := cut_cost K (insert g (B a)) hKB
      have hk : (K.card : ℝ) ≤ c := by exact_mod_cast hK
      have hins : (∑ i ∈ insert g (B a), load w G i) ≤
          load w G g + ∑ i ∈ B a, load w G i := by
        by_cases hm : g ∈ B a
        · rw [Finset.insert_eq_of_mem hm]
          linarith [load_nonneg hw G g]
        · rw [Finset.sum_insert hm]
      calc
        d ≤ ∑ i ∈ B a, load w G i := by
          dsimp only [d] at low ⊢
          linarith
        _ ≤ _ := Finset.sum_le_sum fun i _ =>
          le_add_of_nonneg_right (mul_nonneg hd (mark_nonneg T i))
    · obtain ⟨i, hi, hi'⟩ := Finset.not_disjoint_iff.mp hit
      apply le_trans _ (Finset.single_le_sum (fun j _ => hp j) hi)
      rcases Finset.mem_union.mp hi' with hH | hTin
      · exact le_trans (Finset.mem_filter.mp hH).2
          (le_add_of_nonneg_right (mul_nonneg hd (mark_nonneg T i)))
      · simpa [p, mark, hTin] using
          (le_add_of_nonneg_left (load_nonneg hw G i) : d ≤ load w G i + d)
  have spent : W * d ≤ ∑ i, p i := by
    calc
      W * d = ∑ a, w a * d := by simp only [W, Finset.sum_mul]
      _ ≤ ∑ a, w a * ∑ i ∈ B a, p i :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hprice a) (hw a)
      _ = ∑ i, p i * load w B i := incidence_swap w B p
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
        simpa using mul_le_mul_of_nonneg_left (hload i) (hp i)
  have guards : (∑ i, load w G i) = ∑ a, w a * ((G a).card : ℝ) := by
    simpa using (incidence_swap w G (fun _ => (1 : ℝ))).symm
  have marked : (∑ i, mark T i) = (T.card : ℝ) := by
    simpa using mark_sum T (fun _ => (1 : ℝ))
  have cost : (∑ i, p i) = (∑ a, w a * ((G a).card : ℝ)) + d * T.card := by
    calc
      _ = (∑ i, load w G i) + d * ∑ i, mark T i := by
        simp only [p, Finset.sum_add_distrib, Finset.mul_sum]
      _ = _ := by rw [guards, marked]
  have hs : (T.card : ℝ) ≤ s := by exact_mod_cast hTs
  have bound := spent.trans (cost.le.trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hs hd) _))
  dsimp only [d] at bound
  nlinarith only [bound]

end GuardMass



end Problem

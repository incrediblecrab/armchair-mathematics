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

-- from e06/library/l00
namespace Problem

namespace N60Loss

def Lost {I : Type} (f : (I → Bool) → Bool) (x : I → Bool)
    (i : I) (B : Finset I) : Prop :=
  ∀ A ⊆ B, A.Nonempty → f (flip (flip x {i}) A) = f (flip x {i})

private theorem commute {I : Type} (x : I → Bool) (A B : Finset I) :
    flip (flip x A) B = flip (flip x B) A := by
  classical
  funext k
  by_cases ha : k ∈ A <;> by_cases hb : k ∈ B <;> simp [flip, ha, hb]

private theorem colors {a b c : Bool} (h : a ≠ b) : c = a ↔ c ≠ b := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem singleton_exact {I : Type} (f : (I → Bool) → Bool) (x : I → Bool)
    (i j : I) (hi : f (flip x {i}) = f x) (hj : f (flip x {j}) ≠ f x) :
    Lost f x i {j} ↔ f (flip (flip x {j}) {i}) ≠ f (flip x {j}) := by
  classical
  rw [← colors (a := f x) hj.symm]
  constructor
  · intro l
    rw [commute, ← hi]
    exact l {j} (Finset.Subset.rfl) (Finset.singleton_nonempty _)
  · intro h A hA hn
    obtain ⟨k, hk⟩ := hn
    have ek : k = j := Finset.mem_singleton.mp (hA hk)
    subst k
    have eA : A = {j} := Finset.Subset.antisymm hA (Finset.singleton_subset_iff.mpr hk)
    rw [eA, commute, hi]
    exact h

theorem endpoint_capacity {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) (B T : Finset I)
    (hb : B.Nonempty) (hx : f (flip x B) ≠ f x)
    (hmin : ∀ i ∈ B, f (flip x (B.erase i)) = f x)
    (hdis : Disjoint B T)
    (hT : ∀ i ∈ T, f (flip x {i}) = f x ∧ Lost f x i B) :
    B.card + T.card ≤ sensitivity f := by
  classical
  have inside (i : I) (hi : i ∈ B) :
      flip (flip x B) {i} = flip x (B.erase i) := by
    funext k
    by_cases e : k = i
    · subst k
      simp [flip, hi]
    · simp [flip, e]
  have sub : B ∪ T ⊆ Finset.univ.filter
      (fun i => f (flip (flip x B) {i}) ≠ f (flip x B)) := by
    intro i hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.mp hi with h | h
    · rw [inside i h, hmin i h]
      exact hx.symm
    · obtain ⟨same, lost⟩ := hT i h
      rw [commute, lost B Finset.Subset.rfl hb, same]
      exact hx.symm
  calc
    B.card + T.card = (B ∪ T).card := (Finset.card_union_of_disjoint hdis).symm
    _ ≤ sensitivityAt f (flip x B) := Finset.card_le_card sub
    _ ≤ sensitivity f := Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ _)

end N60Loss

end Problem

-- from e06/library/l01
namespace Problem

namespace N60Repair

def Fits {I K : Type} (f : (I → Bool) → Bool) (x : I → Bool)
    (W : K → Finset I) : Prop :=
  (Pairwise fun j k => Disjoint (W j) (W k)) ∧
  ∀ j, f (flip x (W j)) ≠ f x

def Floor {I : Type} (K : Type) [Fintype K] (f : (I → Bool) → Bool)
    (N : ℕ) : Prop :=
  ∀ x (W : K → Finset I), Fits f x W → N ≤ ∑ j, (W j).card

theorem squeeze {I K : Type} [Fintype K] {f : (I → Bool) → Bool}
    {N : ℕ} (minimal : Floor K f N) (y : I → Bool) (V : K → Finset I)
    (hd : Pairwise fun j k => Disjoint (V j) (V k))
    (size : (∑ j, (V j).card) = N)
    (alive : ∀ j, ∃ A ⊆ V j, f (flip y A) ≠ f y) :
    ∀ j A, A ⊆ V j → (f (flip y A) ≠ f y ↔ A = V j) := by
  classical
  have tight (Z : K → Finset I) (sub : ∀ j, Z j ⊆ V j)
      (hit : ∀ j, f (flip y (Z j)) ≠ f y) (j : K) : Z j = V j := by
    have low := minimal y Z ⟨fun {a b} h => (hd h).mono (sub a) (sub b), hit⟩
    by_contra ne
    have ltj : (Z j).card < (V j).card := lt_of_not_ge fun h =>
      ne (Finset.eq_of_subset_of_card_le (sub j) h)
    have lt : (∑ k, (Z k).card) < ∑ k, (V k).card :=
      Finset.sum_lt_sum (fun k _ => Finset.card_le_card (sub k))
        ⟨j, Finset.mem_univ _, ltj⟩
    omega
  choose Z hZ sZ using alive
  intro j A hA
  constructor
  · intro hs
    let W (k : K) := if k = j then A else Z k
    have sub (k : K) : W k ⊆ V k := by
      by_cases hk : k = j
      · subst k; simpa [W] using hA
      · simpa [W, hk] using hZ k
    have hit (k : K) : f (flip y (W k)) ≠ f y := by
      by_cases hk : k = j
      · subst k; simpa [W] using hs
      · simpa [W, hk] using sZ k
    simpa [W] using tight W sub hit j
  · rintro rfl
    simpa only [tight Z hZ sZ j] using sZ j

theorem shift_erase {I : Type} [DecidableEq I] (x : I → Bool) (B : Finset I)
    {i : I} (hi : i ∈ B) :
    flip (flip x {i}) (B.erase i) = flip x B := by
  funext k
  by_cases hk : k = i
  · subst k; simp [flip, hi]
  · simp [flip, hk]

theorem some_loss {I K : Type} [Fintype K] (f : (I → Bool) → Bool)
    (x : I → Bool) (W : K → Finset I) (pack : Fits f x W)
    (minimal : Floor K f (∑ k, (W k).card)) (d : K) {i : I}
    (hi : i ∈ W d) (neutral : f (flip x {i}) = f x) :
    ∃ l, l ≠ d ∧ ∀ A ⊆ W l, f (flip (flip x {i}) A) = f (flip x {i}) := by
  classical
  let y := flip x {i}
  have shortened : f (flip y ((W d).erase i)) ≠ f y := by
    dsimp [y]
    rw [shift_erase x (W d) hi, neutral]
    exact pack.2 d
  by_contra! h
  have alive (j : K) : ∃ A ⊆ W j, f (flip y A) ≠ f y := by
    by_cases hj : j = d
    · subst j
      exact ⟨_, Finset.erase_subset _ _, shortened⟩
    · exact h j hj
  have e := (squeeze minimal y W pack.1 rfl alive d ((W d).erase i)
    (Finset.erase_subset _ _)).mp shortened
  exact Finset.notMem_erase i (W d) (e.symm ▸ hi)

end N60Repair

end Problem

-- from e06/library/l02
namespace Problem

namespace N60Price

abbrev Price := List ℕ
abbrev v (p : Price) (i : ℕ) := p.getD i 0
abbrev cap (p : Price) (t r : ℕ) :=
  v p (if r < 2 then 9 + 2*r + (if t = 0 then 0 else 1) else 11+r)
abbrev gc (p : Price) (g : Bool) (t : ℕ) :=
  if t = 0 then (if g then v p 8 else 0) else 0

def Valid (p : Price) (g : Bool) : Prop :=
  (∀ t : Fin 4, v p t ≤ 2*v p (4+t.val) + gc p g t) ∧
  (∀ (t : Fin 4) (r : Fin 5), v p (4+t.val) +
    (if r.val = 0 then gc p g t else 0) ≤ cap p t r) ∧
  (∀ (t : Fin 4) (r : Fin 5),
    (if t.val = 0 then 0 else if r.val ≤ t.val then v p t else 0) ≤ cap p t r) ∧
  (∀ h : Fin 4, v p 0 ≤ v p 9 + v p (16+h.val) + v p (20+h.val)) ∧
  (∀ h : Fin 5, (4-h.val)*v p 9 + h.val*v p 10 +
    (4-h.val)*v p (20+h.val) ≤ v p 24) ∧
  (∀ h : Fin 4, (3-h.val)*v p 11 + h.val*v p 12 +
    2*v p (16+h.val) ≤ v p 25)

def p₀ : Price := [4,2,2,2,2,1,1,1,0,4,2,2,2,2,2,0+2,0,0,0,0,0,0,0,0,16,6]
def p₁ : Price := [16,10,8,0,8,5,4,0,0,13,10,8,10,8,8,8,3,2,0,0,0,1,3,3,52,30]
def p₂ : Price := [16,10,10,0,8,5,5,0,0,13,10,8,10,10,8,8,3,2,0,0,0,1,3,3,52,30]
def p₃ : Price := [1,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0]
def p₄ : Price := [7,4,2,0,2,2,1,0,3,5,4,2,4,2,2,2,2,2,1,0,0,0,1,2,20,12]
def p₅ : Price := [34,18,0,10,10,9,0,5,14,24,18,10,18,10,10,10,10,8,4,0,0,2,6,10,96,54]

set_option maxHeartbeats 4000000 in
theorem valid_prices :
    Valid p₀ false ∧ Valid p₁ false ∧ Valid p₂ false ∧
    Valid p₃ true ∧ Valid p₄ true ∧ Valid p₅ true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    unfold Valid <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro i <;> fin_cases i <;> (try (intro r; fin_cases r)) <;> decide

def Budget (p : Price) (a d e h t : ℕ) : Prop :=
  v p 0 * 2 * d + v p 1 * 3 * e + v p 2 * 4 * h + v p 3 * 5 * t ≤
  v p 24 * a + v p 25 * d + v p 13 * 2 * e + v p 14 * h

theorem profile_cut (a d e h t : ℕ) (ha : a ≤ 5)
    (hb : a+d+e+h+t = 26) (hN : a+2*d+3*e+4*h+5*t = 60)
    (price : ∀ p : Price, Valid p (decide (a=5)) → Budget p a d e h t) :
    a = 4 ∧ (d ≤ 13 →
      (d=10 ∧ e=12 ∧ h=0 ∧ t=0) ∨ (d=11 ∧ e=10 ∧ h=1 ∧ t=0) ∨
      (d=12 ∧ e=8 ∧ h=2 ∧ t=0) ∨ (d=12 ∧ e=9 ∧ h=0 ∧ t=1) ∨
      (d=13 ∧ e=6 ∧ h=3 ∧ t=0) ∨ (d=13 ∧ e=7 ∧ h=1 ∧ t=1)) := by
  obtain ⟨v₀,v₁,_,v₃,v₄,v₅⟩ := valid_prices
  have D : d+2*a = 18+h+2*t := by omega
  have E : e+2*h+3*t = 8+a := by omega
  have a4 : a = 4 := by
    by_cases hg : a=5
    · subst a
      have A := price p₃ v₃
      have B := price p₄ v₄
      have C := price p₅ v₅
      change 1*2*d + 0*3*e + 0*4*h + 0*5*t ≤ 4*5 + 0*d + 0*2*e + 0*h at A
      change 7*2*d + 4*3*e + 2*4*h + 0*5*t ≤ 20*5 + 12*d + 2*2*e + 2*h at B
      change 34*2*d + 18*3*e + 0*4*h + 10*5*t ≤ 96*5 + 54*d + 10*2*e + 10*h at C
      have hd : d ≤ 10 := by omega
      have hht : h+2*t ≤ 2 := by omega
      have ht : t ≠ 0 := by intro ht; omega
      have h1 : t=1 := by omega
      have h0 : h=0 := by omega
      omega
    · simp only [hg, decide_false] at price
      have A := price p₀ v₀
      have B := price p₁ v₁
      change 4*2*d + 2*3*e + 2*4*h + 2*5*t ≤ 16*a + 6*d + 2*2*e + 2*h at A
      change 16*2*d + 10*3*e + 8*4*h + 0*5*t ≤ 52*a + 30*d + 8*2*e + 8*h at B
      have X : 52+4*h+8*t ≤ 18*a := by omega
      by_contra hn
      have a3 : a=3 := by omega
      have h0 : h=0 := by omega
      have t0 : t=0 := by omega
      omega
  refine ⟨a4, fun hd => ?_⟩
  subst a
  have hh : h ≤ 3 := by omega
  have ht : t ≤ 1 := by omega
  clear price ha hb hN v₀ v₁ v₃ v₄ v₅
  interval_cases t <;> interval_cases h <;> simp_all <;> omega

end N60Price

end Problem

namespace DegreeTransport

noncomputable def delta {I : Type} (f : (I → Bool) → Bool) (S : Finset I)
    (x : I → Bool) : Bool := decide (f (flip x S) ≠ f x)

def Coord {I : Type} : ℕ → ((I → Bool) → Bool) → Prop
  | 0, f => ∀ x y, f x = f y
  | d+1, f => ∀ i : I, Coord d (delta f {i})

private theorem commute {I : Type} (x : I → Bool) (A B : Finset I) :
    flip (flip x A) B = flip (flip x B) A := by
  classical
  funext k
  by_cases ha : k ∈ A <;> by_cases hb : k ∈ B <;> simp [flip, ha, hb]

private theorem exchange_bits (a b c d : Bool) :
    decide (decide (a ≠ b) ≠ decide (c ≠ d)) =
      decide (decide (a ≠ c) ≠ decide (b ≠ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem exchange {I : Type} (f : (I → Bool) → Bool) (A B : Finset I) :
    delta (delta f A) B = delta (delta f B) A := by
  funext x
  unfold delta
  rw [commute x B A]
  exact exchange_bits _ _ _ _

private theorem constant_of_stationary {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (stay : ∀ i x, f (flip x {i}) = f x) : Coord 0 f := by
  classical
  intro x y
  have move (S : Finset I) : f (flip x S) = f x := by
    induction S using Finset.induction_on with
    | empty =>
      have e : flip x ∅ = x := by funext k; simp [flip]
      rw [e]
    | @insert i T hi ih =>
      have e : flip x (insert i T) = flip (flip x T) {i} := by
        funext k
        by_cases hk : k = i
        · subst k; simp [flip, hi]
        · simp [flip, hk]
      rw [e, stay, ih]
  let S := Finset.univ.filter fun k => y k ≠ x k
  have e : flip x S = y := by
    funext k
    cases hx : x k <;> cases hy : y k <;> simp [flip, S, hx, hy]
  exact (e ▸ move S).symm

theorem degree_delta {I : Type} [Fintype I] (d : ℕ) (f : (I → Bool) → Bool)
    (hd : Coord (d+1) f) (S : Finset I) : Coord d (delta f S) := by
  induction d generalizing f with
  | zero =>
    apply constant_of_stationary
    intro i x
    have hc : delta f {i} (flip x S) = delta f {i} x :=
      hd i (flip x S) x
    have hz : delta (delta f {i}) S x = false := by
      unfold delta at hc ⊢
      rw [hc]
      simp
    rw [exchange] at hz
    change decide (delta f S (flip x {i}) ≠ delta f S x) = false at hz
    simpa using hz
  | succ d ih =>
    intro i
    rw [exchange]
    exact ih _ (hd i)

abbrev V (I : Type) := I → ZMod 2

def decode {I : Type} (v : V I) : I → Bool := fun i => decide (v i ≠ 0)
def encode {I : Type} (x : I → Bool) : V I := fun i => if x i then 1 else 0

private theorem bit_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have aux (b : Fin 2) : b = 0 ∨ b = 1 := by
    fin_cases b <;> first | exact Or.inl rfl | exact Or.inr rfl
  exact aux a

def bitsEquiv (I : Type) : V I ≃ (I → Bool) where
  toFun := decode
  invFun := encode
  left_inv v := by
    funext i
    rcases bit_cases (v i) with h | h <;> simp [decode, encode, h]
  right_inv x := by
    funext i
    cases h : x i <;> simp [decode, encode, h]

noncomputable def positions {I : Type} [Fintype I] (v : V I) : Finset I :=
  Finset.univ.filter fun i => v i ≠ 0

theorem decode_sub {I : Type} [Fintype I] (u a : V I) :
    decode (u-a) = flip (decode u) (positions a) := by
  classical
  funext i
  rcases bit_cases (u i) with hu | hu <;> rcases bit_cases (a i) with ha | ha <;>
    simp [decode, Pi.sub_apply, flip, positions, hu, ha]

noncomputable def supp {I : Type} [Fintype I] (f : (I → Bool) → Bool) :
    Finset (V I) := Finset.univ.filter fun v => f (decode v) = true

theorem to_translation_degree {I : Type} [Fintype I]
    (der : Finset (V I) → V I → Finset (V I))
    (mem_der : ∀ S a x, x ∈ der S a ↔ ¬ (x ∈ S ↔ x-a ∈ S))
    (Deg : ℕ → Finset (V I) → Prop)
    (base : ∀ S, S = ∅ ∨ S = Finset.univ → Deg 0 S)
    (step : ∀ d S, (∀ a, Deg d (der S a)) → Deg (d+1) S)
    (d : ℕ) (f : (I → Bool) → Bool) (hd : Coord d f) :
    Deg d (supp f) := by
  classical
  induction d generalizing f with
  | zero =>
    apply base
    let x : I → Bool := fun _ => false
    cases hx : f x with
    | false =>
      apply Or.inl
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      have h := (Finset.mem_filter.mp hv).2
      have e := (hd (decode v) x).trans hx
      simp_all
    | true =>
      apply Or.inr
      exact Finset.eq_univ_of_forall fun v => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hd (decode v) x).trans hx⟩
  | succ d ih =>
    apply step
    intro a
    have eq : der (supp f) a = supp (delta f (positions a)) := by
      ext v
      rw [mem_der]
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, delta,
        decide_eq_true_eq, ← decode_sub]
      cases f (decode v) <;> cases f (decode (v-a)) <;> decide
    rw [eq]
    exact ih _ (degree_delta d f hd _)

theorem weight_preserved {I : Type} [Fintype I] (f : (I → Bool) → Bool) :
    (supp f).card = (Finset.univ.filter fun x => f x = true).card := by
  classical
  let e := bitsEquiv I
  have h : (supp f).map e.toEmbedding = Finset.univ.filter fun x => f x = true := by
    ext x
    constructor
    · intro hx
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
    · intro hx
      apply Finset.mem_map.mpr
      refine ⟨e.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply x⟩
      change f (e (e.symm x)) = true
      rw [e.apply_symm_apply]
      exact (Finset.mem_filter.mp hx).2
  rw [← h, Finset.card_map]

theorem exceptional_count {I : Type} [Fintype I] (m : ℕ) (hm : 0 < m)
    (w : I → ℕ) (gap : ∀ i, 2*w i < 3*m → w i = m)
    (budget : (∑ i, w i) ≤ 32*m) :
    (Finset.univ.filter fun i => w i ≠ m).card + 2*Fintype.card I ≤ 64 := by
  classical
  let E := Finset.univ.filter fun i => w i ≠ m
  have lo (i : I) : (2 + (if w i ≠ m then 1 else 0)) * m ≤ 2*w i := by
    by_cases h : w i = m
    · simp [h]
    · have h' := not_lt.mp (mt (gap i) h)
      simpa [h] using h'
  have ind : (∑ i, if w i ≠ m then (1 : ℕ) else 0) = E.card := by
    rw [← Finset.sum_filter]
    simp [E]
  have total : (E.card + 2*Fintype.card I)*m ≤ 64*m := by
    calc
      _ = ∑ i, (2 + (if w i ≠ m then 1 else 0))*m := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib, ind]
        simp [Nat.mul_comm, Nat.add_comm]
      _ ≤ ∑ i, 2*w i := Finset.sum_le_sum fun i _ => lo i
      _ = 2*(∑ i, w i) := (Finset.mul_sum ..).symm
      _ ≤ 64*m := by omega
  by_contra! h
  exact (not_lt_of_ge total) (Nat.mul_lt_mul_of_pos_right h hm)

private theorem twice {I : Type} (f : (I → Bool) → Bool) (i : I) :
    delta (delta f {i}) {i} = fun _ => false := by
  funext x
  have back : flip (flip x {i}) {i} = x := by
    funext k
    by_cases hk : k = i <;> simp [flip, hk]
  cases hx : f x <;> cases hy : f (flip x {i}) <;> simp [delta, back, hx, hy]

private theorem zero_delta {I : Type} (S : Finset I) :
    delta (fun _ => false) S = fun _ => false := by
  funext x
  simp [delta]

noncomputable def fourth {I : Type} (f : (I → Bool) → Bool) (a b c d : I) :=
  delta (delta (delta (delta f {a}) {b}) {c}) {d}

private theorem distinct_four {I : Type} (f : (I → Bool) → Bool)
    (a b c d : I) (x : I → Bool) (hx : fourth f a b c d x = true) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  unfold fourth at hx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; subst b; simp only [twice, zero_delta] at hx
  · intro h; subst c
    rw [exchange f {a} {b}, twice, zero_delta] at hx
    contradiction
  · intro h; subst d
    rw [exchange f {a} {b}, exchange (delta f {b}) {a} {c}, twice] at hx
    contradiction
  · intro h; subst c; simp only [twice, zero_delta] at hx
  · intro h; subst d
    rw [exchange (delta f {a}) {b} {c}, twice] at hx
    contradiction
  · intro h; subst d; simp only [twice] at hx

-- A noncubic restriction supplies four distinct free coordinates.
-- Its nonzero fourth difference is then nonzero on the *whole* cube.
theorem noncubic_restriction {I J : Type} [Fintype J]
    (f : (I → Bool) → Bool) (hd : Coord 4 f)
    (e : J → I) (ins : (J → Bool) → (I → Bool))
    (compatible : ∀ x i, ins (flip x {i}) = flip (ins x) {e i})
    (hn : ¬ Coord 3 (fun x => f (ins x))) :
    ∃ a b c d : J,
      (e a ≠ e b ∧ e a ≠ e c ∧ e a ≠ e d ∧ e b ≠ e c ∧ e b ≠ e d ∧ e c ≠ e d) ∧
      ∀ y, fourth f (e a) (e b) (e c) (e d) y = true := by
  classical
  let F := fun x => f (ins x)
  change ¬ ∀ a b c x y, delta (delta (delta F {a}) {b}) {c} x =
    delta (delta (delta F {a}) {b}) {c} y at hn
  push_neg at hn
  obtain ⟨a,b,c,x,y,hxy⟩ := hn
  let t := delta (delta (delta F {a}) {b}) {c}
  obtain ⟨d,v,hv⟩ : ∃ d v, t (flip v {d}) ≠ t v := by
    by_contra! stay
    exact hxy (constant_of_stationary t stay x y)
  have pull (p : (I → Bool) → Bool) (j : J) :
      delta (fun u => p (ins u)) {j} = fun u => delta p {e j} (ins u) := by
    funext u
    simp only [delta, compatible]
  have h : fourth F a b c d v = true := by
    change decide (t (flip v {d}) ≠ t v) = true
    exact decide_eq_true hv
  change fourth (fun u => f (ins u)) a b c d v = true at h
  simp only [fourth, pull] at h
  refine ⟨a,b,c,d,distinct_four f _ _ _ _ (ins v) h, fun u => ?_⟩
  exact (hd (e a) (e b) (e c) (e d) u (ins v)).trans h

end DegreeTransport



end Problem

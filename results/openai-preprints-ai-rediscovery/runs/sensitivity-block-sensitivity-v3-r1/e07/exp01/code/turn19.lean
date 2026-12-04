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

namespace RegularQuartet

def point {I : Type} (y : Fin 4 → Bool) (z : I → Bool) : Fin 4 ⊕ I → Bool :=
  Sum.elim y z

def pack (a b c d : Bool) : BitVec 4 :=
  (if a then 1 else 0) ||| (if b then 2 else 0) |||
  (if c then 4 else 0) ||| (if d then 8 else 0)

def index (y : Fin 4 → Bool) := pack (y 0) (y 1) (y 2) (y 3)
def bit : Fin 4 → BitVec 4 := ![1, 2, 4, 8]
def mask : Fin 4 → BitVec 16 := ![0x5555, 0x3333, 0x0f0f, 0x00ff]
def stride : Fin 4 → Nat := ![1, 2, 4, 8]
def unpack (p : BitVec 4) (i : Fin 4) : Bool := (p &&& bit i) != 0

theorem unpack_index (y : Fin 4 → Bool) : unpack (index y) = y := by
  have bits (a b c d : Bool) :
      unpack (pack a b c d) 0 = a ∧ unpack (pack a b c d) 1 = b ∧
      unpack (pack a b c d) 2 = c ∧ unpack (pack a b c d) 3 = d := by
    simp [unpack, pack, bit]
    bv_decide
  obtain ⟨h0,h1,h2,h3⟩ := bits (y 0) (y 1) (y 2) (y 3)
  funext i
  fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3

theorem index_unpack (p : BitVec 4) : index (unpack p) = p := by
  simp [index, pack, unpack, bit]
  bv_decide

def readAt (w : BitVec 16) (p : BitVec 4) : Bool :=
  (w &&& ((1 : BitVec 16) <<< p)) != 0

def tab (u : BitVec 4 → Bool) : BitVec 16 :=
  let v (k : BitVec 4) := if u k then ((1 : BitVec 16) <<< k) else 0
  v 0 ||| v 1 ||| v 2 ||| v 3 ||| v 4 ||| v 5 ||| v 6 ||| v 7 |||
    v 8 ||| v 9 ||| v 10 ||| v 11 ||| v 12 ||| v 13 ||| v 14 ||| v 15

theorem read_tab (u : BitVec 4 → Bool) (p : BitVec 4) : readAt (tab u) p = u p := by
  have hp : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨
      p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 := by
    bv_decide
  rcases hp with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst p <;>
    unfold readAt tab <;> bv_decide

def row {I : Type} (f : ((Fin 4 ⊕ I) → Bool) → Bool) (z : I → Bool) : BitVec 16 :=
  tab fun p => f (point (unpack p) z)

theorem represents {I : Type} (f : ((Fin 4 ⊕ I) → Bool) → Bool) (y z) :
    f (point y z) = readAt (row f z) (index y) := by
  rw [row, read_tab, unpack_index]

def parity (w : BitVec 16) : BitVec 16 :=
  let v := w ^^^ (w >>> 8)
  let v := v ^^^ (v >>> 4)
  let v := v ^^^ (v >>> 2)
  (v ^^^ (v >>> 1)) &&& 1

noncomputable def D {I : Type} (f : (I → Bool) → Bool) (i : I) (x : I → Bool) :
    Bool := decide (f (flip x {i}) ≠ f x)

def Degree {I : Type} : ℕ → ((I → Bool) → Bool) → Prop
  | 0, f => ∀ x y, f x = f y
  | d+1, f => ∀ i, Degree d (D f i)

def dx (i : Fin 4) (v : BitVec 4 → Bool) (p : BitVec 4) : Bool :=
  decide (v (p ^^^ bit i) ≠ v p)

theorem index_flip (y : Fin 4 → Bool) (i : Fin 4) :
    index (flip y {i}) = index y ^^^ bit i := by
  fin_cases i <;> simp [index, pack, bit, flip] <;> bv_decide

private theorem flip_left {I : Type} (y : Fin 4 → Bool) (z : I → Bool) (a : Fin 4) :
    flip (point y z) {Sum.inl a} = point (flip y {a}) z := by
  funext k
  rcases k with k | k <;> simp [point, flip]

private theorem flip_right {I : Type} (y : Fin 4 → Bool) (z : I → Bool) (i : I) :
    flip (point y z) {Sum.inr i} = point y (flip z {i}) := by
  funext k
  rcases k with k | k <;> simp [point, flip]

private theorem leftD {I : Type} {f : ((Fin 4 ⊕ I) → Bool) → Bool}
    {v : (I → Bool) → BitVec 4 → Bool}
    (rep : ∀ y z, f (point y z) = v z (index y)) (i : Fin 4) :
    ∀ y z, D f (Sum.inl i) (point y z) = dx i (v z) (index y) := by
  intro y z
  simp only [D, dx, flip_left, rep, index_flip]

private theorem read_xor (v w : BitVec 16) (p : BitVec 4) :
    decide (readAt v p ≠ readAt w p) = readAt (v ^^^ w) p := by
  unfold readAt
  bv_decide

private theorem word_four (w : BitVec 16) :
    parity w = if dx 3 (dx 2 (dx 1 (dx 0 (readAt w)))) 0 then 1 else 0 := by
  unfold parity dx readAt
  simp [bit]
  bv_decide

def a : Fin 4 → Fin 4 := ![1,0,0,0]
def b : Fin 4 → Fin 4 := ![2,2,1,1]
def c : Fin 4 → Fin 4 := ![3,3,3,2]

private theorem word_face (w : BitVec 16) (j : Fin 4) :
    parity (w &&& mask j) =
      if dx (c j) (dx (b j) (dx (a j) (readAt w))) 0 then 1 else 0 := by
  fin_cases j <;> unfold parity dx readAt <;> simp [a,b,c,bit,mask] <;> bv_decide

theorem quartic_row_data {I : Type} (f : ((Fin 4 ⊕ I) → Bool) → Bool)
    (deg : Degree 4 f)
    (monomial : ∀ x, D (D (D (D f (Sum.inl 0)) (Sum.inl 1)) (Sum.inl 2))
      (Sum.inl 3) x = true) :
    (∀ z, parity (row f z) = 1) ∧
    (∀ (i : I) (j : Fin 4) z u,
      parity ((row f (flip z {i}) ^^^ row f z) &&& mask j) =
      parity ((row f (flip u {i}) ^^^ row f u) &&& mask j)) := by
  let o : Fin 4 → Bool := fun _ => false
  have iz : index o = 0 := by simp [index, pack, o]
  constructor
  · intro z
    have e := leftD (leftD (leftD (leftD (represents f) 0) 1) 2) 3 o z
    have hit := e.symm.trans (monomial (point o z))
    rw [iz] at hit
    rw [word_four, hit]
    rfl
  · intro i j z u
    have rightRep : ∀ y t, D f (Sum.inr i) (point y t) =
        readAt (row f (flip t {i}) ^^^ row f t) (index y) := by
      intro y t
      simp only [D, flip_right, represents, read_xor]
    let k := D (D (D (D f (Sum.inr i)) (Sum.inl (a j))) (Sum.inl (b j))) (Sum.inl (c j))
    have ev (t : I → Bool) : k (point o t) =
        dx (c j) (dx (b j) (dx (a j) (readAt (row f (flip t {i}) ^^^ row f t)))) 0 := by
      simpa only [iz] using leftD (leftD (leftD rightRep (a j)) (b j)) (c j) o t
    have eq : k (point o z) = k (point o u) :=
      deg (Sum.inr i) (Sum.inl (a j)) (Sum.inl (b j)) (Sum.inl (c j)) _ _
    rw [ev z, ev u] at eq
    simp only [word_face, eq]

def chart (I : Type) : ((I → Bool) × Fin 16) ≃ ((Fin 4 ⊕ I) → Bool) where
  toFun t := point (unpack ⟨t.2⟩) t.1
  invFun u := (fun i => u (.inr i), (index (fun i => u (.inl i))).toFin)
  left_inv t := by
    rcases t with ⟨z,p⟩
    apply Prod.ext
    · rfl
    · exact congrArg BitVec.toFin (index_unpack ⟨p⟩)
  right_inv u := by
    funext j
    rcases j with i | i
    · exact congrFun (unpack_index (fun k => u (.inl k))) i
    · rfl

def edges (w : BitVec 16) (i : Fin 4) :=
  (w ^^^ (w >>> stride i)) &&& mask i

def pop (w : BitVec 16) : BitVec 16 :=
  let x := w - ((w >>> 1) &&& 0x5555)
  let x := (x &&& 0x3333) + ((x >>> 2) &&& 0x3333)
  let x := (x + (x >>> 4)) &&& 0x0f0f
  (x + (x >>> 8)) &&& 0x001f

def charge (b : Bool) : ℕ := if b then 1 else 0
def tick (b : Bool) : BitVec 16 := if b then 1 else 0

private theorem word_sum (w : BitVec 16) (i : Fin 4) :
    (∑ p : Fin 16, tick (dx i (readAt w) ⟨p⟩)) = 2 * pop (edges w i) := by
  fin_cases i <;>
    simp [Fin.sum_univ_succ, tick, dx, readAt, bit, pop, edges, mask, stride] <;>
    bv_decide

private theorem cast_sum {A : Type} (s : Finset A) (v : A → Bool) :
    BitVec.ofNat 16 (∑ p ∈ s, charge (v p)) = ∑ p ∈ s, tick (v p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.sum_insert hp, Finset.sum_insert hp, BitVec.ofNat_add, ih]
    cases v p <;> rfl

private theorem word_count (w : BitVec 16) (i : Fin 4) :
    (∑ p : Fin 16, charge (dx i (readAt w) ⟨p⟩)) = 2 * (pop (edges w i)).toNat := by
  let v (p : Fin 16) := dx i (readAt w) ⟨p⟩
  have small : (∑ p, charge (v p)) ≤ 16 := by
    calc
      _ ≤ ∑ _p : Fin 16, 1 := Finset.sum_le_sum fun p _ => by cases v p <;> decide
      _ = _ := by simp
  have bound (u : BitVec 16) : pop u ≤ (16 : BitVec 16) := by unfold pop; bv_decide
  have small' : (pop (edges w i)).toNat ≤ 16 := bound _
  have eq := congrArg BitVec.toNat ((cast_sum Finset.univ v).trans (word_sum w i))
  change (∑ p, charge (v p)) % 65536 = (2 * (pop (edges w i)).toNat) % 65536 at eq
  change (∑ p, charge (v p)) = _
  omega

theorem derivative_count {I : Type} [Fintype I] (f : ((Fin 4 ⊕ I) → Bool) → Bool)
    (i : Fin 4) :
    (Finset.univ.filter fun x => f (flip x {Sum.inl i}) ≠ f x).card =
      2 * ∑ z, (pop (edges (row f z) i)).toNat := by
  classical
  let v := D f (Sum.inl i)
  have ind : (∑ x, charge (v x)) =
      (Finset.univ.filter fun x => f (flip x {Sum.inl i}) ≠ f x).card := by
    simp only [charge, v, D, decide_eq_true_eq]
    rw [← Finset.sum_filter]
    simp
  rw [← ind]
  calc
    _ = ∑ t : (I → Bool) × Fin 16, charge (v (chart I t)) :=
      ((chart I).sum_comp (fun x => charge (v x))).symm
    _ = ∑ z, ∑ p : Fin 16, charge (dx i (readAt (row f z)) ⟨p⟩) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro p _
      change charge (D f (Sum.inl i) (point (unpack ⟨p⟩) z)) = _
      rw [leftD (represents f) i, index_unpack]
    _ = _ := by simp only [word_count, Finset.mul_sum]

def single (w : BitVec 16) : Prop := w ≠ 0 ∧ w &&& (w-1) = 0

private theorem pop_low (w : BitVec 16) (hn : w ≠ 0) : (1 : BitVec 16) ≤ pop w := by
  unfold pop
  bv_decide

private theorem pop_high (w : BitVec 16) (hn : w &&& (w-1) ≠ 0) :
    (1 : BitVec 16) < pop w := by
  unfold pop
  bv_decide

def face (w : BitVec 16) (i : Fin 4) : Bool := parity (w &&& mask i) == 0

def background (w : BitVec 16) : Bool :=
  let v := w &&& 7
  (v == 3) || (v == 5) || (v == 6) || (v == 7)

private theorem odd_cross (w : BitVec 16) (odd : parity w = 1) (i : Fin 4) :
    edges w i ≠ 0 := by
  unfold parity at odd
  fin_cases i <;> unfold edges <;> simp [mask, stride] <;> bv_decide

private theorem tight_read (w : BitVec 16) (p : BitVec 4)
    (ht : ∀ i, single (edges w i)) :
    readAt w p = if p = index (face w) then !(background w) else background w := by
  have h0 := ht 0
  have h1 := ht 1
  have h2 := ht 2
  have h3 := ht 3
  clear ht
  simp [single, edges, stride, mask] at h0 h1 h2 h3
  unfold readAt index pack face parity background
  simp [mask]
  bv_decide

theorem rows_of_regular {Z : Type} [Fintype Z] (r : Z → BitVec 16)
    (odd : ∀ z, parity (r z) = 1)
    (regular : ∀ i, (∑ z, (pop (edges (r z) i)).toNat) ≤ Fintype.card Z) :
    ∀ y z, readAt (r z) (index y) =
      if y = face (r z) then !(background (r z)) else background (r z) := by
  classical
  have low (z : Z) (i : Fin 4) : 1 ≤ (pop (edges (r z) i)).toNat :=
    pop_low _ (odd_cross _ (odd z) i)
  have tight (z : Z) (i : Fin 4) : single (edges (r z) i) := by
    refine ⟨odd_cross _ (odd z) i, ?_⟩
    by_contra hn
    have big : 1 < (pop (edges (r z) i)).toNat := pop_high _ hn
    have lt := Finset.sum_lt_sum
      (s := (Finset.univ : Finset Z)) (f := fun _ => 1)
      (g := fun u => (pop (edges (r u) i)).toNat) (fun u _ => low u i)
      ⟨z, Finset.mem_univ _, big⟩
    have opp := regular i
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at lt
    omega
  have inj : Function.Injective index := Function.LeftInverse.injective unpack_index
  intro y z
  simpa only [inj.eq_iff] using tight_read (r z) (index y) (tight z)

private theorem face_eq_iff (w v : BitVec 16) (j : Fin 4) :
    face w j = face v j ↔ parity ((w ^^^ v) &&& mask j) = 0 := by
  generalize he : mask j = m
  unfold face
  rw [he]
  unfold parity
  bv_decide

theorem parallel_of_fourth_differences {I : Type} (r : (I → Bool) → BitVec 16)
    (fourth : ∀ (i : I) (j : Fin 4) z u,
      parity ((r (flip z {i}) ^^^ r z) &&& mask j) =
      parity ((r (flip u {i}) ^^^ r u) &&& mask j)) :
    ∀ i z u, face (r (flip z {i})) = face (r z) ↔
      face (r (flip u {i})) = face (r u) := by
  intro i z u
  have eq (j : Fin 4) :
      face (r (flip z {i})) j = face (r z) j ↔
      face (r (flip u {i})) j = face (r u) j := by
    rw [face_eq_iff, face_eq_iff, fourth i j z u]
  exact ⟨fun h => funext fun j => (eq j).mp (congrFun h j),
    fun h => funext fun j => (eq j).mpr (congrFun h j)⟩

private theorem flip_ne {I : Type} (x : I → Bool) (i : I) : flip x {i} ≠ x := by
  intro he
  have hc := congrFun he i
  cases hx : x i <;> simp [flip, hx] at hc

private theorem cap {J : Type} [Fintype J] (f : (J → Bool) → Bool)
    (x : J → Bool) (B : Finset J) (hb : ∀ i ∈ B, f (flip x {i}) ≠ f x) :
    B.card ≤ sensitivity f := by
  classical
  calc
    _ ≤ sensitivityAt f x := Finset.card_le_card (by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb i hi⟩)
    _ ≤ sensitivity f := Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ _)

-- Regularity is stated on the original function: the whole cube has
-- 16 times as many vertices as there are exterior assignments.
theorem dimension_of_regular_quartet {I : Type} [Fintype I]
    (f : ((Fin 4 ⊕ I) → Bool) → Bool) (hs : sensitivity f ≤ 4)
    (deg : Degree 4 f)
    (monomial : ∀ x, D (D (D (D f (Sum.inl 0)) (Sum.inl 1)) (Sum.inl 2))
      (Sum.inl 3) x = true)
    (regular : ∀ i : Fin 4, (Finset.univ.filter fun x =>
      f (flip x {Sum.inl i}) ≠ f x).card ≤ 2 * Fintype.card (I → Bool))
    (active : ∀ i : I, ∃ z y, f (point y (flip z {i})) ≠ f (point y z)) :
    Fintype.card I ≤ 4 := by
  classical
  obtain ⟨odd, fourth⟩ := quartic_row_data f deg monomial
  have budget (i : Fin 4) :
      (∑ z, (pop (edges (row f z) i)).toNat) ≤ Fintype.card (I → Bool) := by
    have h := regular i
    rw [derivative_count f i] at h
    omega
  let g := fun z => face (row f z)
  let h := fun z => background (row f z)
  have shape (y z) : f (point y z) = if y = g z then !(h z) else h z :=
    (represents f y z).trans (rows_of_regular (row f) odd budget y z)
  have parallel : ∀ i z u, g (flip z {i}) = g z ↔ g (flip u {i}) = g u :=
    parallel_of_fourth_differences (row f) fourth
  let L : Fin 4 ↪ (Fin 4 ⊕ I) := ⟨Sum.inl, fun _ _ e => Sum.inl.inj e⟩
  let R : I ↪ (Fin 4 ⊕ I) := ⟨Sum.inr, fun _ _ e => Sum.inr.inj e⟩
  have sat (z : I → Bool) (i : I) :
      f (point (g z) (flip z {i})) = f (point (g z) z) := by
    by_contra hn
    have miss : R i ∉ Finset.univ.map L := by
      intro hin
      obtain ⟨j, _, e⟩ := Finset.mem_map.mp hin
      change Sum.inl j = Sum.inr i at e
      cases e
    have too := (cap f (point (g z) z) (insert (R i) (Finset.univ.map L)) (by
      intro j hj
      rcases Finset.mem_insert.mp hj with e | hj
      · subst j
        change f (flip (point (g z) z) {Sum.inr i}) ≠ _
        rwa [flip_right]
      · obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hj
        change f (flip (point (g z) z) {Sum.inl k}) ≠ _
        rw [flip_left]
        simp [shape, flip_ne (g z) k])).trans hs
    simp [miss] at too
  have same (z : I → Bool) (i : I) (e : g (flip z {i}) = g z) :
      h (flip z {i}) = h z := by
    simpa [shape, e] using sat z i
  have move (z : I → Bool) (i : I) : g (flip z {i}) ≠ g z := by
    intro e
    obtain ⟨u, y, hu⟩ := active i
    have eu := (parallel i z u).mp e
    exact hu (by simp only [shape, eu, same u i eu])
  have opposite (z : I → Bool) (i : I) : h (flip z {i}) = !(h z) := by
    simpa [shape, (move z i).symm] using sat z i
  by_contra! hn
  have h5 : 5 ≤ (Finset.univ : Finset I).card := by
    rw [Finset.card_univ]
    omega
  obtain ⟨T, _, hT⟩ := Finset.exists_subset_card_eq h5
  let z : I → Bool := fun _ => false
  let V := insert (g z) (T.image fun i => g (flip z {i}))
  have im : (T.image fun i => g (flip z {i})).card ≤ T.card := Finset.card_image_le
  have small : V.card ≤ 6 := by
    have ins := Finset.card_insert_le (g z) (T.image fun i => g (flip z {i}))
    change (insert (g z) (T.image fun i => g (flip z {i}))).card ≤ 6
    omega
  obtain ⟨y, hy⟩ : ∃ y : Fin 4 → Bool, y ∉ V := by
    by_contra! cover
    have hc := Finset.card_le_card (show Finset.univ ⊆ V from fun j _ => cover j)
    have size : (Finset.univ : Finset (Fin 4 → Bool)).card = 16 := by simp
    omega
  have base : y ≠ g z := by
    rintro rfl
    exact hy (Finset.mem_insert_self _ _)
  have too := (cap f (point y z) (T.map R) (by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    have far : y ≠ g (flip z {i}) := by
      rintro rfl
      exact hy (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi))
    change f (flip (point y z) {Sum.inr i}) ≠ _
    rw [flip_right]
    simp [shape, far, base, opposite z i])).trans hs
  simp [hT] at too

end RegularQuartet



end Problem

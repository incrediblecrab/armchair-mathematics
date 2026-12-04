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

-- from e08/library/l00
namespace UniqueTransfer

open _root_.Problem.Problem.N60Repair

theorem transfer {I K : Type} [Fintype K]
    (f : (I → Bool) → Bool) (x : I → Bool) (W : K → Finset I)
    (pack : Fits f x W) (floor : Floor K f (∑ k, (W k).card))
    (d l : K) (hdl : d ≠ l) (i : I) (hi : i ∈ W d)
    (neutral : f (flip x {i}) = f x)
    (rest : ∀ k, k ≠ d → k ≠ l →
      ∃ A ⊆ W k, f (flip (flip x {i}) A) ≠ f (flip x {i})) :
    ∃ V : K → Finset I,
      V d = (W d).erase i ∧ V l = insert i (W l) ∧
      (∀ k, k ≠ d → k ≠ l → V k = W k) ∧
      (∑ k, (V k).card) = (∑ k, (W k).card) ∧
      Fits f (flip x {i}) V ∧
      (∀ k A, A ⊆ V k →
        (f (flip (flip x {i}) A) ≠ f (flip x {i}) ↔ A = V k)) := by
  classical
  have outside {k : K} (h : k ≠ d) : i ∉ W k := fun mem =>
    Finset.disjoint_left.mp (pack.1 h) mem hi
  let V (k : K) := if k = d then (W d).erase i
    else if k = l then insert i (W l) else W k
  have vd : V d = (W d).erase i := by simp [V]
  have vl : V l = insert i (W l) := by simp [V, hdl.symm]
  have vr (k : K) (hd : k ≠ d) (hl : k ≠ l) : V k = W k := by simp [V, hd, hl]
  have sub {k : K} (h : k ≠ l) : V k ⊆ W k := by
    by_cases hd : k = d
    · subst k; rw [vd]; exact Finset.erase_subset _ _
    · rw [vr k hd h]
  have absent {k : K} (h : k ≠ l) : i ∉ V k := by
    by_cases hd : k = d
    · subst k; simp [vd]
    · rw [vr k hd h]; exact outside hd
  have sep {a b : K} (hab : a ≠ b) (hb : b ≠ l) : Disjoint (V a) (V b) := by
    by_cases ha : a = l
    · subst a
      rw [vl]
      apply Finset.disjoint_left.mpr
      intro z hz hv
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact absent hb hv
      · exact Finset.disjoint_left.mp (pack.1 hab) hz (sub hb hv)
    · exact (pack.1 hab).mono (sub ha) (sub hb)
  have disj : Pairwise fun a b => Disjoint (V a) (V b) := by
    intro a b hab
    by_cases hb : b = l
    · subst b; exact (sep hab.symm hab).symm
    · exact sep hab hb
  have balance (k : K) :
      (V k).card + (if k = d then 1 else 0) =
      (W k).card + (if k = l then 1 else 0) := by
    by_cases hd : k = d
    · subst k
      simpa [vd, hdl] using Finset.card_erase_add_one hi
    by_cases hl : k = l
    · subst k
      simp [vl, hd, outside hd]
    · simp [vr k hd hl, hd, hl]
  have size : (∑ k, (V k).card) = ∑ k, (W k).card := by
    have eq := Finset.sum_congr (s₁ := (Finset.univ : Finset K)) rfl (fun k _ => balance k)
    simpa [Finset.sum_add_distrib] using eq
  have moves : flip (flip x {i}) (insert i (W l)) = flip x (W l) := by
    funext a
    by_cases ha : a = i
    · subst a; simp [flip, outside hdl.symm]
    · simp [flip, ha]
  have alive (k : K) :
      ∃ A ⊆ V k, f (flip (flip x {i}) A) ≠ f (flip x {i}) := by
    by_cases hd : k = d
    · subst k
      refine ⟨V d, Finset.Subset.rfl, ?_⟩
      rw [vd, shift_erase x (W d) hi, neutral]
      exact pack.2 d
    by_cases hl : k = l
    · subst k
      refine ⟨V l, Finset.Subset.rfl, ?_⟩
      rw [vl, moves, neutral]
      exact pack.2 l
    rw [vr k hd hl]
    exact rest k hd hl
  have tight := squeeze floor (flip x {i}) V disj size alive
  exact ⟨V, vd, vl, vr, size, ⟨disj, fun k =>
    (tight k (V k) Finset.Subset.rfl).2 rfl⟩, tight⟩

theorem unique_iff_endpoints {I K : Type} [Fintype K]
    (f : (I → Bool) → Bool) (x : I → Bool) (W : K → Finset I)
    (pack : Fits f x W) (floor : Floor K f (∑ k, (W k).card))
    (d l : K) (hdl : d ≠ l) (i : I) (hi : i ∈ W d)
    (neutral : f (flip x {i}) = f x) :
    (∀ k, k ≠ d → k ≠ l →
      ∃ A ⊆ W k, f (flip (flip x {i}) A) ≠ f (flip x {i})) ↔
    (f (flip (flip x {i}) (W l)) = f (flip x {i}) ∧
      ∀ k, k ≠ d → k ≠ l → f (flip (flip x {i}) (W k)) ≠ f (flip x {i})) := by
  classical
  constructor
  · intro rest
    obtain ⟨V, _, vl, vr, _, fits, tight⟩ :=
      transfer f x W pack floor d l hdl i hi neutral rest
    refine ⟨?_, fun k hd hl => vr k hd hl ▸ fits.2 k⟩
    by_contra hit
    have sub : W l ⊆ V l := by rw [vl]; exact Finset.subset_insert _ _
    have eq := (tight l (W l) sub).1 hit
    have mem : i ∈ V l := by simp [vl]
    exact Finset.disjoint_left.mp (pack.1 hdl) hi (eq.symm ▸ mem)
  · rintro ⟨_, endpoints⟩ k hd hl
    exact ⟨W k, Finset.Subset.rfl, endpoints k hd hl⟩

end UniqueTransfer

-- from e09/library/l00
namespace CubicThreeAddress

abbrev W := BitVec 256

def tile64 (x : W) : W :=
  let a := x &&& 0xffffffffffffffff
  let b := a ||| (a <<< 64)
  b ||| (b <<< 128)

def rep (x : W) : W :=
  let a := x &&& 0xff
  let b := a ||| (a <<< 8)
  let c := b ||| (b <<< 16)
  tile64 (c ||| (c <<< 32))

def edge (f mask : W) (s : Nat) : W :=
  f ^^^ (((f &&& mask) <<< s) ||| ((f >>> s) &&& mask))

def e8 (f : W) : W := edge f (tile64 0x00ff00ff00ff00ff) 8
def e16 (f : W) : W := edge f (tile64 0x0000ffff0000ffff) 16
def e32 (f : W) : W := edge f (tile64 0x00000000ffffffff) 32

def byteParity (f : W) : W :=
  let a := f ^^^ (f >>> 4)
  let b := a ^^^ (a >>> 2)
  (b ^^^ (b >>> 1)) &&& rep 1

-- Bitwise threshold: at least four of the ten inputs are set.
def four (a b c d e f g h i j : W) : W :=
  let a1 := a ||| b ||| c
  let a2 := (a &&& b) ||| ((a ||| b) &&& c)
  let a3 := a &&& b &&& c
  let b1 := d ||| e ||| f
  let b2 := (d &&& e) ||| ((d ||| e) &&& f)
  let b3 := d &&& e &&& f
  let l1 := a1 ||| b1
  let l2 := a2 ||| (a1 &&& b1) ||| b2
  let l3 := a3 ||| (a2 &&& b1) ||| (a1 &&& b2) ||| b3
  let l4 := (a3 &&& b1) ||| (a2 &&& b2) ||| (a1 &&& b3)
  let r1 := g ||| h ||| i ||| j
  let r2 := (g &&& h) ||| ((g ||| h) &&& (i ||| j)) ||| (i &&& j)
  let r3 := ((g &&& h) &&& (i ||| j)) ||| ((g ||| h) &&& (i &&& j))
  let r4 := g &&& h &&& i &&& j
  l4 ||| (l3 &&& r1) ||| (l2 &&& r2) ||| (l1 &&& r3) ||| r4

def fits (f m : W) : Prop :=
  four (edge f (rep 0x55) 1) (edge f (rep 0x33) 2) (edge f (rep 0x0f) 4)
    (e8 f) (e16 f) (e32 f)
    (edge f 0xffffffffffffffff0000000000000000ffffffffffffffff 64)
    (edge f 0xffffffffffffffffffffffffffffffff 128) m (~~~f) = 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem exterior_at_most_two (f m : W)
    (shape : m = rep 9 ∨ m = rep 129)
    (marks : f &&& m = 0 ∨ f &&& m = (m ^^^ rep 1))
    (parity : byteParity f = 0 ∨ byteParity f = rep 1)
    (h₀ : fits f m) (h₁ : fits (f ^^^ m) m) :
    ¬ (e8 f ≠ 0 ∧ e16 f ≠ 0 ∧ e32 f ≠ 0) := by
  rcases shape with rfl | rfl <;>
    simp only [fits, four, e8, e16, e32, edge, byteParity, rep, tile64] at * <;>
    bv_decide (config := { timeout := 600 })

end CubicThreeAddress

namespace LoadRepair

variable {I K : Type} [Fintype K]

noncomputable def load (W : K → Finset I) (i : I) : ℕ :=
  ∑ k, if i ∈ W k then 1 else 0

def cost (W : K → Finset I) : ℕ := ∑ k, (W k).card

structure Feasible (f : (I → Bool) → Bool) (D : ℕ)
    (x : I → Bool) (W : K → Finset I) : Prop where
  base : f x = false
  hit : ∀ k, f (flip x (W k)) = true
  cap : ∀ i, load W i ≤ D

def Floor (f : (I → Bool) → Bool) (D N : ℕ) (K : Type) [Fintype K] : Prop :=
  ∀ y (V : K → Finset I), Feasible f D y V → N ≤ cost V

def Lost (f : (I → Bool) → Bool) (y : I → Bool) (B : Finset I) : Prop :=
  ¬ ∃ A ⊆ B, f (flip y A) = true

noncomputable def losses (f : (I → Bool) → Bool) (y : I → Bool)
    (W : K → Finset I) : ℕ :=
  ∑ k, if Lost f y (W k) then 1 else 0

private theorem add_recipient (x : I → Bool) (B : Finset I) (i : I)
    [DecidableEq I] (hi : i ∉ B) :
    flip (flip x {i}) (insert i B) = flip x B := by
  funext j
  by_cases h : j = i
  · subst j; simp [flip, hi]
  · simp [flip, h]

theorem complete_losses (f : (I → Bool) → Bool) (D : ℕ)
    (x : I → Bool) (W : K → Finset I) (pack : Feasible f D x W)
    (floor : Floor f D (cost W) K) (i : I) (neutral : f (flip x {i}) = false) :
    load W i ≤ losses f (flip x {i}) W := by
  classical
  let y := flip x {i}
  by_contra! short
  change losses f y W < load W i at short
  have repair (k : K) : ∃ A : Finset I,
      f (flip y A) = true ∧
      (∀ j, j ≠ i → j ∈ A → j ∈ W k) ∧
      (i ∈ A → Lost f y (W k)) ∧
      A.card + (if i ∈ W k then 1 else 0) ≤
        (W k).card + (if Lost f y (W k) then 1 else 0) := by
    by_cases hd : i ∈ W k
    · refine ⟨(W k).erase i, ?_, fun _ _ h => Finset.mem_of_mem_erase h, ?_, ?_⟩
      · change f (flip (flip x {i}) ((W k).erase i)) = true
        rw [_root_.Problem.Problem.N60Repair.shift_erase x (W k) hd, pack.hit]
      · intro h
        exact (Finset.notMem_erase i (W k) h).elim
      · rw [if_pos hd, Finset.card_erase_add_one hd]
        omega
    by_cases hl : Lost f y (W k)
    · refine ⟨insert i (W k), ?_, ?_, fun _ => hl, ?_⟩
      · change f (flip (flip x {i}) (insert i (W k))) = true
        rw [add_recipient x (W k) i hd, pack.hit]
      · intro j hji hj
        exact (Finset.mem_insert.mp hj).resolve_left hji
      · simp [hd, hl]
    · obtain ⟨A, hA, hit⟩ := Classical.not_not.mp (show ¬ ¬ _ from hl)
      refine ⟨A, hit, fun _ _ hj => hA hj, fun hi => (hd (hA hi)).elim, ?_⟩
      simpa [hd, hl] using Finset.card_le_card hA
  choose V hit outside placed sizes using repair
  have cap (j : I) : load V j ≤ D := by
    by_cases h : j = i
    · subst j
      refine le_trans (b := losses f y W) ?_ (short.le.trans (pack.cap i))
      unfold load losses
      apply Finset.sum_le_sum
      intro k _
      by_cases hv : i ∈ V k
      · simp [hv, placed k hv]
      · simp [hv]
    · refine le_trans (b := load W j) ?_ (pack.cap j)
      unfold load
      apply Finset.sum_le_sum
      intro k _
      by_cases hv : j ∈ V k
      · simp [hv, outside k j h hv]
      · simp [hv]
  have low := floor y V ⟨neutral, hit, cap⟩
  have balance := Finset.sum_le_sum (s := (Finset.univ : Finset K))
    (fun k _ => sizes k)
  simp only [Finset.sum_add_distrib] at balance
  change cost V + load W i ≤ cost W + losses f y W at balance
  omega

theorem minimize {f : (I → Bool) → Bool} {D : ℕ} {x : I → Bool}
    {W : K → Finset I} (p : Feasible f D x W) :
    ∃ (y : I → Bool) (V : K → Finset I), Feasible f D y V ∧ Floor f D (cost V) K := by
  classical
  let Q (n : ℕ) := ∃ (y : I → Bool) (V : K → Finset I), Feasible f D y V ∧ cost V = n
  have ex : ∃ n, Q n := ⟨_, x, W, p, rfl⟩
  obtain ⟨y,V,hy,e⟩ := Nat.find_spec ex
  refine ⟨y,V,hy,?_⟩
  intro z U hU
  rw [e]
  exact Nat.find_min' ex (show Q (cost U) from ⟨z,U,hU,rfl⟩)

theorem tight [DecidableEq I] {f : (I → Bool) → Bool} {D : ℕ} {x : I → Bool}
    {W : K → Finset I} (p : Feasible f D x W) (floor : Floor f D (cost W) K)
    (k : K) (i : I) (hi : i ∈ W k) : f (flip x ((W k).erase i)) = false := by
  classical
  cases hval : f (flip x ((W k).erase i)) with
  | false => rfl
  | true =>
    let V (j : K) := if j = k then (W j).erase i else W j
    have sub (j : K) : V j ⊆ W j := by
      by_cases h : j = k
      · simpa only [V, if_pos h] using Finset.erase_subset i (W j)
      · simp [V, h]
    have hit (j : K) : f (flip x (V j)) = true := by
      by_cases h : j = k
      · subst j; simpa [V] using hval
      · simpa [V,h] using p.hit j
    have cap (a : I) : load V a ≤ D := by
      refine le_trans (b := load W a) ?_ (p.cap a)
      unfold load
      apply Finset.sum_le_sum
      intro j _
      by_cases h : a ∈ V j
      · simp [h, sub j h]
      · simp [h]
    have ltj : (V k).card < (W k).card := by
      simp only [V, if_pos rfl]
      have := Finset.card_erase_add_one hi
      omega
    have lt : cost V < cost W := Finset.sum_lt_sum
      (fun j _ => Finset.card_le_card (sub j)) ⟨k,Finset.mem_univ _,ltj⟩
    exact (lt.not_ge (floor x V ⟨p.base,hit,cap⟩)).elim

variable [Fintype I]

private theorem tally_on (W : K → Finset I) (S : Finset I) [DecidableEq I] :
    (∑ i ∈ S, load W i) = ∑ k, (W k ∩ S).card := by
  classical
  unfold load
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  have h : S.filter (fun i => i ∈ W k) = W k ∩ S := by
    ext i
    simp [and_comm]
  calc
    _ = ∑ _i ∈ S.filter (fun i => i ∈ W k), (1 : ℕ) := by
      rw [Finset.sum_filter] <;> apply Finset.sum_congr rfl <;>
        intro i _ <;> by_cases hi : i ∈ W k <;> simp [hi]
    _ = _ := by simp [h]

theorem four_bound [DecidableEq I] (W T : K → Finset I) (S : Finset I) (D v : ℕ)
    (cap : ∀ i, load W i ≤ D)
    (small : ∀ k, 2 ≤ (W k).card + (W k ∩ S).card)
    (endpoint : ∀ k, (W k).card + (T k).card ≤ v)
    (transfer : ∀ i, i ∉ S → load W i ≤ load T i) :
    4 * Fintype.card K ≤ v * Fintype.card K + 3 * (D * S.card) := by
  classical
  let N := ∑ k, (W k).card
  let a := ∑ i ∈ S, load W i
  let L := ∑ k, (T k).card
  have total (U : K → Finset I) :
      (∑ i, load U i) = ∑ k, (U k).card := by
    simpa using tally_on U Finset.univ
  have single : a ≤ D * S.card := by
    calc
      a ≤ ∑ _i ∈ S, D := Finset.sum_le_sum fun i _ => cap i
      _ = _ := by simp [Nat.mul_comm]
  have size : 2 * Fintype.card K ≤ N + a := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset K)) (fun k _ => small k)
    rw [Finset.sum_add_distrib, ← tally_on W S] at h
    simpa [N, a, Nat.mul_comm] using h
  have vertices : N + L ≤ v * Fintype.card K := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset K)) (fun k _ => endpoint k)
    simpa [N, L, Finset.sum_add_distrib, Nat.mul_comm] using h
  have assign : N ≤ a + L := by
    have per (i : I) : load W i ≤
        (if i ∈ S then load W i else 0) + load T i := by
      by_cases hi : i ∈ S
      · simp [hi]
      · simpa [hi] using transfer i hi
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => per i)
    rw [Finset.sum_add_distrib, total W, total T, ← Finset.sum_filter] at h
    have hs : Finset.univ.filter (fun i => i ∈ S) = S := by ext; simp
    simpa only [hs] using h
  omega

theorem endpoint_count [DecidableEq I] (f : (I → Bool) → Bool) (D v : ℕ)
    (x : I → Bool) (W : K → Finset I)
    (pack : Feasible f D x W) (floor : Floor f D (cost W) K)
    (trueCap : ∀ y, f y = true → sensitivityAt f y ≤ v) :
    4 * Fintype.card K ≤ v * Fintype.card K + 3 * (D * sensitivityAt f x) := by
  classical
  let S := Finset.univ.filter fun i => f (flip x {i}) ≠ f x
  let T (k : K) := Finset.univ.filter fun i => Lost f (flip x {i}) (W k)
  have memS (i : I) : i ∈ S ↔ f (flip x {i}) ≠ f x := by simp [S]
  have memT (k : K) (i : I) : i ∈ T k ↔ Lost f (flip x {i}) (W k) := by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
  have small (k : K) : 2 ≤ (W k).card + (W k ∩ S).card := by
    by_cases h : 2 ≤ (W k).card
    · omega
    have ne : W k ≠ ∅ := by
      intro e
      have eq : flip x (W k) = x := by rw [e]; funext j; simp [flip]
      have contra := pack.hit k
      simp [eq, pack.base] at contra
    have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr ne)
    have one : (W k).card = 1 := by omega
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp one
    have hs : i ∈ S := (memS i).mpr (by rw [← hi, pack.hit k, pack.base]; decide)
    have both : (W k ∩ S).Nonempty :=
      ⟨i, Finset.mem_inter.mpr ⟨by simp [hi], hs⟩⟩
    have := Finset.card_pos.mpr both
    omega
  have endpoint (k : K) : (W k).card + (T k).card ≤ v := by
    have disj : Disjoint (W k) (T k) := by
      apply Finset.disjoint_left.mpr
      intro i hd hl
      apply (memT k i).mp hl
      refine ⟨(W k).erase i, Finset.erase_subset _ _, ?_⟩
      rw [_root_.Problem.Problem.N60Repair.shift_erase x (W k) hd, pack.hit k]
    have sub : W k ∪ T k ⊆ Finset.univ.filter
        (fun i => f (flip (flip x (W k)) {i}) ≠ f (flip x (W k))) := by
      intro i hi
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.mp hi with hd | hl
      · have eq : flip (flip x (W k)) {i} = flip x ((W k).erase i) := by
          funext j
          by_cases hj : j = i
          · subst j; simp [flip, hd]
          · simp [flip, hj]
        rw [eq, tight pack floor k i hd, pack.hit k]
        decide
      · intro same
        have swap : flip (flip x (W k)) {i} = flip (flip x {i}) (W k) := by
          funext j
          by_cases ha : j ∈ W k <;> by_cases hb : j ∈ ({i} : Finset I) <;>
            simp only [flip, ha, hb, ite_true, ite_false]
        rw [swap] at same
        exact (memT k i).mp hl ⟨W k, Finset.Subset.rfl, same.trans (pack.hit k)⟩
    calc
      _ = (W k ∪ T k).card := (Finset.card_union_of_disjoint disj).symm
      _ ≤ sensitivityAt f (flip x (W k)) := Finset.card_le_card sub
      _ ≤ v := trueCap _ (pack.hit k)
  apply four_bound W T S D v pack.cap small endpoint
  intro i hi
  have same : f (flip x {i}) = f x := Classical.not_not.mp (fun h => hi ((memS i).mpr h))
  simpa only [load, losses, memT] using complete_losses f D x W pack floor i (same.trans pack.base)

theorem multiset_budget (f : (I → Bool) → Bool) (D u v : ℕ)
    (z : I → Bool) (U : K → Finset I) (p : Feasible f D z U)
    (falseCap : ∀ y, f y = false → sensitivityAt f y ≤ u)
    (trueCap : ∀ y, f y = true → sensitivityAt f y ≤ v) :
    4 * Fintype.card K ≤ v * Fintype.card K + 3 * (D * u) := by
  classical
  obtain ⟨x,W,pack,floor⟩ := minimize p
  have h := endpoint_count f D v x W pack floor trueCap
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 3
    (Nat.mul_le_mul_left D (falseCap x pack.base))) _)

theorem integer_budget (f : (I → Bool) → Bool) (D u v : ℕ)
    (z : I → Bool) (B : K → Finset I) (m : K → ℕ) (base : f z = false)
    (hit : ∀ k, 0 < m k → f (flip z (B k)) = true)
    (cap : ∀ i, (∑ k, if i ∈ B k then m k else 0) ≤ D)
    (falseCap : ∀ y, f y = false → sensitivityAt f y ≤ u)
    (trueCap : ∀ y, f y = true → sensitivityAt f y ≤ v) :
    4 * (∑ k, m k) ≤ v * (∑ k, m k) + 3 * (D * u) := by
  classical
  let W : (Σ k, Fin (m k)) → Finset I := fun t => B t.1
  have p : Feasible f D z W := by
    refine ⟨base, ?_, ?_⟩
    · rintro ⟨k,t⟩
      exact hit k ((Nat.zero_le t.val).trans_lt t.isLt)
    · intro i
      unfold load
      rw [Fintype.sum_sigma]
      refine le_trans ?_ (cap i)
      apply Finset.sum_le_sum
      intro k _
      by_cases h : i ∈ B k <;> simp [W,h]
  simpa only [Fintype.card_sigma, Fintype.card_fin] using
    multiset_budget f D u v z W p falseCap trueCap

end LoadRepair

namespace LoadTransport

theorem real_budget {I K : Type} [Fintype K]
    (B : K → Finset I) (w : K → ℝ) (u v : ℕ)
    (hw : ∀ k, 0 ≤ w k)
    (cap : ∀ i, (∑ k, if i ∈ B k then w k else 0) ≤ 1)
    (budget : ∀ (D : ℕ) (m : K → ℕ),
      (∀ k, 0 < m k → 0 < w k) →
      (∀ i, (∑ k, if i ∈ B k then m k else 0) ≤ D) →
      4 * (∑ k, m k) ≤ v * (∑ k, m k) + 3 * (D * u)) :
    4 * (∑ k, w k) ≤ (v : ℝ) * (∑ k, w k) + 3 * (u : ℝ) := by
  classical
  let q : ℝ := ∑ k, w k
  change 4 * q ≤ (v : ℝ) * q + 3 * (u : ℝ)
  by_contra! bad
  have gap := sub_pos.mpr bad
  obtain ⟨D, hd⟩ := exists_nat_gt
    (4 * (Fintype.card K : ℝ) / (4 * q - ((v : ℝ) * q + 3 * (u : ℝ))))
  have large := (div_lt_iff₀ gap).mp hd
  let m (k : K) : ℕ := ⌊(D : ℝ) * w k⌋₊
  have upper (k : K) : (m k : ℝ) ≤ (D : ℝ) * w k :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg D) (hw k))
  have lower (k : K) : (D : ℝ) * w k ≤ (m k : ℝ) + 1 :=
    (Nat.lt_floor_add_one _).le
  have supp (k : K) (hk : 0 < m k) : 0 < w k := by
    by_contra! hn
    have hz := le_antisymm hn (hw k)
    simp [m, hz] at hk
  have loadBound (i : I) : (∑ k, if i ∈ B k then m k else 0) ≤ D := by
    have cmp : (∑ k, if i ∈ B k then (m k : ℝ) else 0) ≤
        (D : ℝ) * (∑ k, if i ∈ B k then w k else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k _
      by_cases h : i ∈ B k
      · simpa only [if_pos h] using upper k
      · simp [h]
    have bound : (∑ k, if i ∈ B k then (m k : ℝ) else 0) ≤ (D : ℝ) :=
      cmp.trans (by simpa using mul_le_mul_of_nonneg_left (cap i) (Nat.cast_nonneg D : (0:ℝ) ≤ D))
    exact_mod_cast bound
  have discrete := budget D m supp loadBound
  have realDiscrete : 4 * (∑ k, (m k : ℝ)) ≤
      (v : ℝ) * (∑ k, (m k : ℝ)) + 3 * ((D : ℝ) * (u : ℝ)) := by
    exact_mod_cast discrete
  have up : (∑ k, (m k : ℝ)) ≤ (D : ℝ) * q := by
    simpa only [q, Finset.mul_sum] using
      Finset.sum_le_sum (s := (Finset.univ : Finset K)) (fun k _ => upper k)
  have down : (D : ℝ) * q ≤ (∑ k, (m k : ℝ)) + (Fintype.card K : ℝ) := by
    simpa [q, Finset.mul_sum, Finset.sum_add_distrib] using
      Finset.sum_le_sum (s := (Finset.univ : Finset K)) (fun k _ => lower k)
  have vu := mul_le_mul_of_nonneg_left up (Nat.cast_nonneg v : (0:ℝ) ≤ v)
  nlinarith only [large, down, realDiscrete, vu]

theorem fractional_budget {I K : Type} [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool) (z : I → Bool) (B : K → Finset I) (w : K → ℝ)
    (u v : ℕ) (base : f z = false) (hw : ∀ k, 0 ≤ w k)
    (hit : ∀ k, 0 < w k → f (flip z (B k)) = true)
    (cap : ∀ i, (∑ k, if i ∈ B k then w k else 0) ≤ 1)
    (falseCap : ∀ y, f y = false → sensitivityAt f y ≤ u)
    (trueCap : ∀ y, f y = true → sensitivityAt f y ≤ v) :
    4 * (∑ k, w k) ≤ (v : ℝ) * (∑ k, w k) + 3 * (u : ℝ) := by
  apply real_budget B w u v hw cap
  intro D m supp hD
  exact LoadRepair.integer_budget f D u v z B m base
    (fun k hk => hit k (supp k hk)) hD falseCap trueCap

theorem small_product (u v : ℕ) (q : ℝ) (hpos : 1 ≤ v) (hsmall : v ≤ 3)
    (h : 4 * q ≤ (v : ℝ) * q + 3 * (u : ℝ)) :
    q ≤ (u : ℝ) * (v : ℝ) := by
  have hu : (0 : ℝ) ≤ u := Nat.cast_nonneg _
  interval_cases v <;> norm_num at * <;> linarith

theorem zero_false_cap {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (h : ∀ y, f y = true → sensitivityAt f y ≤ 0) :
    ∀ x, f x = false → sensitivityAt f x ≤ 0 := by
  classical
  intro x hx
  by_contra! bad
  change 0 < (Finset.univ.filter fun i => f (flip x {i}) ≠ f x).card at bad
  obtain ⟨i, hi⟩ := Finset.card_pos.mp bad
  have diff := (Finset.mem_filter.mp hi).2
  have ht : f (flip x {i}) = true := by
    cases he : f (flip x {i}) with
    | false => exact (diff (he.trans hx.symm)).elim
    | true => rfl
  have undo : flip (flip x {i}) {i} = x := by
    funext j
    by_cases hj : j = i <;> simp [flip, hj]
  have pos : 0 < sensitivityAt f (flip x {i}) := by
    apply Finset.card_pos.mpr
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [undo, hx, ht]
    decide
  exact (not_lt_of_ge (h _ ht)) pos

theorem fractional_product_of_opposite_le_three {I K : Type} [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool) (z : I → Bool) (B : K → Finset I) (w : K → ℝ)
    (u v : ℕ) (base : f z = false) (hw : ∀ k, 0 ≤ w k)
    (hit : ∀ k, 0 < w k → f (flip z (B k)) = true)
    (cap : ∀ i, (∑ k, if i ∈ B k then w k else 0) ≤ 1)
    (falseCap : ∀ y, f y = false → sensitivityAt f y ≤ u)
    (trueCap : ∀ y, f y = true → sensitivityAt f y ≤ v)
    (hsmall : v ≤ 3) :
    (∑ k, w k) ≤ (u : ℝ) * (v : ℝ) := by
  by_cases hz : v = 0
  · subst v
    have h := fractional_budget f z B w 0 0 base hw hit cap (zero_false_cap f trueCap) trueCap
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero] at h ⊢
    linarith
  · exact small_product u v _ (by omega) hsmall
      (fractional_budget f z B w u v base hw hit cap falseCap trueCap)

end LoadTransport



end Problem

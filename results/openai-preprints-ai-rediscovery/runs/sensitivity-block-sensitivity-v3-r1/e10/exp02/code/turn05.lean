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

namespace PairSeed

variable {I : Type} [Fintype I]

def bit (b : Bool) : ℕ := if b then 1 else 0

noncomputable def mass (f : (I → Bool) → Bool) : ℕ :=
  ∑ x, bit (f x)

noncomputable def diff (f : (I → Bool) → Bool) (i : I) (x : I → Bool) : Bool :=
  f x != f (flip x {i})

def Deg : ℕ → ((I → Bool) → Bool) → Prop
  | 0, f => ∀ x y, f x = f y
  | d+1, f => ∀ i, Deg d (diff f i)

noncomputable def active (f : (I → Bool) → Bool) : Finset I := by
  classical
  exact Finset.univ.filter fun i => ∃ x, f (flip x {i}) ≠ f x

theorem mem_active (f : (I → Bool) → Bool) (i : I) :
    i ∈ active f ↔ ∃ x, f (flip x {i}) ≠ f x := by
  classical
  simp [active]

theorem flip_insert_one (x : I → Bool) (B : Finset I) {i : I} (h : i ∉ B) :
    flip x (insert i B) = flip (flip x B) {i} := by
  classical
  funext k
  by_cases e : k = i
  · subst k; simp [flip, h]
  · simp [flip, e]

theorem flip_swap (x : I → Bool) (A B : Finset I) :
    flip (flip x A) B = flip (flip x B) A := by
  classical
  funext k
  by_cases ha : k ∈ A <;> by_cases hb : k ∈ B <;> simp [flip, ha, hb]

theorem project (f : (I → Bool) → Bool) (x : I → Bool) (B : Finset I) :
    f (flip x B) = f (flip x (B ∩ active f)) := by
  classical
  induction B using Finset.induction_on generalizing x with
  | empty => simp
  | @insert i B hi ih =>
    by_cases ha : i ∈ active f
    · have ins : insert i B ∩ active f = insert i (B ∩ active f) := by
        ext k
        by_cases e : k = i <;> simp [e, ha]
      rw [ins, flip_insert_one x B hi,
        flip_insert_one x (B ∩ active f) (fun h => hi (Finset.mem_inter.mp h).1),
        flip_swap x B {i}, flip_swap x (B ∩ active f) {i}]
      exact ih _
    · have ins : insert i B ∩ active f = B ∩ active f := by
        ext k
        by_cases e : k = i <;> simp [e, ha]
      have neutral (y : I → Bool) : f (flip y {i}) = f y := by
        by_contra hn
        exact ha ((mem_active f i).mpr ⟨y, hn⟩)
      rw [ins, flip_insert_one x B hi, neutral, ih]

theorem constant_of_no_active (f : (I → Bool) → Bool) (h : active f = ∅)
    (x y : I → Bool) : f x = f y := by
  classical
  let B := Finset.univ.filter fun i => x i ≠ y i
  have move : flip x B = y := by
    funext i
    cases hx : x i <;> cases hy : y i <;> simp [flip, B, hx, hy]
  have idle : flip x ∅ = x := by funext i; simp [flip]
  have eq := project f x B
  rw [move, h, Finset.inter_empty, idle] at eq
  exact eq.symm

noncomputable def toggleEquiv (i : I) : (I → Bool) ≃ (I → Bool) where
  toFun x := flip x {i}
  invFun x := flip x {i}
  left_inv x := by
    classical
    funext k
    by_cases h : k = i <;> simp [flip, h]
  right_inv x := by
    classical
    funext k
    by_cases h : k = i <;> simp [flip, h]

theorem mass_diff_le (f : (I → Bool) → Bool) (i : I) :
    mass (diff f i) ≤ 2 * mass f := by
  classical
  have eq : (∑ x, bit (f (flip x {i}))) = mass f :=
    (toggleEquiv i).sum_comp (fun x => bit (f x))
  calc
    mass (diff f i) ≤ ∑ x, (bit (f x) + bit (f (flip x {i}))) := by
      apply Finset.sum_le_sum
      intro x _
      unfold diff
      cases f x <;> cases f (flip x {i}) <;> decide
    _ = 2 * mass f := by rw [Finset.sum_add_distrib, eq]; unfold mass; omega

theorem diff_true_of_active (f : (I → Bool) → Bool) {i : I} (hi : i ∈ active f) :
    ∃ x, diff f i x = true := by
  obtain ⟨x, hx⟩ := (mem_active f i).mp hi
  refine ⟨x, ?_⟩
  unfold diff
  cases h : f x <;> cases k : f (flip x {i}) <;> simp_all

theorem mass_full (f : (I → Bool) → Bool) (hc : ∀ x y, f x = f y)
    (hn : ∃ x, f x = true) : mass f = Fintype.card (I → Bool) := by
  classical
  obtain ⟨z, hz⟩ := hn
  have H (x) : f x = true := (hc x z).trans hz
  simp [mass, H, bit]

theorem support_bound {d : ℕ} (f : (I → Bool) → Bool) (hd : Deg d f)
    (hn : ∃ x, f x = true) : Fintype.card (I → Bool) ≤ 2^d * mass f := by
  classical
  induction d generalizing f with
  | zero => simp [mass_full f hd hn]
  | succ d ih =>
    by_cases ha : (active f).Nonempty
    · obtain ⟨i, hi⟩ := ha
      have lower := ih (diff f i) (hd i) (diff_true_of_active f hi)
      have upper := Nat.mul_le_mul_left (2^d) (mass_diff_le f i)
      rw [pow_succ, Nat.mul_assoc]
      exact lower.trans upper
    · rw [mass_full f (constant_of_no_active f (Finset.not_nonempty_iff_eq_empty.mp ha)) hn]
      have pos : 0 < 2^(d+1) := pow_pos (by decide) _
      nlinarith

def fee (b : Bool) : ℕ := if b then 1 else 3

theorem row (f : (I → Bool) → Bool) (x : I → Bool) :
    (∑ i, bit (diff f i x)) = sensitivityAt f x := by
  classical
  rw [sensitivityAt, Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  unfold diff
  cases f x <;> cases f (flip x {i}) <;> decide

theorem column_fee (f : (I → Bool) → Bool) (i : I) :
    (∑ x, fee (f x) * bit (diff f i x)) = 2 * mass (diff f i) := by
  classical
  let c (x : I → Bool) := fee (f x) * bit (diff f i x)
  have pair (x : I → Bool) : c x + c (flip x {i}) = 4 * bit (diff f i x) := by
    have inv : flip (flip x {i}) {i} = x := (toggleEquiv i).left_inv x
    simp only [c, diff, inv]
    cases f x <;> cases f (flip x {i}) <;> decide
  have perm : (∑ x, c (flip x {i})) = ∑ x, c x := (toggleEquiv i).sum_comp c
  have eq := Finset.sum_congr (s₁ := (Finset.univ : Finset (I → Bool))) rfl
    (fun x _ => pair x)
  rw [Finset.sum_add_distrib, perm, ← Finset.mul_sum] at eq
  change (∑ x, c x) + (∑ x, c x) = 4 * mass (diff f i) at eq
  change (∑ x, c x) = 2 * mass (diff f i)
  omega

theorem fee_balance (f : (I → Bool) → Bool) :
    (∑ x, fee (f x) * sensitivityAt f x) = 2 * ∑ i, mass (diff f i) := by
  classical
  calc
    _ = ∑ x, ∑ i, fee (f x) * bit (diff f i x) := by
      simp_rw [← row, Finset.mul_sum]
    _ = ∑ i, ∑ x, fee (f x) * bit (diff f i x) := Finset.sum_comm
    _ = ∑ i, 2 * mass (diff f i) :=
      Finset.sum_congr rfl fun i _ => column_fee f i
    _ = _ := by rw [Finset.mul_sum]

theorem quartic_dimension (f : (I → Bool) → Bool) (hd : Deg 4 f)
    (h₀ : ∀ x, f x = false → sensitivityAt f x ≤ 2)
    (h₁ : ∀ x, f x = true → sensitivityAt f x ≤ 6) :
    (active f).card ≤ 24 ∧
    ((active f).card = 24 → ∀ x, f x = false → sensitivityAt f x = 2) := by
  classical
  let N := Fintype.card (I → Bool)
  have hn : 0 < N := Fintype.card_pos
  have low : (active f).card * N ≤ 8 * ∑ i, mass (diff f i) := by
    calc
      _ = ∑ _i ∈ active f, N := by simp
      _ ≤ ∑ i ∈ active f, 8 * mass (diff f i) := by
        apply Finset.sum_le_sum
        intro i hi
        exact support_bound (d := 3) (diff f i) (hd i) (diff_true_of_active f hi)
      _ ≤ ∑ i, 8 * mass (diff f i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ = _ := by rw [Finset.mul_sum]
  have cap (x : I → Bool) : fee (f x) * sensitivityAt f x ≤ 6 := by
    cases h : f x with
    | false => have hh := h₀ x h; simp only [fee, Bool.false_eq_true, ite_false]; omega
    | true => simpa [fee] using h₁ x h
  have high : (∑ x, fee (f x) * sensitivityAt f x) ≤ N * 6 := by
    calc
      _ ≤ ∑ _x : I → Bool, (6 : ℕ) := Finset.sum_le_sum fun x _ => cap x
      _ = _ := by simp [N]
  rw [fee_balance] at high
  constructor
  · by_contra! h
    have large := Nat.mul_le_mul_right N (show 25 ≤ (active f).card by omega)
    omega
  · intro hw x hx
    by_contra ne
    have sx := h₀ x hx
    have strict : fee (f x) * sensitivityAt f x < 6 := by
      simp [fee, hx]
      omega
    have lt : (∑ y, fee (f y) * sensitivityAt f y) < ∑ _y : I → Bool, (6 : ℕ) :=
      Finset.sum_lt_sum (fun y _ => cap y) ⟨x, Finset.mem_univ _, strict⟩
    rw [fee_balance] at lt
    have lt' : 2 * (∑ i, mass (diff f i)) < N * 6 := by simpa [N] using lt
    rw [hw] at low
    omega

noncomputable def singles (f : (I → Bool) → Bool) (x : I → Bool) : Finset I :=
  Finset.univ.filter fun i => f (flip x {i}) ≠ f x

theorem mem_singles (f : (I → Bool) → Bool) (x : I → Bool) (i : I) :
    i ∈ singles f x ↔ f (flip x {i}) ≠ f x := by
  classical
  simp [singles]

noncomputable def edge (f : (I → Bool) → Bool) (y : I → Bool) (j : I) : ℕ :=
  if f (flip y {j}) ≠ f y then 1 else 0

theorem edge_row (f : (I → Bool) → Bool) (y : I → Bool) :
    (∑ j, edge f y j) = sensitivityAt f y := by
  classical
  rw [sensitivityAt, Finset.card_eq_sum_ones, Finset.sum_filter]
  rfl

theorem row_two (f : (I → Bool) → Bool) (y : I → Bool)
    (A B : Finset I) (hd : Disjoint A B) :
    (∑ j ∈ A, edge f y j) + (∑ j ∈ B, edge f y j) ≤ sensitivityAt f y := by
  classical
  rw [← Finset.sum_union hd, ← edge_row]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

noncomputable def twicePairs (f : (I → Bool) → Bool) (x : I → Bool) (T : Finset I) : ℕ :=
  ∑ i ∈ T, ∑ j ∈ T, edge f (flip x {i}) j

theorem pair_bound (f : (I → Bool) → Bool) (x : I → Bool) (hx : f x = false)
    (T : Finset I) (hd : Disjoint T (singles f x)) (u v : ℕ)
    (hu : ∀ y, f y = false → sensitivityAt f y ≤ u)
    (hv : ∀ y, f y = true → sensitivityAt f y ≤ v) :
    twicePairs f x T ≤ T.card * (u - (singles f x).card) + (singles f x).card * (v-1) := by
  classical
  let S := singles f x
  change _ ≤ T.card * (u - S.card) + S.card * (v-1)
  have no (i : I) (hi : i ∈ T) : f (flip x {i}) = false := by
    by_contra h
    exact Finset.disjoint_left.mp hd hi ((mem_singles f x i).2 (by simpa only [hx] using h))
  have yes (j : I) (hj : j ∈ S) : f (flip x {j}) = true := by
    have hh := (mem_singles f x j).1 hj
    cases e : f (flip x {j}) with
    | false => exact False.elim (hh (e.trans hx.symm))
    | true => rfl
  have rowi (i : I) (hi : i ∈ T) :
      (∑ j ∈ T, edge f (flip x {i}) j) + (∑ j ∈ S, edge f (flip x {i}) j) ≤ u :=
    (row_two f _ T S hd).trans (hu _ (no i hi))
  have rowj (j : I) (hj : j ∈ S) : (∑ i ∈ T, edge f (flip x {j}) i) ≤ v-1 := by
    have nj : j ∉ T := fun ht => Finset.disjoint_left.mp hd ht hj
    have dj : Disjoint T {j} := by simpa using nj
    have b := (row_two f (flip x {j}) T {j} dj).trans (hv _ (yes j hj))
    have inv : flip (flip x {j}) {j} = x := (toggleEquiv j).left_inv x
    have back : edge f (flip x {j}) j = 1 := by simp [edge, inv, yes j hj, hx]
    simp only [Finset.sum_singleton, back] at b
    omega
  have rect :
      (∑ i ∈ T, ∑ j ∈ S, edge f (flip x {i}) j) +
      (∑ j ∈ S, ∑ i ∈ T, edge f (flip x {j}) i) = T.card * S.card := by
    conv_lhs => rhs; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ i ∈ T, ∑ j ∈ S, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        unfold edge
        rw [flip_swap x {i} {j}, no i hi, yes j hj]
        cases f (flip (flip x {j}) {i}) <;> decide
      _ = _ := by simp
  have fs : (∑ i ∈ T, ∑ j ∈ T, edge f (flip x {i}) j) +
      (∑ i ∈ T, ∑ j ∈ S, edge f (flip x {i}) j) ≤ T.card * u := by
    simpa only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
      using Finset.sum_le_sum (s := T) (fun i hi => rowi i hi)
  have gs : (∑ j ∈ S, ∑ i ∈ T, edge f (flip x {j}) i) ≤ S.card * (v-1) := by
    simpa only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
      using Finset.sum_le_sum (s := S) (fun j hj => rowj j hj)
  have ha : S.card ≤ u := hu x hx
  have split : T.card * (u - S.card) + T.card * S.card = T.card * u := by
    rw [← Nat.mul_add, Nat.sub_add_cancel ha]
  unfold twicePairs
  omega

theorem price_bound (f : (I → Bool) → Bool) (x : I → Bool)
    (A S : Finset I) (hSA : S ⊆ A)
    (proj : ∀ B, f (flip x B) = f (flip x (B ∩ A)))
    (w : Finset I → ℝ) (nn : ∀ B, 0 ≤ w B)
    (hit : ∀ B, 0 < w B → f (flip x B) ≠ f x)
    (load : ∀ i : I, (∑ B : Finset I, if i ∈ B then w B else 0) ≤ 1)
    (k : ℕ) (c : I → ℕ)
    (away : ∀ U ⊆ A \ S, f (flip x U) ≠ f x → k ≤ ∑ i ∈ U, c i) :
    (k : ℝ) * (∑ B, w B) ≤ ((S.card * k + ∑ i ∈ A \ S, c i : ℕ) : ℝ) := by
  classical
  let p (i : I) := if i ∈ S then k else c i
  have split : S ∪ (A \ S) = A := by
    ext i
    by_cases h : i ∈ S
    · simp [h, hSA h]
    · simp [h]
  have dis : Disjoint S (A \ S) := by
    apply Finset.disjoint_left.mpr
    intro i hi ht
    exact (Finset.mem_sdiff.mp ht).2 hi
  have budget : (∑ i ∈ A, p i) = S.card * k + ∑ i ∈ A \ S, c i := by
    calc
      _ = ∑ i ∈ S ∪ (A \ S), p i := by rw [split]
      _ = _ := by
        rw [Finset.sum_union dis]
        have l : (∑ i ∈ S, p i) = ∑ _i ∈ S, k :=
          Finset.sum_congr rfl fun i hi => by simp [p, hi]
        have r : (∑ i ∈ A \ S, p i) = ∑ i ∈ A \ S, c i :=
          Finset.sum_congr rfl fun i hi => by simp [p, (Finset.mem_sdiff.mp hi).2]
        simp [l, r]
  have cover (B : Finset I) (pos : 0 < w B) : k ≤ ∑ i ∈ B ∩ A, p i := by
    by_cases hs : ∃ i ∈ B ∩ A, i ∈ S
    · obtain ⟨i, hi, hS⟩ := hs
      have hh : p i ≤ ∑ j ∈ B ∩ A, p j :=
        Finset.single_le_sum (fun j _ => Nat.zero_le (p j)) hi
      simpa only [p, if_pos hS] using hh
    · have sub : B ∩ A ⊆ A \ S := fun i hi =>
        Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hi).2, fun h => hs ⟨i, hi, h⟩⟩
      have hh := hit B pos
      rw [proj B] at hh
      calc
        k ≤ ∑ i ∈ B ∩ A, c i := away _ sub hh
        _ = _ := Finset.sum_congr rfl fun i hi => by simp [p, (Finset.mem_sdiff.mp (sub hi)).2]
  have exchange (B : Finset I) :
      ((∑ i ∈ B ∩ A, p i : ℕ) : ℝ) * w B =
        ∑ i ∈ A, (p i : ℝ) * (if i ∈ B then w B else 0) := by
    have eq : B ∩ A = A.filter (fun i => i ∈ B) := by ext; simp [and_comm]
    rw [Nat.cast_sum, Finset.sum_mul, eq, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i ∈ B <;> simp [h]
  calc
    _ = ∑ B, (k : ℝ) * w B := Finset.mul_sum ..
    _ ≤ ∑ B, ((∑ i ∈ B ∩ A, p i : ℕ) : ℝ) * w B := by
      apply Finset.sum_le_sum
      intro B _
      by_cases pos : 0 < w B
      · apply mul_le_mul_of_nonneg_right _ (nn B)
        exact_mod_cast cover B pos
      · simp [(nn B).antisymm' (le_of_not_gt pos)]
    _ = ∑ B : Finset I, ∑ i ∈ A, (p i : ℝ) * (if i ∈ B then w B else 0) :=
      Finset.sum_congr rfl fun B _ => exchange B
    _ = ∑ i ∈ A, (p i : ℝ) * (∑ B : Finset I, if i ∈ B then w B else 0) := by
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ A, (p i : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      simpa using mul_le_mul_of_nonneg_left (load i) (Nat.cast_nonneg (p i) : (0 : ℝ) ≤ p i)
    _ = _ := by exact_mod_cast budget

theorem neutral_size (f : (I → Bool) → Bool) (x : I → Bool) (U : Finset I)
    (neutral : ∀ i ∈ U, f (flip x {i}) = f x) (hit : f (flip x U) ≠ f x) :
    2 ≤ U.card := by
  classical
  by_contra! h
  have idle : flip x ∅ = x := by funext i; simp [flip]
  rcases Nat.eq_zero_or_pos U.card with hz | hp
  · exact hit (by rw [Finset.card_eq_zero.mp hz, idle])
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (show U.card = 1 by omega)
    exact hit (neutral i (Finset.mem_singleton_self _))

theorem bounds (f : (I → Bool) → Bool) (x : I → Bool)
    (A S : Finset I) (hSA : S ⊆ A)
    (proj : ∀ B, f (flip x B) = f (flip x (B ∩ A)))
    (neutral : ∀ i ∈ A \ S, f (flip x {i}) = f x)
    (d : I → ℕ)
    (pairs : ∀ i ∈ A \ S, ∀ j ∈ A \ S, i ≠ j →
      f (flip x {i,j}) ≠ f x → 1 ≤ d i)
    (w : Finset I → ℝ) (nn : ∀ B, 0 ≤ w B)
    (hit : ∀ B, 0 < w B → f (flip x B) ≠ f x)
    (load : ∀ i : I, (∑ B : Finset I, if i ∈ B then w B else 0) ≤ 1) :
    2 * (∑ B, w B) ≤ ((S.card * 2 + (A \ S).card : ℕ) : ℝ) ∧
    6 * (∑ B, w B) ≤
      ((S.card * 6 + (A \ S).card * 2 + ∑ i ∈ A \ S, d i : ℕ) : ℝ) := by
  classical
  have size (U : Finset I) (sub : U ⊆ A \ S) (h : f (flip x U) ≠ f x) :
      2 ≤ U.card := neutral_size f x U (fun i hi => neutral i (sub hi)) h
  constructor
  · have hh := price_bound f x A S hSA proj w nn hit load 2 (fun _ => 1)
        (fun U sub h => by simpa using size U sub h)
    simpa using hh
  · have hh := price_bound f x A S hSA proj w nn hit load 6 (fun i => 2 + d i) (by
      intro U sub h
      by_cases eq : U.card = 2
      · obtain ⟨i, j, hij, he⟩ := Finset.card_eq_two.mp eq
        subst U
        have hi := sub (Finset.mem_insert_self i {j})
        have hj := sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
        have di := pairs i hi j hj hij h
        have dj := pairs j hj i hi hij.symm (by simpa only [Finset.pair_comm j i] using h)
        simp [hij]
        omega
      · have ge := size U sub h
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
        omega)
    simpa [Finset.sum_add_distrib, Nat.add_assoc] using hh

theorem quartic_two_six (f : (I → Bool) → Bool) (hd : Deg 4 f)
    (h₀ : ∀ y, f y = false → sensitivityAt f y ≤ 2)
    (h₁ : ∀ y, f y = true → sensitivityAt f y ≤ 6)
    (x : I → Bool) (hx : f x = false)
    (w : Finset I → ℝ) (nn : ∀ B, 0 ≤ w B)
    (hit : ∀ B, 0 < w B → f (flip x B) ≠ f x)
    (load : ∀ i : I, (∑ B : Finset I, if i ∈ B then w B else 0) ≤ 1) :
    (∑ B, w B) ≤ 12 ∧ (sensitivityAt f x = 2 → (∑ B, w B) ≤ 11) := by
  classical
  let A := active f
  let S := singles f x
  let T := A \ S
  let d (i : I) := ∑ j ∈ T, edge f (flip x {i}) j
  have sub : S ⊆ A := fun i hi => (mem_active f i).2 ⟨x, (mem_singles f x i).1 hi⟩
  have dis : Disjoint T S := Finset.disjoint_left.mpr fun i hi => (Finset.mem_sdiff.mp hi).2
  have neutral (i : I) (hi : i ∈ T) : f (flip x {i}) = f x := by
    by_contra h
    exact Finset.disjoint_left.mp dis hi ((mem_singles f x i).2 h)
  have pairs (i : I) (hi : i ∈ T) (j : I) (hj : j ∈ T) (hij : i ≠ j)
      (h : f (flip x {i,j}) ≠ f x) : 1 ≤ d i := by
    have pe : flip (flip x {i}) {j} = flip x {i,j} :=
      (flip_swap x {i} {j}).trans (flip_insert_one x {j} (i := i) (by simpa using hij)).symm
    have one : edge f (flip x {i}) j = 1 := by simp [edge, pe, neutral i hi, h]
    have lower : edge f (flip x {i}) j ≤ d i :=
      Finset.single_le_sum (fun k _ => Nat.zero_le (edge f (flip x {i}) k)) hj
    simpa only [one] using lower
  obtain ⟨p₂, p₆⟩ := bounds f x A S sub (project f x) neutral d pairs w nn hit load
  change 2 * (∑ B, w B) ≤ ((S.card * 2 + T.card : ℕ) : ℝ) at p₂
  change 6 * (∑ B, w B) ≤ ((S.card * 6 + T.card * 2 + twicePairs f x T : ℕ) : ℝ) at p₆
  have count := pair_bound f x hx T dis 2 6 h₀ h₁
  change twicePairs f x T ≤ T.card * (2 - S.card) + S.card * (6-1) at count
  obtain ⟨dim, full⟩ := quartic_dimension f hd h₀ h₁
  change A.card ≤ 24 at dim
  have ca : T.card + S.card = A.card := by
    rw [show T.card = A.card - S.card from Finset.card_sdiff_of_subset sub,
      Nat.sub_add_cancel (Finset.card_le_card sub)]
  have amax : S.card ≤ 2 := h₀ x hx
  have saturated (hs : S.card = 2) : (∑ B, w B) ≤ 11 := by
    have ep : twicePairs f x T ≤ 10 := by simpa [hs] using count
    have tot : S.card * 6 + T.card * 2 + twicePairs f x T ≤ 66 := by omega
    have ht : 6 * (∑ B, w B) ≤ 66 := p₆.trans (by exact_mod_cast tot)
    linarith
  refine ⟨?_, saturated⟩
  by_cases hs : S.card = 2
  · exact (saturated hs).trans (by norm_num)
  · have dim' : A.card ≤ 23 := by
      by_contra! hh
      exact hs (full (show A.card = 24 by omega) x hx)
    have tot : S.card * 2 + T.card ≤ 24 := by omega
    have ht : 2 * (∑ B, w B) ≤ 24 := p₂.trans (by exact_mod_cast tot)
    linarith

end PairSeed



end Problem

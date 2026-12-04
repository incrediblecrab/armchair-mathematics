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

namespace PackedClass

open _root_.Problem.Problem.N60Repair

def Same {I : Type} (f : (I → Bool) → Bool) (i j : I) : Prop :=
  ∀ z, f (flip z {i}) = f (flip z {j})

private theorem swap {I : Type} (x : I → Bool) (A B : Finset I) :
    flip (flip x A) B = flip (flip x B) A := by
  classical
  funext k
  by_cases ha : k ∈ A <;> by_cases hb : k ∈ B <;> simp [flip, ha, hb]

private theorem same_at {I : Type} {f : (I → Bool) → Bool} {i j : I}
    (h : Same f i j) (x : I → Bool) (A : Finset I) :
    f (flip (flip x {i}) A) = f (flip (flip x {j}) A) := by
  rw [swap x {i} A, swap x {j} A]
  exact h _

private theorem cancel_insert {I : Type} [DecidableEq I] (x : I → Bool) (B : Finset I)
    {i : I} (hi : i ∉ B) :
    flip (flip x {i}) (insert i B) = flip x B := by
  funext z
  by_cases h : z = i
  · subst z; simp [flip, hi]
  · simp [flip, h]

noncomputable def losses {I K : Type} [Fintype K] (f : (I → Bool) → Bool)
    (y : I → Bool) (W : K → Finset I) : Finset K :=
  Finset.univ.filter fun k => ∀ A ⊆ W k, f (flip y A) = f y

private theorem mem_losses {I K : Type} [Fintype K] (f : (I → Bool) → Bool)
    (y : I → Bool) (W : K → Finset I) (k : K) :
    k ∈ losses f y W ↔ ∀ A ⊆ W k, f (flip y A) = f y := by
  classical
  simp [losses]

set_option maxHeartbeats 800000 in
theorem simultaneous {I K : Type} [Fintype K]
    (f : (I → Bool) → Bool) (x : I → Bool) (W : K → Finset I)
    (pack : Fits f x W) (floor : Floor K f (∑ k, (W k).card))
    (p : I) (neutral : f (flip x {p}) = f x)
    (D : Finset K) (u : ↥D → I) (hu : ∀ d, u d ∈ W d.val)
    (copies : ∀ d, Same f p (u d)) :
    D.card ≤ (losses f (flip x {p}) W).card := by
  classical
  let y := flip x {p}
  let L := losses f y W
  change D.card ≤ L.card
  by_contra! small
  have le : Fintype.card ↥L ≤ Fintype.card ↥D := by simpa using small.le
  let t : ↥L ↪ ↥D := (Fintype.equivFin ↥L).toEmbedding.trans
    ((Fin.castLEEmb le).trans (Fintype.equivFin ↥D).symm.toEmbedding)
  let core (k : K) := if h : k ∈ D then (W k).erase (u ⟨k,h⟩) else W k
  have sub (k : K) : core k ⊆ W k := by
    by_cases h : k ∈ D
    · simpa [core, h] using Finset.erase_subset (u ⟨k,h⟩) (W k)
    · simp [core, h]
  have fresh (k : K) (d : ↥D) : u d ∉ core k := by
    by_cases h : k = d.val
    · subst k; simp [core, d.property]
    · exact fun hz => Finset.disjoint_left.mp (pack.1 h) (sub k hz) (hu d)
  have inj : Function.Injective u := by
    intro d e h
    apply Subtype.ext
    by_contra ne
    exact Finset.disjoint_left.mp (pack.1 ne) (hu d) (h.symm ▸ hu e)
  have donor (k : K) (h : k ∈ D) : f (flip y (core k)) ≠ f y := by
    dsimp only [y]
    rw [same_at (copies ⟨k,h⟩), neutral]
    simp only [core, dif_pos h]
    rw [shift_erase x (W k) (hu ⟨k,h⟩)]
    exact pack.2 k
  let V (k : K) := if h : k ∈ L then insert (u (t ⟨k,h⟩)) (core k) else core k
  have incl (k : K) : core k ⊆ V k := by
    by_cases h : k ∈ L
    · simpa [V, h] using Finset.subset_insert (u (t ⟨k,h⟩)) (core k)
    · simp [V, h]
  have parts (k : K) (z : I) (hz : z ∈ V k) :
      z ∈ core k ∨ ∃ h : k ∈ L, z = u (t ⟨k,h⟩) := by
    by_cases h : k ∈ L
    · simp only [V, dif_pos h, Finset.mem_insert] at hz
      exact hz.elim (fun e => Or.inr ⟨h,e⟩) Or.inl
    · exact Or.inl (by simpa [V, h] using hz)
  have sep : Pairwise fun k j => Disjoint (V k) (V j) := by
    intro k j ne
    apply Finset.disjoint_left.mpr
    intro z hk hj
    rcases parts k z hk with a | ⟨h,e⟩ <;> rcases parts j z hj with b | ⟨h',e'⟩
    · exact Finset.disjoint_left.mp (pack.1 ne) (sub k a) (sub j b)
    · exact fresh k _ (e' ▸ a)
    · exact fresh j _ (e ▸ b)
    · exact ne (congrArg Subtype.val (t.injective (inj (e.symm.trans e'))))
  have alive (k : K) : ∃ A ⊆ V k, f (flip y A) ≠ f y := by
    by_cases hd : k ∈ D
    · exact ⟨core k, incl k, donor k hd⟩
    have ck : core k = W k := by simp [core, hd]
    by_cases hl : k ∈ L
    · let d := t ⟨k,hl⟩
      have fr : u d ∉ W k := ck ▸ fresh k d
      refine ⟨V k, Finset.Subset.rfl, ?_⟩
      change f (flip (flip x {p}) (V k)) ≠ f (flip x {p})
      rw [same_at (copies d), neutral]
      simp only [V, dif_pos hl, ck]
      rw [cancel_insert x (W k) fr]
      exact pack.2 k
    · have hnot : ¬ (∀ A ⊆ W k, f (flip y A) = f y) :=
        fun h => hl ((mem_losses f y W k).mpr h)
      push_neg at hnot
      simpa [V, hl, ck] using hnot
  choose Z hZ hit using alive
  have low := floor y Z ⟨fun {a b} h => (sep h).mono (hZ a) (hZ b), hit⟩
  have bound : (∑ k, (Z k).card) ≤ ∑ k, (V k).card :=
    Finset.sum_le_sum fun k _ => Finset.card_le_card (hZ k)
  have trim (k : K) : (core k).card + (if k ∈ D then 1 else 0) = (W k).card := by
    by_cases h : k ∈ D
    · simpa [core, h] using Finset.card_erase_add_one (hu ⟨k,h⟩)
    · simp [core, h]
  have grow (k : K) : (V k).card = (core k).card + (if k ∈ L then 1 else 0) := by
    by_cases h : k ∈ L
    · simp [V, h, fresh]
    · simp [V, h]
  have eq₁ : (∑ k, (core k).card) + D.card = ∑ k, (W k).card := by
    simpa [Finset.sum_add_distrib] using
      Finset.sum_congr (s₁ := Finset.univ) rfl (fun k _ => trim k)
  have eq₂ : (∑ k, (V k).card) = (∑ k, (core k).card) + L.card := by
    simpa [Finset.sum_add_distrib] using
      Finset.sum_congr (s₁ := Finset.univ) rfl (fun k _ => grow k)
  omega

private theorem erase_end {I : Type} [DecidableEq I] (x : I → Bool)
    (B : Finset I) {j : I} (hj : j ∈ B) :
    flip (flip x B) {j} = flip x (B.erase j) := by
  funext k
  by_cases hk : k = j
  · subst k; simp [flip, hj]
  · simp [flip, hk]

noncomputable def row {I K : Type} [Fintype K] (f : (I → Bool) → Bool)
    (x : I → Bool) (W : K → Finset I) (i : I) : Finset K :=
  Finset.univ.filter fun k => f (flip (flip x (W k)) {i}) ≠ f (flip x (W k))

set_option maxHeartbeats 800000 in
theorem row_bound {I K : Type} [Fintype K]
    (f : (I → Bool) → Bool) (x : I → Bool) (W : K → Finset I)
    (pack : Fits f x W) (floor : Floor K f (∑ k, (W k).card))
    (p : I) (C : Finset I) (own : ∀ i ∈ C, ∃ k, i ∈ W k)
    (copies : ∀ i ∈ C, Same f p i) :
    (if f (flip x {p}) = f x then 2 * C.card else C.card) ≤ (row f x W p).card := by
  classical
  have tight := squeeze floor x W pack.1 rfl (fun k => ⟨W k, Finset.Subset.rfl, pack.2 k⟩)
  have source (i : ↥C) := own i.val i.property
  choose owner mem using source
  have inj : Function.Injective owner := by
    intro j l h
    apply Subtype.ext
    by_contra ne
    let B := W (owner j)
    have hj : j.val ∈ B := mem j
    have hl : l.val ∈ B := by
      change l.val ∈ W (owner j)
      rw [h]
      exact mem l
    have hl' : l.val ∈ B.erase j.val := Finset.mem_erase.mpr ⟨Ne.symm ne, hl⟩
    let z := flip x (B.erase j.val)
    have eq := (copies j.val j.property z).symm.trans (copies l.val l.property z)
    dsimp only [z] at eq
    rw [swap x (B.erase j.val) {j.val}, shift_erase x B hj,
      erase_end x (B.erase j.val) hl'] at eq
    have sub : (B.erase j.val).erase l.val ⊆ B :=
      (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have hit : f (flip x ((B.erase j.val).erase l.val)) ≠ f x := by
      rw [← eq]
      exact pack.2 (owner j)
    have eqB := (tight (owner j) _ sub).1 hit
    have bad : j.val ∈ (B.erase j.val).erase l.val := eqB.symm ▸ hj
    exact Finset.notMem_erase j.val B (Finset.erase_subset _ _ bad)
  let emb : ↥C ↪ K := ⟨owner, inj⟩
  let D := Finset.univ.map emb
  have size : D.card = C.card := by simp [D]
  have src (d : ↥D) : ∃ j : ↥C, owner j = d.val := by
    obtain ⟨j, _, ej⟩ := Finset.mem_map.mp d.property
    exact ⟨j, ej⟩
  choose pick hs using src
  let u (d : ↥D) := (pick d).val
  have hu (d : ↥D) : u d ∈ W d.val := hs d ▸ mem (pick d)
  have cp (d : ↥D) : Same f p (u d) := copies _ (pick d).property
  have crosses : D ⊆ row f x W p := by
    intro k hk
    let d : ↥D := ⟨k, hk⟩
    have hj : u d ∈ W k := hu d
    have erased : f (flip x ((W k).erase (u d))) = f x := by
      by_contra hit
      have eqB := (tight k _ (Finset.erase_subset _ _)).1 hit
      exact Finset.notMem_erase (u d) (W k) (eqB.symm ▸ hj)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [cp d _, erase_end x (W k) hj, erased]
    exact (pack.2 k).symm
  by_cases hn : f (flip x {p}) = f x
  · let L := losses f (flip x {p}) W
    have low : D.card ≤ L.card := simultaneous f x W pack floor p hn D u hu cp
    have sep : Disjoint D L := by
      apply Finset.disjoint_left.mpr
      intro k hk hl
      let d : ↥D := ⟨k,hk⟩
      have eq := (mem_losses _ _ _ _).1 hl ((W k).erase (u d)) (Finset.erase_subset _ _)
      rw [same_at (cp d), shift_erase x (W k) (hu d), hn] at eq
      exact pack.2 k eq
    have other : L ⊆ row f x W p := by
      intro k hk
      have eq := (mem_losses _ _ _ _).1 hk (W k) Finset.Subset.rfl
      rw [hn, swap x {p} (W k)] at eq
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [eq]
      exact (pack.2 k).symm
    have both := Finset.card_le_card (Finset.union_subset crosses other)
    rw [Finset.card_union_of_disjoint sep] at both
    rw [if_pos hn]
    omega
  · rw [if_neg hn, ← size]
    exact Finset.card_le_card crosses

private theorem row_capacity {I K : Type} [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool) (x : I → Bool) (W : K → Finset I) (U : Finset I) :
    (∑ i ∈ U, (row f x W i).card) ≤ Fintype.card K * sensitivity f := by
  classical
  let e (i : I) (k : K) := f (flip (flip x (W k)) {i}) ≠ f (flip x (W k))
  calc
    _ = ∑ i ∈ U, ∑ k, (if e i k then 1 else 0 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i _
      change (Finset.univ.filter (e i)).card = _
      rw [← Finset.sum_filter]
      simp
    _ = ∑ k, ∑ i ∈ U, (if e i k then 1 else 0 : ℕ) := Finset.sum_comm
    _ ≤ ∑ _k : K, sensitivity f := by
      apply Finset.sum_le_sum
      intro k _
      calc
        _ = (U.filter fun i => e i k).card := by simp
        _ ≤ sensitivityAt f (flip x (W k)) := by
          apply Finset.card_le_card
          intro i hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
        _ ≤ sensitivity f := Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ _)
    _ = _ := by simp

noncomputable def fiber {I J : Type} (U : Finset I) (label : I → J) (t : J) :
    Finset I := U.filter fun i => label i = t

def coeff (b : Bool) : ℕ := if b then 1 else 2

private theorem account (r : ℕ) (b : Bool) :
    2*r + coeff b*r*(r-1) = r*(coeff b*r) + (if b then r else 0) := by
  cases b <;> cases r <;> simp [coeff] <;> ring

private theorem fibers {I J : Type} [Fintype J] (U : Finset I) (label : I → J)
    (g : I → ℕ) : (∑ t, ∑ i ∈ fiber U label t, g i) = ∑ i ∈ U, g i := by
  classical
  simp only [fiber, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

theorem minimal_charge {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (f : (I → Bool) → Bool) (x : I → Bool) (W : K → Finset I)
    (pack : Fits f x W) (floor : Floor K f (∑ k, (W k).card))
    (U : Finset I) (own : ∀ i ∈ U, ∃ k, i ∈ W k)
    (label : I → J) (eqv : ∀ i ∈ U, ∀ j ∈ U, label i = label j → Same f i j)
    (r : J → ℕ) (size : ∀ t, (fiber U label t).card = r t)
    (single : J → Bool) (flag : ∀ i ∈ U, single (label i) = true ↔ f (flip x {i}) ≠ f x) :
    2*U.card + (∑ t, coeff (single t)*r t*(r t-1)) ≤
      Fintype.card K * sensitivity f + ∑ t, (if single t then r t else 0) := by
  classical
  have hrow (i : I) (hi : i ∈ U) :
      coeff (single (label i)) * r (label i) ≤ (row f x W i).card := by
    let C := fiber U label (label i)
    have mem {j : I} (hj : j ∈ C) : j ∈ U ∧ label j = label i := Finset.mem_filter.mp hj
    have h := row_bound f x W pack floor i C
      (fun j hj => own j (mem hj).1)
      (fun j hj => eqv i hi j (mem hj).1 (mem hj).2.symm)
    have csize : C.card = r (label i) := size _
    rw [csize] at h
    cases hb : single (label i) with
    | true =>
      have hn := (flag i hi).1 hb
      simpa [coeff, hn] using h
    | false =>
      have hn : f (flip x {i}) = f x := by
        by_contra ne
        have := (flag i hi).2 ne
        simp_all
      simpa [coeff, hn] using h
  have cap : (∑ t, r t * (coeff (single t) * r t)) ≤ Fintype.card K * sensitivity f := by
    calc
      _ = ∑ t, ∑ _i ∈ fiber U label t, coeff (single t) * r t := by simp [size]
      _ ≤ ∑ t, ∑ i ∈ fiber U label t, (row f x W i).card := by
        apply Finset.sum_le_sum
        intro t _
        apply Finset.sum_le_sum
        intro i hi
        have h : i ∈ U ∧ label i = t := Finset.mem_filter.mp hi
        simpa only [h.2] using hrow i h.1
      _ = ∑ i ∈ U, (row f x W i).card := fibers U label _
      _ ≤ _ := row_capacity f x W U
  have total : (∑ t, r t) = U.card := by
    simpa [size] using fibers U label (fun _ => 1)
  calc
    _ = ∑ t, (2*r t + coeff (single t)*r t*(r t-1)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, total]
    _ = ∑ t, (r t*(coeff (single t)*r t) + (if single t then r t else 0)) := by
      exact Finset.sum_congr rfl fun t _ => account (r t) (single t)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      exact Nat.add_le_add_right cap _

private theorem duplicate_price (r : ℕ) (b : Bool) :
    4*(r-1) ≤ coeff b*r*(r-1) + 2*(if b then r/2 else 0) := by
  cases b with
  | false =>
    simp only [coeff, Bool.false_eq_true, if_false, Nat.mul_zero, Nat.add_zero]
    by_cases h : 2 ≤ r
    · exact Nat.mul_le_mul_right (r-1) (by omega)
    · have h' : r ≤ 1 := by omega
      interval_cases r <;> decide
  | true =>
    simp only [coeff, if_true, Nat.one_mul]
    by_cases h : 4 ≤ r
    · have := Nat.mul_le_mul_right (r-1) h
      omega
    · have h' : r ≤ 3 := by omega
      interval_cases r <;> decide

theorem four_duplicates {J : Type} [Fintype J] (r : J → ℕ) (single : J → Bool)
    (a : ℕ) (ha : a ≤ 5) (hs : (∑ t, if single t then r t else 0) = a)
    (hcost : (∑ t, coeff (single t)*r t*(r t-1)) ≤ 10+a) :
    (∑ t, (r t-1)) ≤ 4 := by
  classical
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset J))
    (fun t _ => duplicate_price (r t) (single t))
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  have half : 2*(∑ t, if single t then r t/2 else 0) ≤ a := by
    rw [Finset.mul_sum, ← hs]
    apply Finset.sum_le_sum
    intro t _
    cases single t <;> simp <;> omega
  omega

def partitionBounds (a : ℕ) : List (Option ℕ) := do
  let d ← List.range (a/2+1)
  let e ← List.range (a/3+1)
  let h ← List.range (a/4+1)
  let t ← List.range (a/5+1)
  if 2*d+3*e+4*h+5*t ≤ a then
    let c := 2*d+6*e+12*h+20*t
    pure (if c ≤ 10+a then some (d+2*e+3*h+4*t+(10+a-c)/4) else none)
  else
    []

theorem partition_table : (List.range 6).map partitionBounds =
    [[some 2], [some 2], [some 3, some 3], [some 3, some 3, some 3],
     [some 3, some 3, some 4, some 4, some 4],
     [some 3, none, some 3, some 4, some 4, some 4, some 4]] := by decide

theorem cheap_rank {J R : Type} [Fintype J] [Fintype R]
    (r : J → ℕ) (sig : J → Finset R) (sep : Function.Injective sig)
    (nz : ∀ t, (sig t).Nonempty)
    (cheap : ∀ j, (∑ t, if j ∈ sig t then r t else 0) ≤ 5)
    (total : (∑ t, r t) = 60) (dup : (∑ t, (r t - 1)) ≤ 4) :
    20 ≤ Fintype.card R := by
  classical
  let S := Finset.univ.filter fun t => (sig t).card = 1
  have src (t : ↥S) : ∃ j, sig t.val = {j} :=
    Finset.card_eq_one.mp (Finset.mem_filter.mp t.property).2
  choose pos hpos using src
  have inj : Function.Injective pos := by
    intro t u h
    apply Subtype.ext
    apply sep
    rw [hpos t, hpos u, h]
  have small : S.card ≤ Fintype.card R := by
    simpa using Fintype.card_le_of_injective pos inj
  have inc : (∑ t, (sig t).card * r t) ≤ Fintype.card R * 5 := by
    calc
      _ = ∑ t, ∑ j : R, if j ∈ sig t then r t else 0 := by
        apply Finset.sum_congr rfl
        intro t _
        rw [← Finset.sum_filter]
        simp [nsmul_eq_mul]
      _ = ∑ j : R, ∑ t, if j ∈ sig t then r t else 0 := Finset.sum_comm
      _ ≤ ∑ _j : R, 5 := Finset.sum_le_sum fun j _ => cheap j
      _ = _ := by simp
  have local_bound (t : J) :
      2 * r t ≤ (sig t).card * r t + (if t ∈ S then 1 else 0) + (r t - 1) := by
    by_cases h : t ∈ S
    · have one := (Finset.mem_filter.mp h).2
      rw [one, Nat.one_mul, if_pos h]
      omega
    · have ne : (sig t).card ≠ 1 := fun e => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩)
      have := Finset.card_pos.mpr (nz t)
      have m := Nat.mul_le_mul_right (r t) (show 2 ≤ (sig t).card by omega)
      omega
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset J)) (fun t _ => local_bound t)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, total] at h
  have count : (∑ t : J, if t ∈ S then 1 else 0 : ℕ) = S.card := by simp
  rw [count] at h
  omega

theorem support_cut {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (f : (I → Bool) → Bool) (x : I → Bool) (W : K → Finset I)
    (pack : Fits f x W) (floor : Floor K f (∑ k, (W k).card))
    (U : Finset I) (own : ∀ i ∈ U, ∃ k, i ∈ W k)
    (label : I → J) (eqv : ∀ i ∈ U, ∀ j ∈ U, label i = label j → Same f i j)
    (hN : U.card = 60) (hb : Fintype.card K = 26) (hs : sensitivity f ≤ 5) :
    (∑ t, ((fiber U label t).card - 1)) ≤ 4 := by
  classical
  let r (t : J) := (fiber U label t).card
  let single (t : J) := decide (∃ i ∈ U, label i = t ∧ f (flip x {i}) ≠ f x)
  have flag (i : I) (hi : i ∈ U) :
      single (label i) = true ↔ f (flip x {i}) ≠ f x := by
    simp only [single, decide_eq_true_eq]
    constructor
    · rintro ⟨j, hj, hji, hit⟩
      rw [← eqv j hj i hi hji x]
      exact hit
    · exact fun h => ⟨i, hi, rfl, h⟩
  let g (i : I) : ℕ := if f (flip x {i}) ≠ f x then 1 else 0
  have val (t : J) : (if single t then r t else 0) = ∑ i ∈ fiber U label t, g i := by
    calc
      _ = ∑ _i ∈ fiber U label t, (if single t then 1 else 0 : ℕ) := by
        cases he : single t <;> simp [r, he]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        have hh : i ∈ U ∧ label i = t := Finset.mem_filter.mp hi
        have e := flag i hh.1
        rw [hh.2] at e
        change (if single t = true then 1 else 0 : ℕ) =
          if f (flip x {i}) ≠ f x then 1 else 0
        rw [e]
  have mass : (∑ t, if single t then r t else 0) ≤ sensitivity f := by
    calc
      _ = ∑ t, ∑ i ∈ fiber U label t, g i := Finset.sum_congr rfl (fun t _ => val t)
      _ = ∑ i ∈ U, g i := fibers U label g
      _ = (U.filter fun i => f (flip x {i}) ≠ f x).card := by
        dsimp only [g]
        rw [← Finset.sum_filter]
        simp
      _ ≤ sensitivityAt f x := by
        apply Finset.card_le_card
        intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      _ ≤ sensitivity f := Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ _)
  have bound := minimal_charge f x W pack floor U own label eqv r (fun _ => rfl) single flag
  rw [hN, hb] at bound
  apply four_duplicates r single _ (mass.trans hs) rfl
  omega

theorem rank_cutoff {I J K R : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype R]
    (f : (I → Bool) → Bool) (x : I → Bool) (W : K → Finset I)
    (pack : Fits f x W) (floor : Floor K f (∑ k, (W k).card))
    (U : Finset I) (own : ∀ i ∈ U, ∃ k, i ∈ W k)
    (label : I → J) (eqv : ∀ i ∈ U, ∀ j ∈ U, label i = label j → Same f i j)
    (hN : U.card = 60) (hb : Fintype.card K = 26) (hs : sensitivity f ≤ 5)
    (sig : J → Finset R) (sep : Function.Injective sig) (nz : ∀ t, (sig t).Nonempty)
    (cheap : ∀ j, (∑ t, if j ∈ sig t then (fiber U label t).card else 0) ≤ 5) :
    20 ≤ Fintype.card R := by
  have d := support_cut f x W pack floor U own label eqv hN hb hs
  have total : (∑ t, (fiber U label t).card) = U.card := by
    simpa using fibers U label (fun _ => 1)
  exact cheap_rank _ sig sep nz cheap (total.trans hN) d

end PackedClass



end Problem

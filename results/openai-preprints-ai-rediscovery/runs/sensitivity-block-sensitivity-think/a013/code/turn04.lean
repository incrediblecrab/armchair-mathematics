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

namespace PriceFaces

def Legal {I : Type} [DecidableEq I] (f : Finset I → Bool)
    (w : I → ℝ) (q s : ℝ) : Prop :=
  ∀ X U V : Finset I,
    (∀ i ∈ U, i ∉ X ∧ f (insert i X) ≠ f X) →
    (∀ i ∈ V, i ∈ X ∧ f (X.erase i) ≠ f X) →
    (∑ i ∈ U, w i) + q * (∑ i ∈ V, w i) ≤
      s * (if f X = true then q else 1)

private def Rises {I : Type} [DecidableEq I] (f : Finset I → Bool)
    (X : Finset I) (i : I) : Prop :=
  i ∉ X ∧ f X = false ∧ f (insert i X) = true

private theorem stopped_top {I : Type} [DecidableEq I]
    {f : Finset I → Bool} {w : I → ℝ} {q s : ℝ}
    (legal : Legal f w q s) {X : Finset I} {i j : I}
    (hx : Rises f X i) (hj : j ∉ X) (hne : j ≠ i)
    (large : s < w i + w j) (stop : ¬ Rises f (insert j X) i) :
    f (insert j (insert i X)) = false := by
  obtain ⟨hi, h0, h1⟩ := hx
  have bottom : f (insert j X) = false := by
    cases he : f (insert j X) with
    | false => rfl
    | true =>
      exfalso
      have h := legal X {i,j} ∅ (by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact ⟨hi, by simp [h1, h0]⟩
        · exact ⟨hj, by simp [he, h0]⟩) (by simp)
      exact large.not_ge (by simpa [hne.symm, h0] using h)
  cases he : f (insert i (insert j X)) with
  | false => exact (congrArg f (Finset.insert_comm j i X)).trans he
  | true => exact (stop ⟨by simp [hne.symm, hi], bottom, he⟩).elim

private theorem stopped_cost {I : Type} [DecidableEq I]
    {f : Finset I → Bool} {w : I → ℝ} {q s : ℝ}
    (legal : Legal f w q s) {X : Finset I} {i j : I}
    (hx : Rises f X i) (hj : j ∉ X) (hne : j ≠ i)
    (hz : f (insert j (insert i X)) = false) :
    w j + q * w i ≤ s*q ∧ q * w j ≤ s := by
  obtain ⟨hi, h0, h1⟩ := hx
  have hji : j ∉ insert i X := by simp [hne, hj]
  have upper := legal (insert i X) {j} {i}
    (by simp [hne, hj, hz, h1])
    (by simp [Finset.erase_insert hi, h0, h1])
  have lower := legal (insert j (insert i X)) ∅ {j}
    (by simp)
    (by simp [Finset.erase_insert hji, h1, hz])
  exact ⟨by simpa [h1] using upper, by simpa [hz] using lower⟩

private theorem rise_insert {I : Type} [DecidableEq I]
    {f : Finset I → Bool} {w : I → ℝ} {q s : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hq : 0 < q) (hs : 0 ≤ s)
    (legal : Legal f w q s) {X : Finset I} {i j : I}
    (hx : Rises f X i) (hj : j ∉ X) (hne : j ≠ i)
    (big : s ^ 2 < s * w i + (w j) ^ 2) :
    Rises f (insert j X) i := by
  have large : s < w i + w j := by
    by_contra! bound
    have hjs : w j ≤ s := by linarith [hw i]
    have a := mul_le_mul_of_nonneg_right hjs (hw j)
    have b := mul_le_mul_of_nonneg_left bound hs
    nlinarith only [big, a, b]
  by_contra stop
  have hz := stopped_top legal hx hj hne large stop
  obtain ⟨u,l⟩ := stopped_cost legal hx hj hne hz
  have cost : w j ≤ (s - w i) * q := by nlinarith only [u]
  have slack : 0 ≤ s - w i := by
    by_contra! neg
    have hneg := mul_neg_of_neg_of_pos neg hq
    linarith [hw j]
  have a := mul_le_mul_of_nonneg_left cost (hw j)
  have b := mul_le_mul_of_nonneg_left l slack
  nlinarith only [big, a, b]

private theorem propagate {I : Type} [DecidableEq I]
    {f : Finset I → Bool} {w : I → ℝ} {q s : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hq : 0 < q) (hs : 0 ≤ s)
    (legal : Legal f w q s) (X : Finset I) (i : I) (hx : Rises f X i) :
    ∀ B : Finset I, i ∉ B →
      (∀ j ∈ B, s ^ 2 < s * w i + (w j) ^ 2) →
      Rises f (X ∪ B) i := by
  intro B
  induction B using Finset.induction_on with
  | empty =>
    intro _ _
    simpa using hx
  | @insert j B hj ih =>
    intro hi hb
    have hiB : i ∉ B := fun h => hi (Finset.mem_insert_of_mem h)
    have hne : j ≠ i := by
      rintro rfl
      exact hi (Finset.mem_insert_self _ _)
    have hr := ih hiB (fun k hk => hb k (Finset.mem_insert_of_mem hk))
    have e : X ∪ insert j B = insert j (X ∪ B) := by
      ext k
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    rw [e]
    by_cases hj' : j ∈ X ∪ B
    · simpa only [Finset.insert_eq_of_mem hj'] using hr
    · exact rise_insert hw hq hs legal hr hj' hne (hb j (Finset.mem_insert_self _ _))

theorem synchronized_budget {I : Type} [DecidableEq I]
    (f : Finset I → Bool) (w : I → ℝ) (q s : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hq : 0 < q) (hs : 0 ≤ s)
    (legal : Legal f w q s) (D T : Finset I)
    (pins : ∀ i ∈ T, ∃ X ⊆ D, i ∉ D ∧ f X = false ∧
      f (insert i X) = true ∧
      ∀ j ∈ D \ X, s ^ 2 < s * w i + (w j) ^ 2) :
    (∑ i ∈ T, w i) ≤ s := by
  have rises (i : I) (hit : i ∈ T) : Rises f D i := by
    obtain ⟨X, sub, hi, h0, h1, expensive⟩ := pins i hit
    have hix : i ∉ X := fun h => hi (sub h)
    have hid : i ∉ D \ X := fun h => hi (Finset.mem_sdiff.mp h).1
    have h := propagate hw hq hs legal X i ⟨hix, h0, h1⟩ (D \ X) hid expensive
    have e : X ∪ (D \ X) = D := by
      ext k
      simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · intro hk
        exact hk.elim (fun h => sub h) (fun h => h.1)
      · intro hk
        by_cases hx : k ∈ X
        · exact Or.inl hx
        · exact Or.inr ⟨hk, hx⟩
    simpa only [e] using h
  by_cases hn : T.Nonempty
  · obtain ⟨i, hi⟩ := hn
    have h0 := (rises i hi).2.1
    have h := legal D T ∅ (by
      intro k hk
      obtain ⟨ha, hb, hc⟩ := rises k hk
      exact ⟨ha, by simp [hb, hc]⟩) (by simp)
    simpa [h0] using h
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    simpa using hs

private theorem rise_erase {I : Type} [DecidableEq I]
    {f : Finset I → Bool} {w : I → ℝ} {q s : ℝ}
    (hw : ∀ j, 0 ≤ w j) (hq : 1 ≤ q) (legal : Legal f w q s)
    {X : Finset I} {i j : I} (hx : Rises f X i) (hj : j ∈ X)
    (large : s - w i < w j) : Rises f (X.erase j) i := by
  obtain ⟨hi,h0,h1⟩ := hx
  have ne : j ≠ i := by rintro rfl; exact hi hj
  have e : (insert i X).erase j = insert i (X.erase j) := by
    ext k
    by_cases hk : k = j
    · subst k; simp [ne]
    · simp [hk]
  refine ⟨fun h => hi (Finset.mem_of_mem_erase h), ?_, ?_⟩
  · cases he : f (X.erase j) with
    | false => rfl
    | true =>
      exfalso
      have h := legal X {i} {j} (by simp [hi,h1,h0]) (by simp [hj,he,h0])
      have h' : w i + q*w j ≤ s := by simpa [h0] using h
      linarith only [h', large, mul_le_mul_of_nonneg_right hq (hw j)]
  · cases he : f (insert i (X.erase j)) with
    | true => rfl
    | false =>
      exfalso
      have h := legal (insert i X) ∅ {i,j} (by simp) (by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact ⟨Finset.mem_insert_self _ _, by simp [Finset.erase_insert hi,h0,h1]⟩
        · exact ⟨Finset.mem_insert_of_mem hj, by rw [e,he,h1]; decide⟩)
      have h' : q*(w i+w j) ≤ s*q := by simpa [ne.symm,h1] using h
      have pos := mul_pos (show 0 < q by linarith) (show 0 < w i+w j-s by linarith)
      nlinarith only [pos,h']

/-- On coordinates costing more than the slack of an accepting singleton,
one common set of squared cost at most `s * slack` hits every accepting block. -/
theorem heavy_face_cover {I : Type} [DecidableEq I]
    (f : Finset I → Bool) (w : I → ℝ) (q s : ℝ)
    (hw : ∀ j, 0 ≤ w j) (hq : 0 < q) (hs : 0 ≤ s)
    (legal : Legal f w q s) (i : I) (h0 : f ∅ = false) (h1 : f {i} = true)
    (T : Finset I) (hi : i ∉ T) (heavy : ∀ j ∈ T, s-w i < w j) :
    ∃ D ⊆ T, (∀ B ⊆ D, f B = false) ∧
      (∑ j ∈ T \ D, (w j)^2) ≤ s*(s-w i) := by
  classical
  have root : Rises f ∅ i := ⟨by simp, h0, by simpa using h1⟩
  have wi : w i ≤ s := by
    have h := legal ∅ {i} ∅ (by simp [h0,h1]) (by simp)
    simpa [h0] using h
  have ne (j : I) (hj : j ∈ T) : j ≠ i := by rintro rfl; exact hi hj
  let good := T.powerset.filter fun X => Rises f X i
  have start : ∅ ∈ good :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),root⟩
  obtain ⟨D,hD,maxD⟩ := Finset.exists_max_image good (fun X => X.card) ⟨∅,start⟩
  have memD := Finset.mem_filter.mp (show D ∈ good from hD)
  have sub : D ⊆ T := Finset.mem_powerset.mp memD.1
  have hr : Rises f D i := memD.2
  have dead (j : I) (hj : j ∈ T \ D) : f (insert j (insert i D)) = false := by
    obtain ⟨hjT,hjd⟩ := Finset.mem_sdiff.mp hj
    apply stopped_top legal hr hjd (ne j hjT) (by linarith [heavy j hjT])
    intro h
    have mem : insert j D ∈ good := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hjT sub),h⟩
    have le := maxD _ mem
    have card : (insert j D).card = D.card + 1 := by simp [hjd]
    omega
  refine ⟨D,sub,?_,?_⟩
  · intro B hB
    by_cases q1 : 1 ≤ q
    · have descend (Z : Finset I) : Rises f (D \ Z) i := by
        induction Z using Finset.induction_on with
        | empty => simpa using hr
        | @insert j Z hj ih =>
          have e : D \ insert j Z = (D \ Z).erase j := by
            ext k
            simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
            tauto
          rw [e]
          by_cases h : j ∈ D \ Z
          · exact rise_erase hw q1 legal ih h (heavy j (sub (Finset.mem_sdiff.mp h).1))
          · simpa [h] using ih
      have e : D \ (D \ B) = B := by
        ext k
        have h : k ∈ B → k ∈ D := fun hk => hB hk
        simp only [Finset.mem_sdiff]
        tauto
      simpa only [e] using (descend (D \ B)).2.1
    · have ascend (Y : Finset I) : Y ⊆ T → Rises f Y i := by
        induction Y using Finset.induction_on with
        | empty => exact fun _ => root
        | @insert j Y hj ih =>
          intro inc
          have hjT := inc (Finset.mem_insert_self j Y)
          have r := ih (fun k hk => inc (Finset.mem_insert_of_mem hk))
          by_contra stop
          have d := stopped_top legal r hj (ne j hjT) (by linarith [heavy j hjT]) stop
          have cost := (stopped_cost legal r hj (ne j hjT) d).1
          have bound := mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge q1))
            (sub_nonneg.mpr wi)
          nlinarith only [cost,bound,heavy j hjT]
      exact (ascend B (hB.trans sub)).2.1
  · have small (j : I) (hj : j ∈ T \ D) : q*w j ≤ s := by
      obtain ⟨hjT,hjd⟩ := Finset.mem_sdiff.mp hj
      exact (stopped_cost legal hr hjd (ne j hjT) (dead j hj)).2
    have h := legal (insert i D) (T \ D) {i} (by
      intro j hj
      obtain ⟨hjT,hjd⟩ := Finset.mem_sdiff.mp hj
      exact ⟨by simp [ne j hjT,hjd], by simp [dead j hj,hr.2.2]⟩)
      (by simp [Finset.erase_insert hr.1,hr.2.1,hr.2.2])
    have u : (∑ j ∈ T \ D, w j) + q*w i ≤ s*q := by simpa [hr.2.2] using h
    have a : q*(∑ j ∈ T \ D, (w j)^2) ≤ s*(∑ j ∈ T \ D, w j) := by
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hj
      nlinarith only [mul_le_mul_of_nonneg_right (small j hj) (hw j)]
    have b := mul_le_mul_of_nonneg_left
      (show (∑ j ∈ T \ D, w j) ≤ q*(s-w i) by linarith only [u]) hs
    by_contra! bad
    nlinarith only [a,b,mul_pos hq (sub_pos.mpr bad)]

/-- Bound on the total mass of a proposed mixed-price seed after discarding
blocks which avoid the pivot and use at least one coordinate of cost ≤ its slack. -/
theorem expensive_block_mass {I K : Type} [Fintype I] [DecidableEq I]
    (f : Finset I → Bool) (w : I → ℝ) (q s : ℝ)
    (hw : ∀ j, 0 ≤ w j) (hq : 0 < q) (hs : 0 ≤ s)
    (legal : Legal f w q s) (i : I) (h0 : f ∅ = false) (h1 : f {i} = true)
    (S : Finset K) (B : K → Finset I) (m : K → ℝ)
    (hm : ∀ k ∈ S, 0 ≤ m k) (accept : ∀ k ∈ S, f (B k) = true)
    (prices : ∀ k ∈ S, i ∉ B k → ∀ j ∈ B k, s-w i < w j)
    (cap : ∀ j, (∑ k ∈ S, if j ∈ B k then m k else 0) ≤ (w j)^2) :
    (∑ k ∈ S, m k) ≤ (w i)^2 + s*(s-w i) := by
  classical
  let T : Finset I := Finset.univ.filter fun j => j ≠ i ∧ s-w i < w j
  have hi : i ∉ T := by simp [T]
  obtain ⟨D,_,reject,budget⟩ := heavy_face_cover f w q s hw hq hs legal i h0 h1 T hi
    (fun _ hj => (Finset.mem_filter.mp hj).2.2)
  let C := insert i (T \ D)
  have cov (k : K) (hk : k ∈ S) : ∃ j ∈ C, j ∈ B k := by
    by_contra! miss
    have hn : i ∉ B k := miss i (Finset.mem_insert_self _ _)
    have sub : B k ⊆ D := by
      intro j hj
      have hne : j ≠ i := by rintro rfl; exact hn hj
      have jT : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne,prices k hk hn j hj⟩
      by_contra jd
      exact miss j (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨jT,jd⟩)) hj
    have h := reject (B k) sub
    simp [accept k hk] at h
  calc
    (∑ k ∈ S, m k) ≤ ∑ k ∈ S, ∑ j ∈ C, (if j ∈ B k then m k else 0) := by
      apply Finset.sum_le_sum
      intro k hk
      obtain ⟨j,hj,hb⟩ := cov k hk
      have pos (v : I) (_ : v ∈ C) : 0 ≤ (if v ∈ B k then m k else 0) := by
        split
        · exact hm k hk
        · exact le_rfl
      simpa only [if_pos hb] using Finset.single_le_sum pos hj
    _ = ∑ j ∈ C, ∑ k ∈ S, (if j ∈ B k then m k else 0) := Finset.sum_comm
    _ ≤ ∑ j ∈ C, (w j)^2 := Finset.sum_le_sum fun j _ => cap j
    _ ≤ _ := by
      have h : i ∉ T \ D := fun h => hi (Finset.mem_sdiff.mp h).1
      simpa [C,Finset.sum_insert,h] using add_le_add_left budget ((w i)^2)

end PriceFaces



end Problem

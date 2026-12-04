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

namespace EqualWidthTensor

open scoped Classical BigOperators

noncomputable section

def point {I : Type} (A : Finset I) : I → Bool :=
  fun i => decide (i ∈ A)

def Minimal {I : Type} (f : (I → Bool) → Bool) (B : Finset I) : Prop :=
  ∀ A ⊆ B, f (point A) = true ↔ A = B

def plug {I J : Type} (f : (I → Bool) → Bool) (g : (J → Bool) → Bool) :
    (I × J → Bool) → Bool :=
  fun z => f (fun i => g (fun j => z (i,j)))

private theorem plug_minimal {I J : Type} [Fintype J]
    {f : (I → Bool) → Bool} {g : (J → Bool) → Bool}
    {B : Finset I} {D : Finset J} (hg : g (fun _ => false) = false)
    (hb : Minimal f B) (hd : Minimal g D) :
    Minimal (plug f g) (B.product D) := by
  classical
  intro A hA
  let R (i : I) := Finset.univ.filter (fun j : J => (i,j) ∈ A)
  let T := B.filter (fun i => R i = D)
  have memR (i : I) (j : J) : j ∈ R i ↔ (i,j) ∈ A := by simp [R]
  have sub (i : I) : R i ⊆ D := by
    intro j hj
    exact (Finset.mem_product.mp (hA ((memR i j).mp hj))).2
  have decoded : (fun i => g (fun j => point A (i,j))) = point T := by
    funext i
    have row : (fun j => point A (i,j)) = point (R i) := by
      funext j
      simp [point, R]
    rw [row]
    by_cases hi : i ∈ B
    · by_cases e : R i = D
      · rw [(hd (R i) (sub i)).mpr e]
        simp [point, T, hi, e]
      · have off : g (point (R i)) = false := by
          cases h : g (point (R i)) with
          | false => rfl
          | true => exact (e ((hd _ (sub i)).mp h)).elim
        rw [off]
        simp [point, T, hi, e]
    · have emp : R i = ∅ := by
        by_contra ne
        obtain ⟨j,hj⟩ := Finset.nonempty_iff_ne_empty.mpr ne
        exact hi (Finset.mem_product.mp (hA ((memR i j).mp hj))).1
      have zero : point (∅ : Finset J) = (fun _ => false) := by
        funext j
        simp [point]
      rw [emp, zero, hg]
      simp [point, T, hi]
  change f (fun i => g (fun j => point A (i,j))) = true ↔ _
  rw [decoded, hb T (Finset.filter_subset _ _)]
  constructor
  · intro he
    apply Finset.Subset.antisymm hA
    rintro ⟨i,j⟩ hij
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
    have ht : i ∈ T := he.symm ▸ hi
    have er : R i = D := (Finset.mem_filter.mp ht).2
    exact (memR i j).mp (er.symm ▸ hj)
  · intro he
    apply Finset.Subset.antisymm (Finset.filter_subset _ _)
    intro i hi
    apply Finset.mem_filter.mpr
    refine ⟨hi, ?_⟩
    ext j
    rw [memR, he]
    simp [hi]

private theorem bool_toggle {a b : Bool} : a ≠ b → a = !b := by
  cases a <;> cases b <;> decide

private theorem plug_sensitivity {I J : Type} [Fintype I] [Fintype J]
    (f : (I → Bool) → Bool) (g : (J → Bool) → Bool) :
    sensitivity (plug f g) ≤ sensitivity f * sensitivity g := by
  classical
  apply Finset.sup_le
  intro z _
  let r (i : I) (j : J) := z (i,j)
  let y (i : I) := g (r i)
  let U := Finset.univ.filter (fun i => f (flip y {i}) ≠ f y)
  let V (i : I) := Finset.univ.filter (fun j => g (flip (r i) {j}) ≠ g (r i))
  let spread (i : I) := (V i).image (fun j => (i,j))
  have sub : (Finset.univ.filter (fun p : I × J =>
      plug f g (flip z {p}) ≠ plug f g z)) ⊆ U.biUnion spread := by
    rintro ⟨i,j⟩ hij
    let y' (a : I) := g (fun b => flip z {(i,j)} (a,b))
    have hc : f y' ≠ f y := (Finset.mem_filter.mp hij).2
    have same (a : I) (ha : a ≠ i) : y' a = y a := by
      apply congrArg g
      funext b
      simp [flip, r, ha]
    have diag : y' i = g (flip (r i) {j}) := by
      apply congrArg g
      funext b
      simp [flip, r]
    have cross : y' i ≠ y i := by
      intro e
      apply hc
      apply congrArg f
      funext a
      by_cases ha : a = i
      · simpa only [ha] using e
      · exact same a ha
    have outer : y' = flip y {i} := by
      funext a
      by_cases ha : a = i
      · subst a
        simpa [flip] using bool_toggle cross
      · simpa [flip, ha] using same a ha
    apply Finset.mem_biUnion.mpr
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · simpa only [outer] using hc
    · apply Finset.mem_image.mpr
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      simpa only [diag] using cross
  calc
    sensitivityAt (plug f g) z ≤ (U.biUnion spread).card := Finset.card_le_card sub
    _ ≤ ∑ i ∈ U, (spread i).card := by apply Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ U, sensitivity g := by
      apply Finset.sum_le_sum
      intro i _
      calc
        (spread i).card ≤ (V i).card := by apply Finset.card_image_le
        _ ≤ sensitivity g :=
          Finset.le_sup (f := sensitivityAt g) (Finset.mem_univ (r i))
    _ = U.card * sensitivity g := by simp
    _ ≤ sensitivity f * sensitivity g :=
      Nat.mul_le_mul_right _ (show U.card ≤ sensitivity f from
        Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ y))

def Ax (I : Type) : ℕ → Type
  | 0 => Unit
  | k+1 => I × Ax I k

instance axFintype (I : Type) [Fintype I] (k : ℕ) : Fintype (Ax I k) := by
  induction k with
  | zero => exact (inferInstance : Fintype Unit)
  | succ k ih =>
    letI : Fintype (Ax I k) := ih
    exact (inferInstance : Fintype (I × Ax I k))

def power {I : Type} (f : (I → Bool) → Bool) :
    (k : ℕ) → (Ax I k → Bool) → Bool
  | 0 => fun z => z ()
  | k+1 => plug f (power f k)

def box {I K : Type} (B : K → Finset I) :
    (k : ℕ) → (Fin k → K) → Finset (Ax I k)
  | 0, _ => {()}
  | k+1, w => (B (w 0)).product (box B k (fun t => w t.succ))

private theorem unit_minimal :
    Minimal (fun z : Unit → Bool => z ()) ({()} : Finset Unit) := by
  intro A hA
  simp only [point, decide_eq_true_eq]
  constructor
  · intro h
    exact Finset.Subset.antisymm hA (Finset.singleton_subset_iff.mpr h)
  · rintro rfl
    exact Finset.mem_singleton_self _

private theorem all_words {I K : Type} [Fintype I]
    (f : (I → Bool) → Bool) (hf : f (fun _ => false) = false)
    (B : K → Finset I) (hb : ∀ a, Minimal f (B a))
    (hd : Pairwise fun a b => Disjoint (B a) (B b)) (k : ℕ) :
    power f k (fun _ => false) = false ∧
    sensitivity (power f k) ≤ sensitivity f ^ k ∧
    (∀ w, Minimal (power f k) (box B k w) ∧
      (box B k w).card = ∏ t : Fin k, (B (w t)).card) ∧
    Pairwise (fun u v => Disjoint (box B k u) (box B k v)) := by
  classical
  induction k with
  | zero =>
    refine ⟨rfl, ?_, ?_, ?_⟩
    · rw [pow_zero]
      apply Finset.sup_le
      intro x _
      calc
        sensitivityAt (power f 0) x ≤ (Finset.univ : Finset (Ax I 0)).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        _ = 1 := by change (Finset.univ : Finset Unit).card = 1; simp
    · intro w
      refine ⟨unit_minimal, ?_⟩
      change ({()} : Finset Unit).card = ∏ t : Fin 0, (B (w t)).card
      simp
    · intro u v huv
      exact (huv (Subsingleton.elim u v)).elim
  | succ k ih =>
    obtain ⟨h0,hS,hB,hD⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · change f (fun _ : I => power f k (fun _ => false)) = false
      simpa only [h0] using hf
    · calc
        sensitivity (power f (k+1)) ≤ sensitivity f * sensitivity (power f k) :=
          plug_sensitivity f (power f k)
        _ ≤ sensitivity f * sensitivity f ^ k := Nat.mul_le_mul_left _ hS
        _ = _ := by rw [pow_succ, Nat.mul_comm]
    · intro w
      let tail : Fin k → K := fun t => w t.succ
      refine ⟨plug_minimal h0 (hb (w 0)) (hB tail).1, ?_⟩
      change (B (w 0) ×ˢ box B k tail).card = ∏ t : Fin (k+1), (B (w t)).card
      rw [Finset.card_product, (hB tail).2, Fin.prod_univ_succ]
    · intro u v huv
      apply Finset.disjoint_left.mpr
      rintro ⟨i,j⟩ hu hv
      obtain ⟨hi,hj⟩ := Finset.mem_product.mp hu
      obtain ⟨hi',hj'⟩ := Finset.mem_product.mp hv
      have e : u 0 = v 0 := by
        by_contra ne
        exact Finset.disjoint_left.mp (hd ne) hi hi'
      have et : (fun t : Fin k => u t.succ) = (fun t : Fin k => v t.succ) := by
        by_contra ne
        exact Finset.disjoint_left.mp (hD ne) hj hj'
      exact huv (funext fun t => Fin.cases e (fun j => congrFun et j) t)

theorem equal_width_layer {I K : Type} [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool) (hf : f (fun _ => false) = false)
    (B : K → Finset I) (hb : ∀ a, Minimal f (B a))
    (hd : Pairwise fun a b => Disjoint (B a) (B b)) (k : ℕ) :
    ∃ (W : Finset (Fin k → K)) (d : ℕ),
      power f k (fun _ => false) = false ∧
      sensitivity (power f k) ≤ sensitivity f ^ k ∧
      Fintype.card K ^ k ≤ (k+1) ^ Fintype.card K * W.card ∧
      (∀ w ∈ W, Minimal (power f k) (box B k w) ∧ (box B k w).card = d) ∧
      Pairwise (fun u v => Disjoint (box B k u) (box B k v)) := by
  classical
  obtain ⟨h0,hs,hb',hd'⟩ := all_words f hf B hb hd k
  let hist (w : Fin k → K) (a : K) : Fin (k+1) :=
    ⟨(Finset.univ.filter (fun t => w t = a)).card, Nat.lt_succ_of_le (by
      simpa using Finset.card_le_card
        (Finset.filter_subset (fun t : Fin k => w t = a) Finset.univ))⟩
  let fiber (c : K → Fin (k+1)) :=
    Finset.univ.filter (fun w : Fin k → K => hist w = c)
  obtain ⟨c, _, hmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset (K → Fin (k+1))) (fun b => (fiber b).card)
    Finset.univ_nonempty
  refine ⟨fiber c, ∏ a : K, (B a).card ^ (c a).val, h0, hs, ?_, ?_, hd'⟩
  · have cover : (Finset.univ : Finset (Fin k → K)) ⊆ Finset.univ.biUnion fiber := by
      intro w _
      exact Finset.mem_biUnion.mpr ⟨hist w, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    calc
      Fintype.card K ^ k = (Finset.univ : Finset (Fin k → K)).card := by simp
      _ ≤ (Finset.univ.biUnion fiber).card := Finset.card_le_card cover
      _ ≤ ∑ b : K → Fin (k+1), (fiber b).card := by apply Finset.card_biUnion_le
      _ ≤ ∑ _b : K → Fin (k+1), (fiber c).card :=
        Finset.sum_le_sum fun b h => hmax b h
      _ = _ := by simp
  · intro w hw
    have ew : hist w = c := (Finset.mem_filter.mp hw).2
    refine ⟨(hb' w).1, ?_⟩
    rw [(hb' w).2, ← ew]
    calc
      (∏ t : Fin k, (B (w t)).card) =
          ∏ t : Fin k, ∏ a : K, (if w t = a then (B a).card else 1) := by simp
      _ = ∏ a : K, ∏ t : Fin k, (if w t = a then (B a).card else 1) :=
        Finset.prod_comm
      _ = _ := by
        apply Finset.prod_congr rfl
        intro a _
        simp [hist, ← Finset.prod_filter]

private theorem remove_polynomial {m r C d : ℕ}
    (h : ∀ k : ℕ, m^k ≤ C * (k+1)^d * r^k) : m ≤ r := by
  by_contra! hmr
  by_cases hr : r = 0
  · have hz : m = 0 := by simpa [hr] using h 1
    omega
  have bern (l : ℕ) : (r+l)*r^l ≤ r*m^l := by
    induction l with
    | zero => simp
    | succ l ih =>
      calc
        (r+(l+1))*r^(l+1) ≤ ((r+l)*r^l)*(r+1) := by
          rw [pow_succ]
          nlinarith only [Nat.zero_le (l*r^l)]
        _ ≤ (r*m^l)*m := Nat.mul_le_mul ih (by omega)
        _ = r*m^(l+1) := by rw [pow_succ, Nat.mul_assoc]
  let t := C*r^(d+1)*(d+2)^d+1
  have ht : 0 < t := by dsimp [t]; omega
  have hscale : t*(d+1)+1 ≤ t*(d+2) := by nlinarith only [ht]
  have low : (t*r^t)^(d+1) ≤ (r*m^t)^(d+1) := by
    apply Nat.pow_le_pow_left
    exact (Nat.mul_le_mul_right _ (show t ≤ r+t by omega)).trans (bern t)
  have aux : t^(d+1)*r^(t*(d+1)) ≤
      (C*r^(d+1)*(t*(d+2))^d)*r^(t*(d+1)) := by
    calc
      _ = (t*r^t)^(d+1) := by rw [mul_pow, ← pow_mul]
      _ ≤ (r*m^t)^(d+1) := low
      _ = r^(d+1)*m^(t*(d+1)) := by rw [mul_pow, pow_mul]
      _ ≤ r^(d+1)*(C*(t*(d+1)+1)^d*r^(t*(d+1))) :=
        Nat.mul_le_mul_left _ (h _)
      _ ≤ r^(d+1)*(C*(t*(d+2))^d*r^(t*(d+1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hscale _)))
      _ = _ := by ac_rfl
  have cancel {a b c : ℕ} (hh : a*c ≤ b*c) (hc : 0 < c) : a ≤ b := by
    by_contra! h'
    exact (not_lt_of_ge hh) (Nat.mul_lt_mul_of_pos_right h' hc)
  have cut := cancel aux (pow_pos (Nat.pos_of_ne_zero hr) _)
  have cut' : t*t^d ≤ (C*r^(d+1)*(d+2)^d)*t^d := by
    calc
      _ = t^(d+1) := by rw [pow_succ, Nat.mul_comm]
      _ ≤ _ := cut
      _ = _ := by rw [mul_pow]; ac_rfl
  have bad := cancel cut' (pow_pos ht d)
  dsimp only [t] at bad
  omega

def LayerBound (C : ℕ) : Prop :=
  ∀ (I K : Type) [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool) (B : K → Finset I) (d : ℕ),
    f (fun _ => false) = false →
    (∀ j, Minimal f (B j) ∧ (B j).card = d) →
    (Pairwise fun a b => Disjoint (B a) (B b)) →
    Fintype.card K ≤ C * sensitivity f ^ 2

private theorem normalized_square {C : ℕ} (H : LayerBound C)
    {I K : Type} [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool) (hf : f (fun _ => false) = false)
    (B : K → Finset I) (hb : ∀ a, Minimal f (B a))
    (hd : Pairwise fun a b => Disjoint (B a) (B b)) :
    Fintype.card K ≤ sensitivity f ^ 2 := by
  classical
  apply remove_polynomial (C := C) (d := Fintype.card K)
  intro k
  obtain ⟨W,d,h0,hs,hcount,hW,hD⟩ := equal_width_layer f hf B hb hd k
  have hu : W.card ≤ C * sensitivity (power f k) ^ 2 := by
    simpa using H (Ax I k) ↥W (power f k) (fun w => box B k w.val) d h0
      (fun w => hW w.val w.property)
      (fun {a b} ne => hD (fun e => ne (Subtype.ext e)))
  have sw : (sensitivity f ^ k)^2 = (sensitivity f ^ 2)^k := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm k 2]
  calc
    _ ≤ (k+1)^Fintype.card K * W.card := hcount
    _ ≤ (k+1)^Fintype.card K * (C * sensitivity (power f k)^2) :=
      Nat.mul_le_mul_left _ hu
    _ ≤ (k+1)^Fintype.card K * (C * (sensitivity f ^ k)^2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _))
    _ = _ := by rw [sw]; ac_rfl

private def translate {I : Type} (x z : I → Bool) : I → Bool :=
  fun i => if z i then !(x i) else x i

private def rooted {I : Type} (f : (I → Bool) → Bool) (x : I → Bool) :
    (I → Bool) → Bool :=
  fun z => decide (f (translate x z) ≠ f x)

private theorem rooted_block {I : Type} (f : (I → Bool) → Bool) (x : I → Bool)
    (B : Finset I) : rooted f x (point B) = true ↔ f (flip x B) ≠ f x := by
  classical
  have e : translate x (point B) = flip x B := by
    funext i
    by_cases h : i ∈ B <;> simp [translate, point, flip, h]
  simp [rooted, e]

private theorem rooted_sens {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) : sensitivity (rooted f x) ≤ sensitivity f := by
  classical
  apply Finset.sup_le
  intro z _
  refine le_trans (b := sensitivityAt f (translate x z)) ?_
    (Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ _))
  apply Finset.card_le_card
  intro i hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  intro he
  apply (Finset.mem_filter.mp hi).2
  have e : translate x (flip z {i}) = flip (translate x z) {i} := by
    funext j
    by_cases hj : j = i
    · subst j
      cases hz : z i <;> simp [translate, flip, hz]
    · simp [translate, flip, hj]
  simp only [rooted, e, he]

private theorem contains_minimal {I : Type} (f : (I → Bool) → Bool)
    (B : Finset I) (hb : f (point B) = true) : ∃ A ⊆ B, Minimal f A := by
  classical
  let S := B.powerset.filter (fun A => f (point A) = true)
  have mem {A : Finset I} : A ∈ S ↔ A ⊆ B ∧ f (point A) = true := by simp [S]
  obtain ⟨A,hA,hm⟩ := Finset.exists_min_image S Finset.card
    ⟨B, mem.mpr ⟨Finset.Subset.rfl, hb⟩⟩
  obtain ⟨hAB,ha⟩ := mem.mp hA
  refine ⟨A,hAB,?_⟩
  intro D hDA
  constructor
  · intro h
    exact Finset.eq_of_subset_of_card_le hDA (hm D (mem.mpr ⟨hDA.trans hAB,h⟩))
  · rintro rfl
    exact ha

theorem P_of_layerBound {C : ℕ} (H : LayerBound C) : P := by
  classical
  refine ⟨1, fun n f => ?_⟩
  have hs : blockSensitivity f ≤ sensitivity f ^ 2 := by
    unfold blockSensitivity
    apply Finset.sup_le
    intro x _
    unfold blockSensitivityAt
    apply Finset.sup_le
    intro blocks _
    split_ifs with h
    · have hchoose (j : ↥blocks) : ∃ A ⊆ j.val, Minimal (rooted f x) A :=
        contains_minimal _ _ ((rooted_block f x j.val).mpr (h.2 _ j.property).2)
      choose B hsub hmin using hchoose
      have dis : Pairwise fun i j => Disjoint (B i) (B j) := by
        intro i j hij
        exact (h.1 _ i.property _ j.property (fun e => hij (Subtype.ext e))).mono
          (hsub i) (hsub j)
      have ex : translate x (fun _ => false) = x := by
        funext i
        simp [translate]
      have hz : rooted f x (fun _ => false) = false := by simp [rooted, ex]
      have hh : blocks.card ≤ sensitivity (rooted f x) ^ 2 := by
        simpa using normalized_square H (rooted f x) hz B hmin dis
      exact hh.trans (Nat.pow_le_pow_left (rooted_sens f x) _)
    · exact Nat.zero_le _
  rw [one_mul]
  exact_mod_cast hs

def LogLayerBound (C a : ℕ) : Prop :=
  ∀ (I K : Type) [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool) (B : K → Finset I) (d l : ℕ),
    Fintype.card I ≤ 2^l →
    f (fun _ => false) = false →
    (∀ j, Minimal f (B j) ∧ (B j).card = d) →
    (Pairwise fun i j => Disjoint (B i) (B j)) →
    Fintype.card K ≤ C * (l+1)^a * sensitivity f ^ 2

private theorem ax_card (I : Type) [Fintype I] (k : ℕ) :
    Fintype.card (Ax I k) = Fintype.card I ^ k := by
  induction k with
  | zero =>
    change Fintype.card Unit = Fintype.card I ^ 0
    simp
  | succ k ih =>
    change Fintype.card (I × Ax I k) = Fintype.card I ^ (k+1)
    rw [Fintype.card_prod, ih, pow_succ, Nat.mul_comm]

theorem P_of_logLayerBound {C a : ℕ} (H : LogLayerBound C a) : P := by
  classical
  apply P_of_layerBound (C := 1)
  intro I K _ _ f B d hf hb hd
  rw [one_mul]
  let n := Fintype.card I
  have expbound (v : ℕ) : v ≤ 2^v := by
    induction v with
    | zero => simp
    | succ v ih =>
      rw [pow_succ]
      have pos : 0 < (2:ℕ)^v := by positivity
      omega
  apply remove_polynomial (C := C*(n+1)^a) (d := a)
  intro k
  obtain ⟨hz,hs,hboxes,hdis⟩ := all_words f hf B (fun j => (hb j).1) hd k
  have hn : Fintype.card (Ax I k) ≤ 2^(n*k) := by
    rw [ax_card, pow_mul]
    exact Nat.pow_le_pow_left (expbound n) k
  have samewidth (w : Fin k → K) : (box B k w).card = d^k := by
    rw [(hboxes w).2]
    simp only [fun j => (hb j).2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hu := H (Ax I k) (Fin k → K) (power f k) (box B k) (d^k) (n*k) hn hz
    (fun w => ⟨(hboxes w).1, samewidth w⟩) hdis
  have hc : Fintype.card K ^ k ≤ C*(n*k+1)^a * sensitivity (power f k)^2 := by
    simpa using hu
  have scal : n*k+1 ≤ (n+1)*(k+1) := by nlinarith only [Nat.zero_le n, Nat.zero_le k]
  have swap : (sensitivity f ^ k)^2 = (sensitivity f ^ 2)^k := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm k 2]
  calc
    _ ≤ C*(n*k+1)^a * sensitivity (power f k)^2 := hc
    _ ≤ (C*((n+1)*(k+1))^a) * (sensitivity f^k)^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left scal _))
        (Nat.pow_le_pow_left hs _)
    _ = _ := by
      rw [mul_pow, swap]
      exact congrArg (fun q : ℕ => q * (sensitivity f ^ 2)^k)
        (Nat.mul_assoc C ((n+1)^a) ((k+1)^a)).symm

private def push {J I : Type} (e : J ↪ I) (z : J → Bool) (i : I) : Bool :=
  decide (∃ j, e j = i ∧ z j = true)

private theorem push_at {J I : Type} (e : J ↪ I) (z : J → Bool) (q : J) :
    push e z (e q) = z q := by
  classical
  cases h : z q <;> simp [push, e.injective.eq_iff, h]

private theorem push_flip {J I : Type} (e : J ↪ I) (z : J → Bool) (q : J) :
    push e (flip z {q}) = flip (push e z) {e q} := by
  classical
  funext i
  by_cases hm : ∃ j, e j = i
  · obtain ⟨j,rfl⟩ := hm
    simp [flip, push_at, e.injective.eq_iff]
  · have hne : i ≠ e q := fun h => hm ⟨q,h.symm⟩
    have off (w : J → Bool) : push e w i = false := by
      have hn : ¬ ∃ j, e j = i ∧ w j = true :=
        fun ⟨j,hj,_⟩ => hm ⟨j,hj⟩
      simp [push, hn]
    simp [flip, hne, off]

private theorem push_point {J I : Type} (e : J ↪ I) (A : Finset J) :
    push e (point A) = point (A.map e) := by
  classical
  funext i
  have iffmem : (∃ j, e j = i ∧ point A j = true) ↔ i ∈ A.map e := by
    constructor
    · rintro ⟨j,hj,hA⟩
      exact Finset.mem_map.mpr ⟨j, by simpa [point] using hA, hj⟩
    · intro h
      obtain ⟨j,hA,hj⟩ := Finset.mem_map.mp h
      exact ⟨j,hj,by simp [point,hA]⟩
  change decide (∃ j, e j = i ∧ point A j = true) = decide (i ∈ A.map e)
  by_cases hi : i ∈ A.map e
  · simp [hi, iffmem.mpr hi]
  · simp [hi, mt iffmem.mp hi]

private theorem restrict_sens {J I : Type} [Fintype J] [Fintype I]
    (e : J ↪ I) (f : (I → Bool) → Bool) :
    sensitivity (fun z => f (push e z)) ≤ sensitivity f := by
  classical
  apply Finset.sup_le
  intro z _
  let U := Finset.univ.filter (fun j => f (push e (flip z {j})) ≠ f (push e z))
  have sub : U.map e ⊆ Finset.univ.filter
      (fun i => f (flip (push e z) {i}) ≠ f (push e z)) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    have hx : f (push e (flip z {j})) ≠ f (push e z) := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [push_flip] at hx⟩
  calc
    sensitivityAt (fun w => f (push e w)) z ≤ sensitivityAt f (push e z) := by
      simpa only [Finset.card_map] using Finset.card_le_card sub
    _ ≤ sensitivity f := Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ _)

def row {K : Type} [Fintype K] (d : ℕ) (j : K) : Finset (K × Fin d) :=
  Finset.univ.filter (fun p => p.1 = j)

def RectangleBound (C a : ℕ) : Prop :=
  ∀ (K : Type) [Fintype K] (d l : ℕ) (g : (K × Fin d → Bool) → Bool),
    Fintype.card K * d ≤ 2^l →
    g (fun _ => false) = false →
    (∀ j, Minimal g (row d j)) →
    Fintype.card K ≤ C * (l+1)^a * sensitivity g ^ 2

/-- It suffices to bound the number of rows of an exact rectangle, with no
padding or unused coordinates. A polynomial loss in its log area is allowed. -/
theorem P_of_rectangleBound {C a : ℕ} (H : RectangleBound C a) : P := by
  classical
  apply P_of_logLayerBound (C := C) (a := a)
  intro I K _ _ f B d l hl hf hb hd
  let E (j : K) : Fin d ≃ ↥(B j) :=
    (finCongr (show d = Fintype.card ↥(B j) by simpa using (hb j).2.symm)).trans
      (Fintype.equivFin ↥(B j)).symm
  let e : (K × Fin d) ↪ I := {
    toFun := fun p => (E p.1 p.2).val
    inj' := by
      rintro ⟨i,u⟩ ⟨j,v⟩ h
      change (E i u).val = (E j v).val at h
      have eq : i = j := by
        by_contra hn
        exact Finset.disjoint_left.mp (hd hn) (E i u).property (h.symm ▸ (E j v).property)
      subst j
      have huv := (E i).injective (Subtype.ext h)
      cases huv
      rfl
  }
  have mrow (j : K) : (row d j).map e = B j := by
    ext x
    constructor
    · intro hx
      obtain ⟨⟨b,t⟩,hp,rfl⟩ := Finset.mem_map.mp hx
      have he : b = j := (Finset.mem_filter.mp hp).2
      subst b
      exact (E j t).property
    · intro hx
      let v : ↥(B j) := ⟨x,hx⟩
      refine Finset.mem_map.mpr ⟨(j,(E j).symm v),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩, ?_⟩
      change ((E j) ((E j).symm v)).val = x
      simp [v]
  have hmin (j : K) : Minimal (fun z => f (push e z)) (row d j) := by
    intro A hA
    change f (push e (point A)) = true ↔ A = row d j
    have hAB : A.map e ⊆ B j := by
      rw [← mrow j]
      intro x hx
      obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_map.mpr ⟨p,hA hp,rfl⟩
    rw [push_point, (hb j).1 _ hAB, ← mrow j]
    constructor
    · intro eq
      apply Finset.Subset.antisymm hA
      intro p hp
      have hmem : e p ∈ (row d j).map e := Finset.mem_map.mpr ⟨p,hp,rfl⟩
      rw [← eq] at hmem
      obtain ⟨q,hq,he⟩ := Finset.mem_map.mp hmem
      exact e.injective he ▸ hq
    · rintro rfl
      rfl
  have size : Fintype.card K * d ≤ Fintype.card I := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using
      Fintype.card_le_of_injective e e.injective
  have zero : push e (fun _ => false) = (fun _ => false) := by
    funext i
    simp [push]
  have hz : f (push e (fun _ => false)) = false := by rwa [zero]
  exact (H K d l (fun z => f (push e z)) (size.trans hl) hz hmin).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (restrict_sens e f) _))

end

end EqualWidthTensor



end Problem

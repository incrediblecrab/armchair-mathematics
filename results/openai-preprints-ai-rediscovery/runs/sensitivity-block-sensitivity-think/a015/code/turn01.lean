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

namespace CeilingSeed

variable {I : Type} [Fintype I] [DecidableEq I]

def roof (f : Finset I → Bool) (X : Finset I) : Finset I :=
  Finset.univ.filter fun i => f (insert i X) = true

def down (f : Finset I → Bool) (X : Finset I) : Finset I :=
  X.filter fun i => f (X.erase i) ≠ f X

variable {f : Finset I → Bool}

private theorem memRoof {i : I} {X : Finset I} :
    i ∈ roof f X ↔ f (insert i X) = true := by
  simp [roof]

private theorem selfRoof {X : Finset I} (hx : f X = true) : X ⊆ roof f X := by
  intro i hi
  exact memRoof.mpr (by simpa only [Finset.insert_eq_of_mem hi] using hx)

private def Frozen (f : Finset I → Bool) : Prop :=
  ∀ (X : Finset I) (i : I), i ∈ X → f X = false → f (X.erase i) = true →
    roof f X = ∅ ∧ down f X = {i}

private theorem frozen_of_budget {s : ℕ} (hs : 0 < s)
    (h0 : ∀ X, f X = false → (roof f X).card + s * (down f X).card ≤ s) :
    Frozen f := by
  intro X i hi hx he
  have hm : i ∈ down f X := by simp [down, hi, hx, he]
  have h1 : 1 ≤ (down f X).card := Finset.card_pos.mpr ⟨i, hm⟩
  have hm1 := Nat.mul_le_mul_left s h1
  simp only [Nat.mul_one] at hm1
  have hb := h0 X hx
  have h2 : (down f X).card ≤ 1 := by
    by_contra! hn
    have hm2 := Nat.mul_le_mul_left s (show 2 ≤ (down f X).card by omega)
    rw [Nat.mul_two] at hm2
    omega
  refine ⟨Finset.card_eq_zero.mp (by omega), ?_⟩
  exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hm)
    (by simpa using h2)).symm

private theorem roof_step (fr : Frozen f) {X : Finset I} {i : I}
    (hx : f X = true) (hy : f (insert i X) = true) :
    roof f (insert i X) = roof f X := by
  by_cases hi : i ∈ X
  · rw [Finset.insert_eq_of_mem hi]
  ext j
  rw [memRoof, memRoof]
  by_cases hj : j ∈ X
  · rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (a := i) hj),
        Finset.insert_eq_of_mem hj, hy, hx]
  by_cases hji : j = i
  · subst j
    simp [hy]
  have hij := Ne.symm hji
  have ej : (insert j (insert i X)).erase j = insert i X := by simp [hji, hj]
  have ei : (insert j (insert i X)).erase i = insert j X := by
    rw [Finset.insert_comm j i]
    simp [hij, hi]
  constructor
  · intro hboth
    by_contra hn
    have hz : f (insert j X) = false := by cases e : f (insert j X) <;> simp_all
    have dead := fr (insert j X) j (Finset.mem_insert_self _ _) hz
      (by simpa [hj] using hx)
    have hm : i ∈ roof f (insert j X) := memRoof.mpr (by
      rw [Finset.insert_comm i j]
      exact hboth)
    simpa [dead.1] using hm
  · intro hz
    by_contra hn
    have hb : f (insert j (insert i X)) = false := by
      cases e : f (insert j (insert i X)) <;> simp_all
    have dead := fr (insert j (insert i X)) j (Finset.mem_insert_self _ _) hb
      (by simpa only [ej] using hy)
    have him : i ∈ insert j (insert i X) :=
      Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hm : i ∈ down f (insert j (insert i X)) := by
      simp [down, him, ei, hz, hb]
    rw [dead.2] at hm
    exact hij (Finset.mem_singleton.mp hm)

private theorem interval_true (fr : Frozen f) {A U : Finset I}
    (ha : f A = true) (hAU : A ⊆ U) (hu : U ⊆ roof f A) :
    f U = true ∧ roof f U = roof f A := by
  have grow (D : Finset I) : D ⊆ roof f A →
      f (D ∪ A) = true ∧ roof f (D ∪ A) = roof f A := by
    induction D using Finset.induction_on with
    | empty =>
      intro _
      simpa using And.intro ha (rfl : roof f A = roof f A)
    | @insert i D _ ih =>
      intro hd
      obtain ⟨hx, hr⟩ := ih ((Finset.subset_insert i D).trans hd)
      have hi : i ∈ roof f (D ∪ A) := by
        rw [hr]
        exact hd (Finset.mem_insert_self _ _)
      have hy := memRoof.mp hi
      simpa only [Finset.insert_union] using And.intro hy ((roof_step fr hx hy).trans hr)
  simpa only [Finset.union_eq_left.mpr hAU] using grow U hu

private theorem near_roof (fr : Frozen f) {A U : Finset I}
    (ha : f A = true) (hu : f U = true) (hau : A ⊆ U)
    (hc : (U \ roof f A).card ≤ 1) : roof f U = roof f A := by
  by_cases hsub : U ⊆ roof f A
  · exact (interval_true fr ha hau hsub).2
  obtain ⟨i, hi, hn⟩ : ∃ i ∈ U, i ∉ roof f A := by
    by_contra! h
    exact hsub (by intro j hj; exact h j hj)
  have he : U \ roof f A = {i} :=
    (Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hi, hn⟩))
      (by simpa using hc)).symm
  let V := U ∩ roof f A
  have hav : A ⊆ V := by
    intro k hk
    exact Finset.mem_inter.mpr ⟨hau hk, selfRoof ha hk⟩
  have hvr : V ⊆ roof f A := by intro k hk; exact (Finset.mem_inter.mp hk).2
  obtain ⟨hv, hr⟩ := interval_true fr ha hav hvr
  have ins : insert i V = U := by
    ext k
    by_cases hki : k = i
    · subst k
      simp [hi]
    · have hnot : k ∉ U \ roof f A := by rw [he]; simpa using hki
      simp only [Finset.mem_insert, V, Finset.mem_inter]
      constructor
      · rintro (h | h)
        · exact (hki h).elim
        · exact h.1
      · intro hk
        refine Or.inr ⟨hk, ?_⟩
        by_contra hk'
        exact hnot (Finset.mem_sdiff.mpr ⟨hk, hk'⟩)
  have hs := roof_step fr hv (show f (insert i V) = true by simpa only [ins] using hu)
  rw [ins] at hs
  exact hs.trans hr

private theorem two_conflicts (fr : Frozen f) {A B : Finset I}
    (ha : f A = true) (hb : f B = true) (hne : roof f A ≠ roof f B) :
    2 ≤ ((Finset.univ \ roof f A) ∩ B).card + ((Finset.univ \ roof f B) ∩ A).card := by
  let U := A ∪ B
  have hAU : A ⊆ U := by intro i hi; exact Finset.mem_union_left _ hi
  have hBU : B ⊆ U := by intro i hi; exact Finset.mem_union_right _ hi
  have clean (X Y : Finset I) (hx : f X = true) :
      (X ∪ Y) \ roof f X = (Finset.univ \ roof f X) ∩ Y := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter,
      Finset.mem_univ, true_and]
    have h : i ∈ X → i ∈ roof f X := fun hi => selfRoof hx hi
    tauto
  have eA : U \ roof f A = (Finset.univ \ roof f A) ∩ B := clean A B ha
  have eB : U \ roof f B = (Finset.univ \ roof f B) ∩ A := by
    change (A ∪ B) \ roof f B = _
    rw [Finset.union_comm A B]
    exact clean B A hb
  rw [← eA, ← eB]
  by_contra! hn
  have sub (X : Finset I) (hz : (U \ roof f X).card = 0) : U ⊆ roof f X := by
    intro i hi
    by_contra h
    have hm : i ∈ U \ roof f X := Finset.mem_sdiff.mpr ⟨hi, h⟩
    simpa [Finset.card_eq_zero.mp hz] using hm
  have hz : (U \ roof f A).card = 0 ∨ (U \ roof f B).card = 0 := by omega
  have hu : f U = true := by
    rcases hz with h | h
    · exact (interval_true fr ha hAU (sub A h)).1
    · exact (interval_true fr hb hBU (sub B h)).1
  exact hne ((near_roof fr ha hu hAU (by omega)).symm.trans
    (near_roof fr hb hu hBU (by omega)))

private theorem roof_cover (fr : Frozen f) {s : ℕ} (hroot : f ∅ = false)
    (h0 : ∀ X, f X = false → (roof f X).card + s * (down f X).card ≤ s)
    (T : Finset I) :
    ∃ H : Finset I, H.card ≤ s ∧
      ∀ A, f A = true → roof f A = T → (H ∩ A).Nonempty := by
  classical
  let Q := Finset.univ.filter fun X : Finset I => X ⊆ T ∧ f X = false
  have q0 : ∅ ∈ Q := by simp [Q, hroot]
  obtain ⟨X, hX, hmax⟩ := Q.exists_max_image (fun X => X.card) ⟨∅, q0⟩
  have ht : X ⊆ T ∧ f X = false := (Finset.mem_filter.mp hX).2
  refine ⟨T \ X, ?_, ?_⟩
  · have sub : T \ X ⊆ roof f X := by
      intro i hi
      obtain ⟨hiT, hiX⟩ := Finset.mem_sdiff.mp hi
      apply memRoof.mpr
      by_contra hn
      have hz : f (insert i X) = false := by cases e : f (insert i X) <;> simp_all
      have hsub : insert i X ⊆ T := by
        intro j hj
        rcases Finset.mem_insert.mp hj with h | h
        · simpa only [h] using hiT
        · exact ht.1 h
      have hq : insert i X ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub, hz⟩
      have hh := hmax (insert i X) hq
      simpa [hiX] using hh
    exact (Finset.card_le_card sub).trans (by have h := h0 X ht.2; omega)
  · intro A ha hr
    by_contra hnone
    have hAX : A ⊆ X := by
      intro i hi
      by_contra hn
      have hiT : i ∈ T := by rw [← hr]; exact selfRoof ha hi
      exact hnone ⟨i, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hiT, hn⟩, hi⟩⟩
    have hXR : X ⊆ roof f A := by rw [hr]; exact ht.1
    have hx := (interval_true fr ha hAX hXR).1
    simp [ht.2] at hx

private theorem guard_bound (fr : Frozen f) {s : ℕ} (hroot : f ∅ = false)
    (h1 : ∀ X, f X = true →
      (Finset.univ \ roof f X).card + s * (down f X).card ≤ s ^ 2) :
    ∀ A, f A = true → (Finset.univ \ roof f A).card + s ≤ s ^ 2 := by
  intro A
  induction A using Finset.induction_on with
  | empty => intro ha; simp [hroot] at ha
  | @insert i X hi ih =>
    intro hy
    by_cases hx : f X = true
    · rw [roof_step fr hx hy]
      exact ih hx
    · have hm : i ∈ down f (insert i X) := by simp [down, hi, hy, hx]
      have hc : 1 ≤ (down f (insert i X)).card := Finset.card_pos.mpr ⟨i, hm⟩
      have hmul := Nat.mul_le_mul_left s hc
      simp only [Nat.mul_one] at hmul
      exact (Nat.add_le_add_left hmul _).trans (h1 _ hy)

private theorem count_load {J : Type} [Fintype J] (B : J → Finset I) (w : J → ℝ)
    (hl : ∀ i, (∑ j, if i ∈ B j then w j else 0) ≤ 1) (T : Finset I) :
    (∑ j, w j * ((T ∩ B j).card : ℝ)) ≤ T.card := by
  classical
  have eqn (j : J) : w j * ((T ∩ B j).card : ℝ) =
      ∑ i ∈ T, if i ∈ B j then w j else 0 := by
    rw [← Finset.sum_filter]
    have he : T.filter (fun i => i ∈ B j) = T ∩ B j := by ext i; simp
    simp [he, nsmul_eq_mul, mul_comm]
  calc
    _ = ∑ j, ∑ i ∈ T, if i ∈ B j then w j else 0 :=
      Finset.sum_congr rfl fun j _ => eqn j
    _ = ∑ i ∈ T, ∑ j, if i ∈ B j then w j else 0 := Finset.sum_comm
    _ ≤ ∑ _i ∈ T, (1 : ℝ) := Finset.sum_le_sum fun i _ => hl i
    _ = _ := by simp

/-- At side-price ratio `q = L = s`, no table has fractional packing mass
strictly above `s²`. In particular this excludes the remaining `(3,3)` budget.
The accepting blocks need not be disjoint, distinct, or minimal. -/
theorem no_ceiling_seed {J : Type} [Fintype J] (s : ℕ) (hs : 0 < s)
    (f : Finset I → Bool) (hroot : f ∅ = false)
    (h0 : ∀ X, f X = false → (roof f X).card + s * (down f X).card ≤ s)
    (h1 : ∀ X, f X = true →
      (Finset.univ \ roof f X).card + s * (down f X).card ≤ s ^ 2)
    (B : J → Finset I) (hb : ∀ j, f (B j) = true)
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hl : ∀ i, (∑ j, if i ∈ B j then w j else 0) ≤ 1) :
    (∑ j, w j) ≤ (s : ℝ) ^ 2 := by
  classical
  have fr := frozen_of_budget hs h0
  choose H hH hit using fun j : J => roof_cover fr hroot h0 (roof f (B j))
  let G (j : J) := Finset.univ \ roof f (B j)
  let C (j k : J) : ℝ := ((G j ∩ B k).card : ℝ) + ((H j ∩ B k).card : ℝ)
  have row (j : J) : (∑ k, w k * C j k) ≤ (s : ℝ) ^ 2 := by
    have cap : (G j).card + (H j).card ≤ s ^ 2 :=
      (Nat.add_le_add_left (hH j) _).trans (guard_bound fr hroot h1 _ (hb j))
    dsimp only [C]
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib]
    exact (add_le_add (count_load B w hl (G j)) (count_load B w hl (H j))).trans
      (by exact_mod_cast cap)
  have pair (j k : J) : (2 : ℝ) ≤ C j k + C k j := by
    by_cases h : roof f (B k) = roof f (B j)
    · have a : 1 ≤ (H j ∩ B k).card := Finset.card_pos.mpr (hit j _ (hb k) h)
      have b : 1 ≤ (H k ∩ B j).card := Finset.card_pos.mpr (hit k _ (hb j) h.symm)
      have ar : (1 : ℝ) ≤ ((H j ∩ B k).card : ℝ) := by exact_mod_cast a
      have br : (1 : ℝ) ≤ ((H k ∩ B j).card : ℝ) := by exact_mod_cast b
      dsimp only [C]
      linarith [Nat.cast_nonneg (α := ℝ) (G j ∩ B k).card,
        Nat.cast_nonneg (α := ℝ) (G k ∩ B j).card]
    · have a : 2 ≤ (G j ∩ B k).card + (G k ∩ B j).card :=
        two_conflicts fr (hb j) (hb k) (Ne.symm h)
      have ar : (2 : ℝ) ≤ ((G j ∩ B k).card : ℝ) + ((G k ∩ B j).card : ℝ) := by
        exact_mod_cast a
      dsimp only [C]
      linarith [Nat.cast_nonneg (α := ℝ) (H j ∩ B k).card,
        Nat.cast_nonneg (α := ℝ) (H k ∩ B j).card]
  let W := ∑ j, w j
  let S := ∑ j, w j * ∑ k, w k * C j k
  have cross : (∑ j, w j * ∑ k, w k * C k j) = S := by
    dsimp only [S]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  have dbl : W * (W * 2) ≤ S + S := by
    calc
      _ = ∑ j, w j * ∑ k, w k * 2 := by simp only [W, Finset.sum_mul]
      _ ≤ ∑ j, w j * ∑ k, w k * (C j k + C k j) := by
        apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_left _ (hw j)
        exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (pair j k) (hw k)
      _ = S + (∑ j, w j * ∑ k, w k * C k j) := by
        simp only [S, mul_add, Finset.sum_add_distrib]
      _ = S + S := by rw [cross]
  have cap : S ≤ W * (s : ℝ) ^ 2 := by
    dsimp only [S, W]
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (row j) (hw j)
  change W ≤ (s : ℝ) ^ 2
  by_contra! hn
  have hp : 0 < W := lt_of_le_of_lt (sq_nonneg _) hn
  have hlt := mul_lt_mul_of_pos_left hn hp
  nlinarith only [dbl, cap, hlt]

end CeilingSeed



end Problem

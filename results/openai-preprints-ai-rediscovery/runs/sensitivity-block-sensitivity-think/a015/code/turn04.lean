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

namespace BiasedFace

variable {I : Type} [DecidableEq I]

private def density (p : ℝ) : List I → (Finset I → Bool) → ℝ
  | [], g => if g ∅ = true then 1 else 0
  | i :: L, g =>
    (1 - p) * density p L g + p * density p L (fun X => g (insert i X))

private def Live (T : Finset I) (g : Finset I → Bool) : Prop :=
  ∃ X ⊆ T, g X = true

private theorem dead {T : Finset I} {g : Finset I → Bool} (h : ¬ Live T g)
    {X : Finset I} (hx : X ⊆ T) : g X = false := by
  cases e : g X with
  | false => rfl
  | true => exact (h ⟨X, hx, e⟩).elim

private theorem split_live {T : Finset I} {i : I} {g : Finset I → Bool}
    (h : Live (insert i T) g) : Live T g ∨ Live T (fun X => g (insert i X)) := by
  obtain ⟨X, hX, hx⟩ := h
  by_cases hi : i ∈ X
  · refine Or.inr ⟨X.erase i, ?_, ?_⟩
    · intro k hk
      obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hk
      exact (Finset.mem_insert.mp (hX hm)).resolve_left hne
    · simpa only [Finset.insert_erase hi] using hx
  · refine Or.inl ⟨X, ?_, hx⟩
    intro k hk
    exact (Finset.mem_insert.mp (hX hk)).resolve_left (fun e => hi (e ▸ hk))

private structure Star (T : Finset I) (g : Finset I → Bool)
    (X A D : Finset I) : Prop where
  inside : X ⊆ T
  coords : A ⊆ T
  hit : g X = true
  adds : ∀ k ∈ A, k ∉ X ∧ g (insert k X) = false
  dels : ∀ k ∈ D, k ∈ X ∧ g (X.erase k) = false

private theorem leftStar {T X A D : Finset I} {g : Finset I → Bool}
    (i : I) (h : Star T g X A D) : Star (insert i T) g X A D :=
  ⟨h.inside.trans (Finset.subset_insert _ _), h.coords.trans (Finset.subset_insert _ _),
    h.hit, h.adds, h.dels⟩

private theorem rightStar {T X A D : Finset I} {i : I} {g : Finset I → Bool}
    (hi : i ∉ T) (h : Star T (fun Y => g (insert i Y)) X A D) :
    Star (insert i T) g (insert i X) A D := by
  refine ⟨Finset.insert_subset_insert i h.inside,
    h.coords.trans (Finset.subset_insert _ _), h.hit, ?_, ?_⟩
  · intro k hk
    have hki : k ≠ i := fun e => hi (e ▸ h.coords hk)
    obtain ⟨hout, hz⟩ := h.adds k hk
    refine ⟨by simpa [hki] using hout, ?_⟩
    rw [Finset.insert_comm k i]
    exact hz
  · intro k hk
    obtain ⟨hm, hz⟩ := h.dels k hk
    have hik : i ≠ k := fun e => hi (e ▸ h.inside hm)
    have ee : (insert i X).erase k = insert i (X.erase k) := by
      ext j
      by_cases hj : j = i
      · subst j; simp [hik]
      · simp [hj]
    exact ⟨Finset.mem_insert_of_mem hm, ee ▸ hz⟩

private theorem density_nonneg (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (L : List I) :
    ∀ g, 0 ≤ density p L g := by
  induction L with
  | nil =>
    intro g
    simp only [density]
    split <;> norm_num
  | cons i L ih =>
    intro g
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hp') (ih _)) (mul_nonneg hp (ih _))

private theorem trace (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (L : List I) :
    ∀ g : Finset I → Bool, L.Nodup → Live L.toFinset g →
      ∃ X A D, Star L.toFinset g X A D ∧
        (1 - p) ^ A.card * p ^ D.card ≤ density p L g := by
  induction L with
  | nil =>
    intro g _ ⟨X, hX, hx⟩
    have he : X = ∅ := by simpa using hX
    subst X
    refine ⟨∅, ∅, ∅, ⟨by simp, by simp, hx, by simp, by simp⟩, ?_⟩
    simp [density, hx]
  | cons i L ih =>
    intro g hn hLive
    obtain ⟨hnot, hn'⟩ := List.nodup_cons.mp hn
    have hi : i ∉ L.toFinset := by simpa using hnot
    let r := fun X : Finset I => g (insert i X)
    simp only [List.toFinset_cons] at hLive ⊢
    change ∃ X A D, Star (insert i L.toFinset) g X A D ∧
      (1-p)^A.card * p^D.card ≤ (1-p)*density p L g + p*density p L r
    have hnp := sub_nonneg.mpr hp'
    by_cases hL : Live L.toFinset g
    · obtain ⟨X,A,D,st,bd⟩ := ih g hn' hL
      by_cases hR : Live L.toFinset r
      · by_cases cmp : density p L g ≤ density p L r
        · refine ⟨X,A,D,leftStar i st,bd.trans ?_⟩
          nlinarith only [mul_nonneg hp (sub_nonneg.mpr cmp)]
        · obtain ⟨Y,E,F,sr,br⟩ := ih r hn' hR
          refine ⟨insert i Y,E,F,rightStar hi sr,br.trans ?_⟩
          nlinarith only [mul_nonneg hnp (sub_nonneg.mpr (le_of_not_ge cmp))]
      · have si := leftStar i st
        have hia : i ∉ A := fun h => hi (st.coords h)
        have hix : i ∉ X := fun h => hi (st.inside h)
        refine ⟨X,insert i A,D,⟨si.inside,Finset.insert_subset_insert i st.coords,
          st.hit,?_,st.dels⟩,?_⟩
        · intro k hk
          rcases Finset.mem_insert.mp hk with e | e
          · subst k; exact ⟨hix, dead hR st.inside⟩
          · exact st.adds k e
        · have e : (insert i A).card = A.card + 1 := by simp [hia]
          rw [e, pow_succ]
          calc
            _ = (1-p) * ((1-p)^A.card * p^D.card) := by ring
            _ ≤ (1-p)*density p L g := mul_le_mul_of_nonneg_left bd hnp
            _ ≤ _ := le_add_of_nonneg_right (mul_nonneg hp (density_nonneg p hp hp' L r))
    · have hR : Live L.toFinset r := (split_live hLive).resolve_left hL
      obtain ⟨X,A,D,st,bd⟩ := ih r hn' hR
      have si : Star (insert i L.toFinset) g (insert i X) A D := rightStar hi st
      have hix : i ∉ X := fun h => hi (st.inside h)
      have hid : i ∉ D := fun h => hix (st.dels i h).1
      refine ⟨insert i X,A,insert i D,⟨si.inside,si.coords,si.hit,si.adds,?_⟩,?_⟩
      · intro k hk
        rcases Finset.mem_insert.mp hk with e | e
        · subst k
          exact ⟨Finset.mem_insert_self _ _, by simpa [hix] using dead hL st.inside⟩
        · exact si.dels k e
      · have e : (insert i D).card = D.card + 1 := by simp [hid]
        rw [e, pow_succ]
        calc
          _ = p * ((1-p)^A.card * p^D.card) := by ring
          _ ≤ p*density p L r := mul_le_mul_of_nonneg_left bd hp
          _ ≤ _ := le_add_of_nonneg_left (mul_nonneg hnp (density_nonneg p hp hp' L g))

private theorem total_density {J : Type} (E : Finset J)
    (p s : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (L : List I) :
    ∀ g : J → Finset I → Bool,
      (∀ X ⊆ L.toFinset, (∑ j ∈ E, if g j X = true then (1 : ℝ) else 0) ≤ s) →
      (∑ j ∈ E, density p L (g j)) ≤ s := by
  induction L with
  | nil =>
    intro g h
    exact h ∅ (by simp)
  | cons i L ih =>
    intro g h
    simp only [List.toFinset_cons] at h
    have l := ih g (fun X hx => h X (hx.trans (Finset.subset_insert _ _)))
    have r := ih (fun j X => g j (insert i X))
      (fun X hx => h (insert i X) (Finset.insert_subset_insert _ hx))
    simp only [density, Finset.sum_add_distrib, ← Finset.mul_sum]
    calc
      _ ≤ (1-p)*s + p*s := add_le_add
        (mul_le_mul_of_nonneg_left l (sub_nonneg.mpr hp')) (mul_le_mul_of_nonneg_left r hp)
      _ = s := by ring

def up [Fintype I] (f : Finset I → Bool) (X : Finset I) : Finset I :=
  Finset.univ.filter fun i => i ∉ X ∧ f (insert i X) ≠ f X

def down (f : Finset I → Bool) (X : Finset I) : Finset I :=
  X.filter fun i => f (X.erase i) ≠ f X

/-- Each direction outside a maximal rejecting face gives a nonempty accepting
slice. The slice has already spent one sensitive deletion to enter the face. -/
theorem certificate_of_bias [Fintype I] (f : Finset I → Bool)
    {p q c t : ℝ} {b : ℕ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q)
    (hroot : f ∅ = false)
    (h0 : ∀ X, f X = false → (up f X).card ≤ b)
    (h1 : ∀ X, f X = true →
      ((up f X).card : ℝ) + q * ((down f X).card : ℝ) ≤ t)
    (price : ∀ a d : ℕ, (a : ℝ) + q * ((d : ℝ) + 1) ≤ t →
      c ≤ (1-p)^a * p^d) :
    ∃ H : Finset I, (H.card : ℝ) * c ≤ b ∧
      ∀ X, f X = true → (H ∩ X).Nonempty := by
  classical
  let Q := Finset.univ.filter fun T : Finset I => ∀ X ⊆ T, f X = false
  have e0 : ∅ ∈ Q := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro X hx
    have e : X = ∅ := by simpa using hx
    simpa [e] using hroot
  obtain ⟨M, hm, hmax⟩ := Q.exists_max_image (fun T => T.card) ⟨∅,e0⟩
  have flat : ∀ X ⊆ M, f X = false := (Finset.mem_filter.mp hm).2
  let H := Finset.univ \ M
  let L := M.toList
  have el : L.toFinset = M := by ext k; simp [L]
  have hn : L.Nodup := M.nodup_toList
  let g (i : I) (X : Finset I) := f (insert i X)
  have lower (i : I) (hi : i ∈ H) : c ≤ density p L (g i) := by
    have hout : i ∉ M := (Finset.mem_sdiff.mp hi).2
    have live : Live L.toFinset (g i) := by
      rw [el]
      by_contra he
      have nope : ¬ Live (insert i M) f := fun hh =>
        (split_live hh).elim (fun ⟨X,hx,e⟩ => by simp [flat X hx] at e) he
      have hQ : insert i M ∈ Q :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ hx => dead nope hx⟩
      have bad := hmax (insert i M) hQ
      simp [hout] at bad
    obtain ⟨X,A,D,st,bd⟩ := trace p hp hp' L (g i) hn live
    have hx : X ⊆ M := el ▸ st.inside
    have hix : i ∉ X := fun e => hout (hx e)
    have hid : i ∉ D := fun e => hix (st.dels i e).1
    have sy : f (insert i X) = true := st.hit
    have aux : Star (insert i L.toFinset) f (insert i X) A D :=
      rightStar (by simpa only [el] using hout) st
    have suba : A ⊆ up f (insert i X) := by
      intro k hk
      obtain ⟨outside, no⟩ := aux.adds k hk
      have edge : f (insert k (insert i X)) ≠ f (insert i X) := by simp [no, sy]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, outside, edge⟩
    have subd : insert i D ⊆ down f (insert i X) := by
      intro k hk
      rcases Finset.mem_insert.mp hk with e | e
      · subst k; simp [down, hix, flat X hx, sy]
      · obtain ⟨inside, no⟩ := aux.dels k e
        simp [down, inside, no, sy]
    have au : (A.card : ℝ) ≤ (up f (insert i X)).card := by
      exact_mod_cast Finset.card_le_card suba
    have dn : (D.card : ℝ) + 1 ≤ (down f (insert i X)).card := by
      have e := Finset.card_le_card subd
      simp [hid] at e
      exact_mod_cast e
    exact (price A.card D.card
      ((add_le_add au (mul_le_mul_of_nonneg_left dn hq)).trans (h1 _ sy))).trans bd
  have upper : (∑ i ∈ H, density p L (g i)) ≤ (b : ℝ) := by
    apply total_density H p (b : ℝ) hp hp' L g
    intro X hX
    rw [el] at hX
    have fx := flat X hX
    have sub : H.filter (fun i => g i X = true) ⊆ up f X := by
      intro i hi
      obtain ⟨hm',ht⟩ := Finset.mem_filter.mp hi
      have hix : i ∉ X := fun e => (Finset.mem_sdiff.mp hm').2 (hX e)
      have hh : f (insert i X) = true := ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hix, by simp [hh, fx]⟩
    have e := (Finset.card_le_card sub).trans (h0 X fx)
    rw [← Finset.sum_filter]
    simpa using (show (((H.filter (fun i => g i X = true)).card : ℝ)) ≤ (b : ℝ) by
      exact_mod_cast e)
  refine ⟨H, ?_, ?_⟩
  · have hh := (Finset.sum_le_sum lower).trans upper
    simpa [nsmul_eq_mul] using hh
  · intro X hX
    by_contra he
    have hsub : X ⊆ M := by
      intro k hk
      by_contra hkm
      exact he ⟨k, Finset.mem_inter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hkm⟩, hk⟩⟩
    simp [flat X hsub] at hX

private theorem local_price (q : ℝ) (hq : 0 < q) (hq' : q < 1) (a d : ℕ)
    (h : (a : ℝ) + q * ((d : ℝ) + 1) ≤ 3*q) :
    (64/169 : ℝ) ≤ (1-(8/13 : ℝ))^a * (8/13 : ℝ)^d := by
  by_cases ha : a = 0
  · subst a
    have hd : d ≤ 2 := by
      by_contra! e
      have ed : (3 : ℝ) ≤ d := by exact_mod_cast (show 3 ≤ d by omega)
      have hm := mul_le_mul_of_nonneg_left ed hq.le
      push_cast at h
      linarith
    interval_cases d <;> norm_num
  · have ea : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
    have hd : d = 0 := by
      by_contra e
      have ed : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
      have hm := mul_le_mul_of_nonneg_left ed hq.le
      linarith
    subst d
    have ha' : a = 1 := by
      by_contra e
      have ed : (2 : ℝ) ≤ a := by exact_mod_cast (show 2 ≤ a by omega)
      push_cast at h
      linarith
    subst a
    norm_num

theorem seven_coordinate_certificate [Fintype I] (f : Finset I → Bool)
    (q : ℝ) (hq : 0 < q) (hq' : q < 1) (hroot : f ∅ = false)
    (h0 : ∀ X, f X = false → (up f X).card ≤ 3)
    (h1 : ∀ X, f X = true →
      ((up f X).card : ℝ) + q * ((down f X).card : ℝ) ≤ 3*q) :
    ∃ H : Finset I, H.card ≤ 7 ∧ ∀ X, f X = true → (H ∩ X).Nonempty := by
  obtain ⟨H, cap, hit⟩ := certificate_of_bias f (p := 8/13) (c := 64/169)
    (by norm_num) (by norm_num) hq.le hroot h0 h1 (local_price q hq hq')
  refine ⟨H, ?_, hit⟩
  by_contra! e
  have he : (8 : ℝ) ≤ H.card := by exact_mod_cast (show 8 ≤ H.card by omega)
  norm_num at cap
  linarith

theorem fractional_mass_le_seven [Fintype I] {J : Type} [Fintype J]
    (f : Finset I → Bool) (q : ℝ) (hq : 0 < q) (hq' : q < 1)
    (hroot : f ∅ = false)
    (h0 : ∀ X, f X = false → (up f X).card ≤ 3)
    (h1 : ∀ X, f X = true →
      ((up f X).card : ℝ) + q * ((down f X).card : ℝ) ≤ 3*q)
    (B : J → Finset I) (hb : ∀ j, f (B j) = true)
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hl : ∀ i, (∑ j, if i ∈ B j then w j else 0) ≤ 1) :
    (∑ j, w j) ≤ 7 := by
  classical
  obtain ⟨H, hH, hit⟩ := seven_coordinate_certificate f q hq hq' hroot h0 h1
  calc
    (∑ j, w j) ≤ ∑ j, ∑ i ∈ H, if i ∈ B j then w j else 0 := by
      apply Finset.sum_le_sum
      intro j _
      obtain ⟨i, hi⟩ := hit _ (hb j)
      obtain ⟨hiH, hiB⟩ := Finset.mem_inter.mp hi
      calc
        w j = (if i ∈ B j then w j else 0) := (if_pos hiB).symm
        _ ≤ _ := Finset.single_le_sum
          (f := fun k => if k ∈ B j then w j else 0)
          (fun k _ => by split <;> first | exact hw j | exact le_rfl) hiH
    _ = ∑ i ∈ H, ∑ j, if i ∈ B j then w j else 0 := Finset.sum_comm
    _ ≤ ∑ _i ∈ H, (1 : ℝ) := Finset.sum_le_sum fun i _ => hl i
    _ = (H.card : ℝ) := by simp
    _ ≤ 7 := by exact_mod_cast hH

end BiasedFace



end Problem

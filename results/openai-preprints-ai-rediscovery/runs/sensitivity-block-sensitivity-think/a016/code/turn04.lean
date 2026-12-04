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

namespace TenSheets

def Cube : ℕ → Type
  | 0 => Unit
  | n + 1 => Bool × Cube n

def side {n : ℕ} {α : Type} (f : Cube (n + 1) → α) (b : Bool)
    (x : Cube n) : α := f (b, x)

def total : (n : ℕ) → (Cube n → ℤ) → ℤ
  | 0, f => f ()
  | n + 1, f => total n (side f false) + total n (side f true)

def bit (b : Bool) : ℤ := if b then 1 else 0

def gap (a b : Bool) : ℤ := if a = b then 0 else 1

def degree : (n : ℕ) → (Cube n → Bool) → Cube n → ℤ
  | 0, _, _ => 0
  | n + 1, f, x =>
    degree n (side f x.1) x.2 + gap (f x) (f (!x.1, x.2))

private def mass (n : ℕ) (f : Cube n → Bool) : ℤ :=
  total n fun x => bit (f x)

private def edges : (n : ℕ) → (Cube n → Bool) → ℤ
  | 0, _ => 0
  | n + 1, f =>
    edges n (side f false) + edges n (side f true) +
      total n (fun x => gap (side f false x) (side f true x))

private theorem total_const (n : ℕ) (a : ℤ) :
    total n (fun _ => a) = 2^n * a := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    change total n (fun _ => a) + total n (fun _ => a) = _
    rw [ih, pow_succ]
    ring

private theorem total_add (n : ℕ) (f g : Cube n → ℤ) :
    total n (fun x => f x + g x) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change total n (fun x => side f false x + side g false x) +
      total n (fun x => side f true x + side g true x) =
      (total n (side f false) + total n (side f true)) +
      (total n (side g false) + total n (side g true))
    rw [ih, ih]
    ring

private theorem total_mul (a : ℤ) (n : ℕ) (f : Cube n → ℤ) :
    total n (fun x => a * f x) = a * total n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change total n (fun x => a * side f false x) +
      total n (fun x => a * side f true x) = _
    rw [ih, ih]
    exact (mul_add _ _ _).symm

private theorem total_mono (n : ℕ) (f g : Cube n → ℤ) (h : ∀ x, f x ≤ g x) :
    total n f ≤ total n g := by
  induction n with
  | zero => exact h ()
  | succ n ih =>
    exact add_le_add
      (ih (side f false) (side g false) fun x => h (false, x))
      (ih (side f true) (side g true) fun x => h (true, x))

private theorem total_sum {J : Type} [Fintype J] (n : ℕ) (f : J → Cube n → ℤ) :
    total n (fun x => ∑ j, f j x) = ∑ j, total n (f j) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change total n (fun x => ∑ j, side (f j) false x) +
      total n (fun x => ∑ j, side (f j) true x) =
      ∑ j, (total n (side (f j) false) + total n (side (f j) true))
    rw [ih (fun j => side (f j) false), ih (fun j => side (f j) true),
      Finset.sum_add_distrib]

private theorem mass_bounds (n : ℕ) (f : Cube n → Bool) :
    0 ≤ mass n f ∧ mass n f ≤ 2^n := by
  constructor
  · have h := total_mono n (fun _ => 0) (fun x => bit (f x))
      (fun x => by cases f x <;> decide)
    simpa only [mass, total_const, mul_zero] using h
  · have h := total_mono n (fun x => bit (f x)) (fun _ => 1)
      (fun x => by cases f x <;> decide)
    simpa only [mass, total_const, mul_one] using h

private theorem mass_pos (n : ℕ) (f : Cube n → Bool) (h : ∃ x, f x = true) :
    0 < mass n f := by
  induction n with
  | zero =>
    obtain ⟨⟨⟩, hx⟩ := h
    change 0 < bit (f ())
    rw [hx]
    decide
  | succ n ih =>
    obtain ⟨⟨b, x⟩, hx⟩ := h
    change 0 < mass n (side f false) + mass n (side f true)
    cases b with
    | false => exact add_pos_of_pos_of_nonneg (ih _ ⟨x, hx⟩) (mass_bounds n _).1
    | true => exact add_pos_of_nonneg_of_pos (mass_bounds n _).1 (ih _ ⟨x, hx⟩)

private theorem edge_account (a b : ℤ) (n : ℕ) (f : Cube n → Bool) :
    total n (fun x => (if f x then a else b) * degree n f x) =
      (a + b) * edges n f := by
  induction n with
  | zero => simp [total, degree, edges]
  | succ n ih =>
    let l := side f false
    let r := side f true
    let c (z : Bool) := if z then a else b
    have cross :
        total n (fun x => c (l x) * gap (l x) (r x)) +
        total n (fun x => c (r x) * gap (r x) (l x)) =
        (a + b) * total n (fun x => gap (l x) (r x)) := by
      rw [← total_add, ← total_mul]
      apply congrArg (total n)
      funext x
      cases hl : l x <;> cases hr : r x <;> simp [c, gap, add_comm]
    change total n (fun x => c (l x) * (degree n l x + gap (l x) (r x))) +
      total n (fun x => c (r x) * (degree n r x + gap (r x) (l x))) =
      (a + b) * (edges n l + edges n r + total n (fun x => gap (l x) (r x)))
    simp only [mul_add, total_add]
    have L : total n (fun x => c (l x) * degree n l x) = (a+b)*edges n l := ih l
    have R : total n (fun x => c (r x) * degree n r x) = (a+b)*edges n r := ih r
    rw [L, R]
    linear_combination cross

private def Shape (v w e : ℤ) : Prop :=
  12*w ≤ 4*e ∨ 4*w+v ≤ 4*e ∨ 2*v ≤ 4*e ∨
  4*(v-w)+v ≤ 4*e ∨ 12*(v-w) ≤ 4*e

set_option maxHeartbeats 2000000 in
private theorem edge_shape (n : ℕ) (f : Cube n → Bool) :
    Shape (2^n) (mass n f) (edges n f) := by
  induction n with
  | zero =>
    cases h : f () <;> simp [Shape, mass, edges, total, bit, h]
  | succ n ih =>
    let l := side f false
    let r := side f true
    let d := total n fun x => gap (l x) (r x)
    have lr : mass n l ≤ mass n r + d := by
      change total n (fun x => bit (l x)) ≤
        total n (fun x => bit (r x)) + total n (fun x => gap (l x) (r x))
      rw [← total_add]
      apply total_mono
      intro x
      cases l x <;> cases r x <;> decide
    have rl : mass n r ≤ mass n l + d := by
      change total n (fun x => bit (r x)) ≤
        total n (fun x => bit (l x)) + total n (fun x => gap (l x) (r x))
      rw [← total_add]
      apply total_mono
      intro x
      cases l x <;> cases r x <;> decide
    have L := ih l
    have R := ih r
    obtain ⟨l₀, l₁⟩ := mass_bounds n l
    obtain ⟨r₀, r₁⟩ := mass_bounds n r
    change Shape (2^(n+1)) (mass n l + mass n r) (edges n l + edges n r + d)
    rw [pow_succ]
    unfold Shape at L R ⊢
    rcases L with L|L|L|L|L <;> rcases R with R|R|R|R|R <;> omega

private theorem sheet_price (n : ℕ) (f : Cube n → Bool) (hne : ∃ x, f x = true)
    (cap : ∀ x, f x = true → degree n f x ≤ 2) :
    (2:ℤ)^n ≤ 4*mass n f ∧
    2*2^n ≤ total n (degree n f) + 4*mass n f := by
  have H := total_mono n
    (fun x => (if f x then (1:ℤ) else 0) * degree n f x)
    (fun x => 2 * bit (f x)) (by
      intro x
      cases h : f x with
      | false => simp [bit]
      | true => simpa [h, bit] using cap x h)
  rw [edge_account, total_mul] at H
  change ((1:ℤ)+0)*edges n f ≤ 2*mass n f at H
  have two : (1:ℤ) + 1 = 2 := by decide
  have E : total n (degree n f) = 2 * edges n f := by
    simpa only [ite_self, one_mul, two] using edge_account 1 1 n f
  rw [E]
  have S := edge_shape n f
  have pos := mass_pos n f hne
  have hi := (mass_bounds n f).2
  unfold Shape at S
  rcases S with S|S|S|S|S <;> constructor <;> omega

theorem ten_sheet_overload (n : ℕ) (f : Fin 10 → Cube n → Bool)
    (nonempty : ∀ j, ∃ x, f j x = true)
    (inside : ∀ j x, f j x = true → degree n (f j) x ≤ 2)
    (base : ∀ x, (∑ j, bit (f j x)) ≤ 3) :
    ∃ x, let m := ∑ j, bit (f j x)
         30 < (∑ j, degree n (f j) x) + m + m*(10-m) := by
  classical
  let V : ℤ := 2^n
  let M (x : Cube n) : ℤ := ∑ j, bit (f j x)
  let G (x : Cube n) : ℤ := ∑ j, degree n (f j) x
  let Q (x : Cube n) : ℤ := M x / 3
  have A (j) := sheet_price n (f j) (nonempty j) (inside j)
  have hM : 10*V ≤ 4*total n M := calc
    10*V = ∑ _j : Fin 10, V := by simp
    _ ≤ ∑ j, 4*mass n (f j) := Finset.sum_le_sum fun j _ => (A j).1
    _ = _ := by simp only [M, mass, total_sum, Finset.mul_sum]
  have hG : 10*(2*V) ≤ total n G + 4*total n M := calc
    10*(2*V) = ∑ _j : Fin 10, 2*V := by simp
    _ ≤ ∑ j, (total n (degree n (f j)) + 4*mass n (f j)) :=
      Finset.sum_le_sum fun j _ => (A j).2
    _ = _ := by simp only [G, M, mass, total_sum, Finset.sum_add_distrib, Finset.mul_sum]
  by_contra! bad
  have localBound (x : Cube n) : G x + 9*M x + (-3)*Q x ≤ 30 := by
    have h : G x + M x + M x*(10-M x) ≤ 30 := le_of_not_gt (bad x)
    have hi : M x ≤ 3 := base x
    have lo : 0 ≤ M x := Finset.sum_nonneg fun j _ => by cases f j x <;> decide
    have casesM : M x = 0 ∨ M x = 1 ∨ M x = 2 ∨ M x = 3 := by omega
    rcases casesM with e|e|e|e <;> norm_num [Q, e] at h ⊢ <;> omega
  have U := total_mono n _ _ localBound
  simp only [total_add, total_mul, total_const] at U
  change total n G + 9*total n M + (-3)*total n Q ≤ V*30 at U
  have remBound (x : Cube n) : 3*Q x ≤ M x := by dsimp [Q]; omega
  have D := total_mono n _ _ remBound
  rw [total_mul] at D
  have impossible : 3 ∣ 10*V := ⟨4*total n Q, by omega⟩
  have mod_pow (k : ℕ) : (2:ℤ)^k % 3 ≠ 0 := by
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  obtain ⟨z, hz⟩ := impossible
  have nz : V % 3 ≠ 0 := mod_pow n
  omega

private theorem double_charge (a : Fin 10 → Bool) (c : Fin 10 → Fin 10 → Bool)
    (sym : ∀ i j, c i j = c j i) (diag : ∀ i, c i i = false) :
    (∑ i, bit (a i)) + (∑ i, bit (a i)) * (10 - ∑ i, bit (a i)) ≤
      ∑ i, ∑ j, gap (a i) (c i j) := by
  classical
  let u (i j : Fin 10) := bit (a i) * (1 - bit (a j))
  let v (i j : Fin 10) := gap (a i) (c i j)
  have cell (i j : Fin 10) :
      u i j + u j i + (if i = j then 2*bit (a i) else 0) ≤ v i j + v j i := by
    by_cases h : i = j
    · subst j
      cases ha : a i <;> norm_num [u, v, ha, diag, bit, gap]
    · simp only [u, v, if_neg h, sym j i]
      cases a i <;> cases a j <;> cases c i j <;> decide
  have H := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => cell i j
  simp only [Finset.sum_add_distrib] at H
  have transpose (w : Fin 10 → Fin 10 → ℤ) :
      (∑ i, ∑ j, w j i) = ∑ i, ∑ j, w i j := Finset.sum_comm
  have hu : (∑ i, ∑ j, u i j) = (∑ i, bit (a i)) * (10 - ∑ i, bit (a i)) := calc
    (∑ i, ∑ j, u i j) = ∑ i, bit (a i) * (∑ j, (1 - bit (a j))) := by
      simp only [u, Finset.mul_sum]
    _ = _ := by simp [← Finset.sum_mul, Finset.sum_sub_distrib]
  have hd : (∑ i : Fin 10, ∑ j : Fin 10, if i = j then 2*bit (a i) else 0) =
      2 * ∑ i, bit (a i) := by simp [Finset.mul_sum]
  rw [transpose u, transpose v, hu, hd] at H
  change _ ≤ ∑ i, ∑ j, v i j
  omega

private theorem flip_swap {I : Type} (x : I → Bool) (A B : Finset I) :
    flip (flip x A) B = flip (flip x B) A := by
  classical
  funext i
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [flip, ha, hb]

private theorem flip_twice {I : Type} (x : I → Bool) (A : Finset I) :
    flip (flip x A) A = x := by
  classical
  funext i
  by_cases h : i ∈ A <;> simp [flip, h]

noncomputable def walk {I : Type} :
    (L : List I) → (I → Bool) → Cube L.length → (I → Bool)
  | [], x, _ => x
  | i :: L, x, z => walk L (if z.1 then flip x {i} else x) z.2

private theorem walk_flip {I : Type} (L : List I) :
    ∀ x (B : Finset I) z, walk L (flip x B) z = flip (walk L x z) B := by
  induction L with
  | nil => intros; rfl
  | cons i L ih =>
    rintro x B ⟨b, z⟩
    cases b with
    | false => exact ih x B z
    | true =>
      change walk L (flip (flip x B) {i}) z = flip (walk L (flip x {i}) z) B
      rw [flip_swap x B {i}]
      exact ih _ _ _

private noncomputable def hit {I : Type} (f : (I → Bool) → Bool) (y : I → Bool)
    (k : I) : ℤ := gap (f y) (f (flip y {k}))

private theorem hit_nonneg {I : Type} (f : (I → Bool) → Bool) (y : I → Bool)
    (k : I) : 0 ≤ hit f y k := by
  unfold hit gap
  split <;> decide

private theorem degree_walk {I : Type} [DecidableEq I] (f : (I → Bool) → Bool)
    (L : List I) : L.Nodup → ∀ x u,
    degree L.length (fun z => f (walk L x z)) u =
      ∑ i ∈ L.toFinset, hit f (walk L x u) i := by
  induction L with
  | nil => intros; simp [degree]
  | cons i L ih =>
    rintro h x ⟨b, u⟩
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp h
    have hni : i ∉ L.toFinset := by simpa using hi
    cases b with
    | false =>
      change degree L.length (fun z => f (walk L x z)) u +
        gap (f (walk L x u)) (f (walk L (flip x {i}) u)) =
        ∑ k ∈ (i :: L).toFinset, hit f (walk L x u) k
      rw [ih hl, List.toFinset_cons, Finset.sum_insert hni, walk_flip]
      exact add_comm _ _
    | true =>
      change degree L.length (fun z => f (walk L (flip x {i}) z)) u +
        gap (f (walk L (flip x {i}) u)) (f (walk L x u)) =
        ∑ k ∈ (i :: L).toFinset, hit f (walk L (flip x {i}) u) k
      rw [ih hl, List.toFinset_cons, Finset.sum_insert hni]
      have rev : walk L x u = flip (walk L (flip x {i}) u) {i} := by
        rw [walk_flip, flip_twice]
      rw [rev]
      exact add_comm _ _

private theorem at_le_global {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (y : I → Bool) :
    sensitivityAt f y ≤ sensitivity f := by
  classical
  exact Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ y)

private theorem projected_star {I : Type} [Fintype I] [DecidableEq I]
    (f : (I → Bool) → Bool) (hs : sensitivity f ≤ 3) (y : I → Bool)
    (L : List I) (e : Fin 10 ↪ I) (out : ∀ j, e j ∉ L) :
    (∑ i ∈ L.toFinset, hit f y i) + (∑ j, hit f y (e j)) ≤ 3 := by
  classical
  have point (i : I) : hit f y i = if f (flip y {i}) ≠ f y then 1 else 0 := by
    unfold hit gap
    split_ifs <;> simp_all
  have count : (∑ i, hit f y i) = (sensitivityAt f y : ℤ) := by
    simp [point, Finset.sum_ite, sensitivityAt]
  have all : (∑ i, hit f y i) ≤ 3 := by
    rw [count]
    have hn : sensitivityAt f y ≤ 3 := (at_le_global f y).trans hs
    exact_mod_cast hn
  have hd : Disjoint L.toFinset (Finset.univ.map e) := by
    apply Finset.disjoint_left.mpr
    intro i hi ht
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp ht
    exact out j (by simpa using hi)
  have H := Finset.sum_le_sum_of_subset_of_nonneg (f := hit f y)
    (Finset.subset_univ (L.toFinset ∪ Finset.univ.map e))
    (fun i _ _ => hit_nonneg f y i)
  rw [Finset.sum_union hd] at H
  simpa only [Finset.sum_map] using H.trans all

theorem no_ten_extensions {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (hs : sensitivity f ≤ 3) (x : I → Bool) (L : List I) (nd : L.Nodup)
    (e : Fin 10 ↪ I) (out : ∀ j, e j ∉ L)
    (clean : ∀ u, f (walk L x u) = false)
    (alive : ∀ j, ∃ u, f (walk L (flip x {e j}) u) = true) : False := by
  classical
  let g (j : Fin 10) (u : Cube L.length) := f (walk L (flip x {e j}) u)
  let c (i j : Fin 10) (u : Cube L.length) := f (flip (walk L (flip x {e i}) u) {e j})
  have diag (i u) : c i i u = false := by simp only [c, walk_flip, flip_twice, clean]
  have sym (i j u) : c i j u = c j i u := by
    simp only [c, walk_flip]
    exact congrArg f (flip_swap _ _ _)
  have sheet (i u) : degree L.length (g i) u + (∑ j, gap (g i u) (c i j u)) ≤ 3 := by
    dsimp only [g]
    rw [degree_walk f L nd]
    exact projected_star f hs _ L e out
  have inside (i u) (hi : g i u = true) : degree L.length (g i) u ≤ 2 := by
    have h := Finset.single_le_sum (s := Finset.univ)
      (f := fun j => gap (g i u) (c i j u))
      (fun j _ => by unfold gap; split <;> decide) (Finset.mem_univ i)
    have one : gap (g i u) (c i i u) = 1 := by rw [hi, diag]; decide
    rw [one] at h
    have b := sheet i u
    omega
  have base (u) : (∑ j, bit (g j u)) ≤ 3 := by
    have ext (j) : bit (g j u) = hit f (walk L x u) (e j) := by
      simp only [g, walk_flip, hit, clean u]
      cases f (flip (walk L x u) {e j}) <;> decide
    simp_rw [ext]
    have b := projected_star f hs (walk L x u) L e out
    have nn : 0 ≤ ∑ i ∈ L.toFinset, hit f (walk L x u) i :=
      Finset.sum_nonneg fun i _ => hit_nonneg _ _ _
    omega
  obtain ⟨u, hu⟩ := ten_sheet_overload L.length g alive inside base
  have cross := double_charge (fun i => g i u) (fun i j => c i j u)
    (fun i j => sym i j u) (fun i => diag i u)
  have b : (∑ i, degree L.length (g i) u) +
      (∑ i, ∑ j, gap (g i u) (c i j u)) ≤ 30 := by
    simpa [Finset.sum_add_distrib] using
      (Finset.sum_le_sum (s := Finset.univ) fun i _ => sheet i u)
  dsimp only at hu
  omega

private theorem walk_range {I : Type} (L : List I) (x y : I → Bool) :
    (∃ u, walk L x u = y) ↔ ∀ k ∉ L, y k = x k := by
  classical
  induction L generalizing x with
  | nil =>
    constructor
    · rintro ⟨u, rfl⟩ k _
      rfl
    · intro h
      exact ⟨(), funext fun i => (h i (by simp)).symm⟩
  | cons i L ih =>
    constructor
    · rintro ⟨⟨b,u⟩, hu⟩ k hk
      have hn : k ∉ L := fun h => hk (List.mem_cons_of_mem _ h)
      have ne : k ≠ i := fun h => hk (by simp [h])
      cases b with
      | false => exact (ih x).mp ⟨u,hu⟩ k hn
      | true =>
        have h := (ih (flip x {i})).mp ⟨u,hu⟩ k hn
        simpa [flip, ne] using h
    · intro h
      by_cases same : y i = x i
      · have a : ∀ k ∉ L, y k = x k := by
          intro k hk
          by_cases e : k = i
          · simpa only [e] using same
          · exact h k (by simp [e,hk])
        obtain ⟨u,hu⟩ := (ih x).mpr a
        exact ⟨(false,u),hu⟩
      · have inv : y i = !(x i) := by
          cases hy : y i <;> cases hx : x i <;> simp_all
        have a : ∀ k ∉ L, y k = flip x {i} k := by
          intro k hk
          by_cases e : k = i
          · subst k
            simpa [flip] using inv
          · simpa [flip,e] using h k (by simp [e,hk])
        obtain ⟨u,hu⟩ := (ih (flip x {i})).mpr a
        exact ⟨(true,u),hu⟩

theorem rejecting_certificate {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (hs : sensitivity f ≤ 3) (x : I → Bool) (hx : f x = false) :
    ∃ T : Finset I, T.card ≤ 9 ∧
      ∀ y : I → Bool, (∀ i ∈ T, y i = x i) → f y = false := by
  classical
  let clean (D : Finset I) := ∀ y : I → Bool, (∀ i ∉ D, y i = x i) → f y = false
  let F : Finset (Finset I) := Finset.univ.filter clean
  have memF (D : Finset I) : D ∈ F ↔ clean D := by simp [F]
  have empty : clean ∅ := by
    intro y h
    have e : y = x := funext fun i => h i (by simp)
    rwa [e]
  obtain ⟨D,hd,hmax⟩ := Finset.exists_max_image F Finset.card ⟨∅,(memF ∅).mpr empty⟩
  have cleanD := (memF D).mp hd
  have face (u) : f (walk D.toList x u) = false := by
    apply cleanD
    intro i hi
    exact (walk_range D.toList x _).mp ⟨u,rfl⟩ i (by simpa using hi)
  have alive (k : I) (hk : k ∉ D) :
      ∃ u, f (walk D.toList (flip x {k}) u) = true := by
    by_contra no
    have larger : clean (insert k D) := by
      intro y hy
      by_cases same : y k = x k
      · apply cleanD
        intro i hi
        by_cases e : i = k
        · simpa only [e] using same
        · exact hy i (by simp [e,hi])
      · have inv : y k = !(x k) := by
          cases hv : y k <;> cases hb : x k <;> simp_all
        have agree : ∀ i ∉ D.toList, y i = flip x {k} i := by
          intro i hi
          have hn : i ∉ D := by simpa using hi
          by_cases e : i = k
          · subst i
            simpa [flip] using inv
          · simpa [flip,e] using hy i (by simp [e,hn])
        obtain ⟨u,hu⟩ := (walk_range D.toList (flip x {k}) y).mpr agree
        cases h : f y with
        | false => rfl
        | true => exact False.elim (no ⟨u, by rw [hu,h]⟩)
    have bound := hmax (insert k D) ((memF _).mpr larger)
    rw [Finset.card_insert_of_notMem hk] at bound
    omega
  let T := Finset.univ \ D
  have small : T.card ≤ 9 := by
    by_contra! h
    have ht10 : 10 ≤ T.card := by omega
    have sz : 10 ≤ Fintype.card ↥T := by simpa using ht10
    let inj : Fin 10 ↪ Fin (Fintype.card ↥T) :=
      ⟨fun j => ⟨j.val, lt_of_lt_of_le j.isLt sz⟩,
       fun j k eq => Fin.ext (congrArg (fun z : Fin (Fintype.card ↥T) => z.val) eq)⟩
    let a := inj.trans (Fintype.equivFin ↥T).symm.toEmbedding
    let e : Fin 10 ↪ I :=
      ⟨fun j => (a j).val, fun j k eq => a.injective (Subtype.ext eq)⟩
    have out (j : Fin 10) : e j ∉ D := (Finset.mem_sdiff.mp (a j).property).2
    exact no_ten_extensions f hs x D.toList D.nodup_toList e
      (fun j => by simpa using out j) face (fun j => alive _ (out j))
  refine ⟨T,small,?_⟩
  intro y hy
  exact cleanD y (fun i hi => hy i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩))

theorem fractional_at_three {I J : Type} [Fintype I] [Fintype J]
    (f : (I → Bool) → Bool) (hs : sensitivity f ≤ 3)
    (x : I → Bool) (hx : f x = false) (B : J → Finset I) (w : J → ℝ)
    (cross : ∀ j, f (flip x (B j)) = true) (hw : ∀ j, 0 ≤ w j)
    (load : ∀ i, (∑ j, if i ∈ B j then w j else 0) ≤ 1) :
    ∑ j, w j ≤ 9 := by
  classical
  obtain ⟨T,ht,cert⟩ := rejecting_certificate f hs x hx
  have row (j : J) : w j ≤ ∑ i ∈ T, if i ∈ B j then w j else 0 := by
    have meet : ∃ i ∈ T, i ∈ B j := by
      by_contra! dis
      have h := cert (flip x (B j)) (fun i hi => by simp [flip,dis i hi])
      rw [cross j] at h
      contradiction
    obtain ⟨i,hi,mem⟩ := meet
    have h := Finset.single_le_sum (s := T)
      (f := fun k => if k ∈ B j then w j else 0)
      (fun k _ => by split <;> first | exact hw j | exact le_rfl) hi
    simpa only [if_pos mem] using h
  calc
    ∑ j, w j ≤ ∑ j, ∑ i ∈ T, if i ∈ B j then w j else 0 :=
      Finset.sum_le_sum fun j _ => row j
    _ = ∑ i ∈ T, ∑ j, if i ∈ B j then w j else 0 := Finset.sum_comm
    _ ≤ ∑ _i ∈ T, (1:ℝ) := Finset.sum_le_sum fun i _ => load i
    _ = (T.card : ℝ) := by simp
    _ ≤ 9 := by exact_mod_cast ht

end TenSheets



end Problem

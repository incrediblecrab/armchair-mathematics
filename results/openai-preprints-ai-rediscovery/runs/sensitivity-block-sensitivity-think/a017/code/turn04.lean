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

namespace SaturatedSheets

private def step {I : Type} [DecidableEq I] (A : Finset I) (i : I) : Finset I :=
  if i ∈ A then A.erase i else insert i A

private def gap {I : Type} [DecidableEq I] (A B : Finset I) : Finset I :=
  (A \ B) ∪ (B \ A)

private theorem half {I : Type} [DecidableEq I] (D : Finset I)
    (p : Finset I → Prop) [DecidablePred p] (hw : ∃ A ⊆ D, p A)
    (unique : ∀ A ⊆ D, p A → ∀ i ∈ D, ∀ j ∈ D,
      ¬p (step A i) → ¬p (step A j) → i = j) :
    D.powerset.card ≤ 2 * (D.powerset.filter p).card := by
  classical
  let Y := D.powerset.filter p
  let Z := D.powerset \ Y
  have ym (A : Finset I) : A ∈ Y ↔ A ⊆ D ∧ p A := by simp [Y]
  have zm (s : ↥Z) : s.val ⊆ D ∧ ¬p s.val := by
    obtain ⟨h, hn⟩ := Finset.mem_sdiff.mp s.property
    have hs := Finset.mem_powerset.mp h
    exact ⟨hs, fun hp => hn ((ym _).mpr ⟨hs, hp⟩)⟩
  obtain ⟨W, hW, pw⟩ := hw
  have near (s : ↥Z) : ∃ y : ↥Y, ∃ i ∈ D, step y.val i = s.val := by
    obtain ⟨A, hA, hmin⟩ := Finset.exists_min_image Y
      (fun B => (gap B s.val).card) ⟨W, (ym _).mpr ⟨hW, pw⟩⟩
    obtain ⟨hAD, hp⟩ := (ym _).mp hA
    have same (j : I) (hj : j ∉ gap A s.val) : j ∈ A ↔ j ∈ s.val := by
      simp only [gap, Finset.mem_union, Finset.mem_sdiff] at hj
      tauto
    have ine (j : I) (hj : j ∈ gap A s.val) : j ∈ D := by
      rcases Finset.mem_union.mp hj with h | h
      · exact hAD (Finset.mem_sdiff.mp h).1
      · exact (zm s).1 (Finset.mem_sdiff.mp h).1
    have lose (j : I) (hj : j ∈ gap A s.val) : ¬p (step A j) := by
      intro h
      have sub : step A j ⊆ D := by
        by_cases e : j ∈ A
        · simpa [step, e] using (Finset.erase_subset j A).trans hAD
        · simpa [step, e] using Finset.insert_subset (ine j hj) hAD
      have he : gap (step A j) s.val = (gap A s.val).erase j := by
        ext k
        by_cases e : k = j
        · subst k
          rcases Finset.mem_union.mp hj with m | m
          · obtain ⟨a,b⟩ := Finset.mem_sdiff.mp m
            simp [gap, step, a, b]
          · obtain ⟨a,b⟩ := Finset.mem_sdiff.mp m
            simp [gap, step, a, b]
        · by_cases ej : j ∈ A <;> simp [gap, step, ej, e]
      have hle := hmin (step A j) ((ym _).mpr ⟨sub, h⟩)
      rw [he] at hle
      exact (not_lt_of_ge hle) (Finset.card_erase_lt_of_mem hj)
    obtain ⟨i, hi⟩ : (gap A s.val).Nonempty := by
      by_contra hn
      have e : A = s.val := Finset.ext fun j => same j (fun hj => hn ⟨j,hj⟩)
      exact (zm s).2 (e ▸ hp)
    refine ⟨⟨A,hA⟩, i, ine i hi, ?_⟩
    change step A i = s.val
    ext j
    by_cases e : j = i
    · subst j
      rcases Finset.mem_union.mp hi with h | h
      · obtain ⟨a,b⟩ := Finset.mem_sdiff.mp h
        simp [step, a, b]
      · obtain ⟨a,b⟩ := Finset.mem_sdiff.mp h
        simp [step, a, b]
    · have h := same j (fun hj =>
        e (unique A hAD hp j (ine j hj) i (ine i hi) (lose j hj) (lose i hi)))
      by_cases m : i ∈ A <;> simpa [step, m, e] using h
  choose g hg using near
  have inj : Function.Injective g := by
    intro s t h
    obtain ⟨i,hi,ei⟩ := hg s
    obtain ⟨j,hj,ej⟩ := hg t
    rw [← h] at ej
    obtain ⟨hd,hp⟩ := (ym _).mp (g s).property
    have eq := unique _ hd hp i hi j hj
      (by rw [ei]; exact (zm s).2) (by rw [ej]; exact (zm t).2)
    subst j
    exact Subtype.ext (ei.symm.trans ej)
  have hc : Z.card ≤ Y.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g inj
  have hsum : Z.card + Y.card = D.powerset.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  change D.powerset.card ≤ 2 * Y.card
  omega

private def star {I : Type} [DecidableEq I] [Fintype I]
    (F : Finset I → Bool) (A : Finset I) : Finset I :=
  Finset.univ.filter fun i => F (step A i) ≠ F A

private theorem mem_star {I : Type} [DecidableEq I] [Fintype I]
    (F : Finset I → Bool) (A : Finset I) (i : I) :
    i ∈ star F A ↔ F (step A i) ≠ F A := by simp [star]

private theorem impossible_three {I : Type} [DecidableEq I] (S : Finset I)
    (hs : S.card ≤ 2) {a b k : I} (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (ha : a ∈ S) (hb : b ∈ S) (hk : k ∈ S) : False := by
  have sub : ({a,b,k} : Finset I) ⊆ S :=
    Finset.insert_subset ha (Finset.insert_subset hb (Finset.singleton_subset_iff.mpr hk))
  have h := Finset.card_le_card sub
  have c : ({a,b,k} : Finset I).card = 3 := by simp [ab,ak,bk]
  omega

private theorem commute_insert {I : Type} [DecidableEq I] (A : Finset I)
    {i j : I} (h : i ≠ j) : step (insert j A) i = insert j (step A i) := by
  ext k
  by_cases hm : i ∈ A <;> by_cases hk : k = i <;> by_cases hj : k = j <;>
    simp_all [step]

private theorem count_indicator {α : Type} (S : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (S.filter p).card = ∑ a ∈ S, (if p a then 1 else 0 : ℕ) := by
  calc
    _ = ∑ _a ∈ S.filter p, (1 : ℕ) := by simp
    _ = _ := by rw [Finset.sum_filter]

private theorem sheet_bound {I : Type} [DecidableEq I] [Fintype I]
    (F : Finset I → Bool) (v : ℕ)
    (c₀ : ∀ A, F A = false → (star F A).card ≤ 2)
    (c₁ : ∀ A, F A = true → (star F A).card ≤ v)
    (D K : Finset I) (t : I) (td : t ∉ D)
    (outside : ∀ k ∈ K, k ≠ t ∧ k ∉ D)
    (base : ∀ A ⊆ D, F A = false)
    (sheet : ∀ A ⊆ D, F (insert t A) = true)
    (spoiled : ∀ k ∈ K, ∃ A ⊆ D, F (insert k (insert t A)) = false) :
    K.card ≤ 2 * (v-1) := by
  classical
  let p (A : Finset I) (k : I) := F (insert k (insert t A)) = false
  have low (k : I) (hk : k ∈ K) :
      D.powerset.card ≤ 2 * (D.powerset.filter fun A => p A k).card := by
    apply half D (fun A => p A k) (spoiled k hk)
    intro A hA hp i hi j hj hni hnj
    by_contra hn
    obtain ⟨kt,kd⟩ := outside k hk
    let B := insert k (insert t A)
    have hB : F B = false := hp
    have kA : k ∉ A := fun h => kd (hA h)
    have mk : k ∈ star F B := by
      apply (mem_star ..).mpr
      change F (step (insert k (insert t A)) k) ≠ F B
      simp [step,kt,kA,sheet A hA,hB]
    have other (r : I) (hr : r ∈ D) (ne : ¬p (step A r) k) : r ∈ star F B := by
      have rk : r ≠ k := fun e => kd (e ▸ hr)
      have rt : r ≠ t := fun e => td (e ▸ hr)
      apply (mem_star ..).mpr
      rw [hB]
      change F (step (insert k (insert t A)) r) ≠ false
      rw [commute_insert _ rk, commute_insert _ rt]
      exact ne
    have ik : i ≠ k := fun e => kd (e ▸ hi)
    have jk : j ≠ k := fun e => kd (e ▸ hj)
    exact impossible_three _ (c₀ B hB) hn ik jk (other i hi hni) (other j hj hnj) mk
  have high (A : Finset I) (hm : A ∈ D.powerset) :
      (K.filter (p A)).card ≤ v-1 := by
    have hd := Finset.mem_powerset.mp hm
    have ta : t ∉ A := fun h => td (hd h)
    have nt : t ∉ K.filter (p A) := fun h =>
      (outside t (Finset.mem_filter.mp h).1).1 rfl
    have sub : insert t (K.filter (p A)) ⊆ star F (insert t A) := by
      intro k hk
      apply (mem_star ..).mpr
      rcases Finset.mem_insert.mp hk with h | h
      · subst k
        simp [step,ta,base A hd,sheet A hd]
      · obtain ⟨hk, hp⟩ := Finset.mem_filter.mp h
        obtain ⟨kt,kd⟩ := outside k hk
        have ka : k ∉ A := fun e => kd (hd e)
        change F (insert k (insert t A)) = false at hp
        simp [step,kt,ka,hp,sheet A hd]
    have h := Finset.card_le_card sub
    rw [Finset.card_insert_of_notMem nt] at h
    have h' := c₁ _ (sheet A hd)
    omega
  have hsum : K.card * D.powerset.card ≤ (2*(v-1)) * D.powerset.card := calc
    _ = ∑ _k ∈ K, D.powerset.card := by simp
    _ ≤ ∑ k ∈ K, 2 * (D.powerset.filter fun A => p A k).card := Finset.sum_le_sum low
    _ = 2 * ∑ A ∈ D.powerset, (K.filter (p A)).card := by
      simp_rw [count_indicator]
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 2 * ∑ _A ∈ D.powerset, (v-1) := Nat.mul_le_mul_left _ (Finset.sum_le_sum high)
    _ = _ := by simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  have pos : 0 < D.powerset.card := Finset.card_pos.mpr
    ⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  by_contra! hn
  exact (not_lt_of_ge hsum) (Nat.mul_lt_mul_of_pos_right hn pos)

theorem saturated_pair_cover {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (v : ℕ)
    (h₀ : ∀ y, f y = false → sensitivityAt f y ≤ 2)
    (h₁ : ∀ y, f y = true → sensitivityAt f y ≤ v)
    (hx : f x = false) (a b : I) (ab : a ≠ b)
    (ha : f (flip x {a}) = true) (hb : f (flip x {b}) = true) :
    ∃ E : Finset I, a ∉ E ∧ b ∉ E ∧ E.card ≤ 4*(v-1) ∧
      ∀ B : Finset I, f (flip x B) = true → a ∉ B → b ∉ B → 2 ≤ (B ∩ E).card := by
  classical
  let F (A : Finset I) := f (flip x A)
  have move (A : Finset I) (i : I) : flip (flip x A) {i} = flip x (step A i) := by
    funext j
    by_cases h : i ∈ A <;> by_cases e : j = i <;> simp_all [flip,step]
  have cost (A : Finset I) : (star F A).card = sensitivityAt f (flip x A) := by
    unfold star sensitivityAt
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,F,move]
  have c₀ (A : Finset I) (h : F A = false) : (star F A).card ≤ 2 :=
    (cost A).trans_le (h₀ _ h)
  have c₁ (A : Finset I) (h : F A = true) : (star F A).card ≤ v :=
    (cost A).trans_le (h₁ _ h)
  have fx : flip x (∅ : Finset I) = x := by funext i; simp [flip]
  have zero : F ∅ = false := by change f (flip x ∅) = false; rw [fx,hx]
  let good (D : Finset I) := a ∉ D ∧ b ∉ D ∧
    ∀ A ⊆ D, F (insert a A) = true ∧ F (insert b A) = true
  have gzero : good ∅ := by
    refine ⟨Finset.notMem_empty _,Finset.notMem_empty _,fun A h => ?_⟩
    have e : A = ∅ := Finset.Subset.antisymm h (Finset.empty_subset _)
    subst A
    exact ⟨ha,hb⟩
  let G := Finset.univ.filter good
  have gm (A : Finset I) : A ∈ G ↔ good A := by simp [G]
  obtain ⟨D,hD,hmax⟩ := Finset.exists_max_image G (fun A : Finset I => A.card)
    ⟨∅,(gm _).mpr gzero⟩
  obtain ⟨ad,bd,sheets⟩ := (gm _).mp hD
  have keep (A : Finset I) (hA : A ⊆ D) (hf : F A = false) (k : I)
      (ko : k ∉ A) (ka : k ≠ a) (kb : k ≠ b) : F (insert k A) = false := by
    by_contra nk
    have hit (r : I) (hr : r ∉ A) (h : F (insert r A) ≠ false) : r ∈ star F A :=
      (mem_star ..).mpr (by simpa only [step,if_neg hr,hf] using h)
    obtain ⟨aa,bb⟩ := sheets A hA
    exact impossible_three _ (c₀ A hf) ab ka.symm kb.symm
      (hit a (fun h => ad (hA h)) (by simp [aa]))
      (hit b (fun h => bd (hA h)) (by simp [bb])) (hit k ko nk)
  have base (A : Finset I) (hA : A ⊆ D) : F A = false := by
    induction A using Finset.induction_on with
    | empty => exact zero
    | @insert i A hi ih =>
      have h := Finset.insert_subset_iff.mp hA
      exact keep A h.2 (ih h.2) i hi (fun e => ad (e ▸ h.1)) (fun e => bd (e ▸ h.1))
  let E := Finset.univ \ insert a (insert b D)
  have em (k : I) : k ∈ E ↔ k ≠ a ∧ k ≠ b ∧ k ∉ D := by simp [E,not_or]
  let K (t : I) := E.filter fun k => ∃ A ⊆ D, F (insert k (insert t A)) = false
  have km (t k : I) : k ∈ K t ↔ k ∈ E ∧ ∃ A ⊆ D, F (insert k (insert t A)) = false :=
    Finset.mem_filter
  have cover : E ⊆ K a ∪ K b := by
    intro k hk
    obtain ⟨ka,kb,kd⟩ := (em k).mp hk
    by_contra hn
    have clean (t : I) (nt : k ∉ K t) (A : Finset I) (hA : A ⊆ D) :
        F (insert k (insert t A)) = true := by
      cases h : F (insert k (insert t A)) with
      | true => rfl
      | false => exact (nt ((km ..).mpr ⟨hk,A,hA,h⟩)).elim
    have gd : good (insert k D) := by
      refine ⟨by simp [ka.symm,ad], by simp [kb.symm,bd], fun A hA => ?_⟩
      by_cases hi : k ∈ A
      · have sub : A.erase k ⊆ D := by
          intro j hj
          obtain ⟨ne,m⟩ := Finset.mem_erase.mp hj
          exact (Finset.mem_insert.mp (hA m)).resolve_left ne
        have u := clean a (fun h => hn (Finset.mem_union_left _ h)) _ sub
        have w := clean b (fun h => hn (Finset.mem_union_right _ h)) _ sub
        rw [Finset.insert_comm k a, Finset.insert_erase hi] at u
        rw [Finset.insert_comm k b, Finset.insert_erase hi] at w
        exact ⟨u,w⟩
      · apply sheets A
        intro j hj
        exact (Finset.mem_insert.mp (hA hj)).resolve_left (fun e => hi (e ▸ hj))
    have hle := hmax _ ((gm _).mpr gd)
    simp [Finset.card_insert_of_notMem kd] at hle
  have side (t : I) (td : t ∉ D) (tk : ∀ k ∈ E, k ≠ t)
      (h : ∀ A ⊆ D, F (insert t A) = true) : (K t).card ≤ 2*(v-1) :=
    sheet_bound F v c₀ c₁ D (K t) t td
      (fun k hk => ⟨tk k ((km ..).mp hk).1, ((em k).mp ((km ..).mp hk).1).2.2⟩)
      base h (fun k hk => ((km ..).mp hk).2)
  have sa := side a ad (fun k hk => ((em k).mp hk).1) (fun A h => (sheets A h).1)
  have sb := side b bd (fun k hk => ((em k).mp hk).2.1) (fun A h => (sheets A h).2)
  have ce := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  refine ⟨E, fun h => ((em a).mp h).1 rfl, fun h => ((em b).mp h).2.1 rfl,
    by omega, ?_⟩
  intro B hB na nb
  have extB (i : I) (hi : i ∈ B) (hd : i ∉ D) : i ∈ B ∩ E :=
    Finset.mem_inter.mpr ⟨hi,(em i).mpr ⟨fun e => na (e ▸ hi),fun e => nb (e ▸ hi),hd⟩⟩
  have ne : (B ∩ E).Nonempty := by
    by_contra hn
    have h := base B (fun i hi => by by_contra hd; exact hn ⟨i,extB i hi hd⟩)
    change F B = true at hB
    simp [h] at hB
  obtain ⟨k,hk⟩ := ne
  obtain ⟨ka,kb,kd⟩ := (em k).mp (Finset.mem_inter.mp hk).2
  by_contra! small
  have one : (B ∩ E).card ≤ 1 := by omega
  have eq : insert k (B ∩ D) = B := by
    apply Finset.Subset.antisymm
    · exact Finset.insert_subset (Finset.mem_inter.mp hk).1 Finset.inter_subset_left
    · intro i hi
      by_cases hd : i ∈ D
      · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hi,hd⟩)
      · exact Finset.mem_insert.mpr (Or.inl (Finset.card_le_one.mp one i (extB i hi hd) k hk))
  have bad := keep (B ∩ D) Finset.inter_subset_right (base _ Finset.inter_subset_right)
    k (fun h => kd (Finset.mem_inter.mp h).2) ka kb
  rw [eq] at bad
  change F B = true at hB
  simp [bad] at hB

theorem saturated_pair_mass {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (v : ℕ) (hv : 0 < v)
    (h₀ : ∀ y, f y = false → sensitivityAt f y ≤ 2)
    (h₁ : ∀ y, f y = true → sensitivityAt f y ≤ v)
    (hx : f x = false) (a b : I) (ab : a ≠ b)
    (ha : f (flip x {a}) = true) (hb : f (flip x {b}) = true)
    (R : Finset (Finset I)) (w : Finset I → ℝ) (hw : ∀ B ∈ R, 0 ≤ w B)
    (hit : ∀ B ∈ R, f (flip x B) = true)
    (unitLoad : ∀ i : I, (∑ B ∈ R, if i ∈ B then w B else 0) ≤ 1) :
    (∑ B ∈ R, w B) ≤ 2 * (v : ℝ) := by
  classical
  obtain ⟨E, _, _, hE, cover⟩ := saturated_pair_cover f x v h₀ h₁ hx a b ab ha hb
  let z (B : Finset I) (i : I) : ℝ := if i ∈ B then w B else 0
  have nz (B : Finset I) (hB : B ∈ R) (i : I) : 0 ≤ z B i := by
    by_cases h : i ∈ B <;> simp [z,h,hw B hB]
  have cap (i : I) : (∑ B ∈ R, z B i) ≤ 1 := unitLoad i
  have row (B : Finset I) (hB : B ∈ R) :
      2 * w B ≤ 2 * z B a + 2 * z B b + ∑ i ∈ E, z B i := by
    have rest : 0 ≤ ∑ i ∈ E, z B i := Finset.sum_nonneg fun i _ => nz B hB i
    by_cases hA : a ∈ B
    · have e : z B a = w B := if_pos hA
      linarith only [e, nz B hB b, rest]
    by_cases hB' : b ∈ B
    · have e : z B b = w B := if_pos hB'
      linarith only [e, nz B hB a, rest]
    have count : (2 : ℝ) ≤ ((B ∩ E).card : ℝ) := by
      exact_mod_cast cover B (hit B hB) hA hB'
    have filt : E.filter (fun i => i ∈ B) = B ∩ E := by
      ext i
      simp [and_comm]
    have total : (∑ i ∈ E, z B i) = ((B ∩ E).card : ℝ) * w B := calc
      _ = ∑ _i ∈ E.filter (fun i => i ∈ B), w B := by simp only [z, Finset.sum_filter]
      _ = _ := by rw [filt]; simp [nsmul_eq_mul]
    linarith only [total, mul_le_mul_of_nonneg_right count (hw B hB), nz B hB a, nz B hB b]
  have bound := Finset.sum_le_sum row
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at bound
  have swap : (∑ B ∈ R, ∑ i ∈ E, z B i) = ∑ i ∈ E, ∑ B ∈ R, z B i := Finset.sum_comm
  rw [swap] at bound
  have exterior : (∑ i ∈ E, ∑ B ∈ R, z B i) ≤ (E.card : ℝ) := calc
    _ ≤ ∑ _i ∈ E, (1 : ℝ) := Finset.sum_le_sum fun i _ => cap i
    _ = _ := by simp
  have hsize : (E.card : ℝ) ≤ 4 * ((v-1 : ℕ) : ℝ) := by exact_mod_cast hE
  have hs : v-1+1 = v := by omega
  have hs' : ((v-1 : ℕ) : ℝ) + 1 = (v : ℝ) := by exact_mod_cast hs
  linarith only [bound, exterior, hsize, hs', cap a, cap b]

theorem saturated_blockSensitivityAt {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (v : ℕ) (hv : 0 < v)
    (h₀ : ∀ y, f y = false → sensitivityAt f y ≤ 2)
    (h₁ : ∀ y, f y = true → sensitivityAt f y ≤ v)
    (hx : f x = false) (a b : I) (ab : a ≠ b)
    (ha : f (flip x {a}) = true) (hb : f (flip x {b}) = true) :
    blockSensitivityAt f x ≤ 2 * v := by
  classical
  unfold blockSensitivityAt
  apply Finset.sup_le
  intro R _
  split_ifs with pack
  · have hit (B : Finset I) (hB : B ∈ R) : f (flip x B) = true := by
      cases he : f (flip x B) with
      | true => rfl
      | false => exact False.elim ((pack.2 B hB).2 (he.trans hx.symm))
    have cap (i : I) : (∑ B ∈ R, if i ∈ B then (1 : ℝ) else 0) ≤ 1 := by
      let S := R.filter fun B => i ∈ B
      have small : S.card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro B hB C hC
        obtain ⟨br,bi⟩ := Finset.mem_filter.mp hB
        obtain ⟨cr,ci⟩ := Finset.mem_filter.mp hC
        by_contra ne
        exact Finset.disjoint_left.mp (pack.1 B br C cr ne) bi ci
      calc
        _ = ∑ _B ∈ S, (1 : ℝ) := by simp only [S, Finset.sum_filter]
        _ = (S.card : ℝ) := by simp
        _ ≤ 1 := by exact_mod_cast small
    have hm := saturated_pair_mass f x v hv h₀ h₁ hx a b ab ha hb R
      (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) hit cap
    have hcard : (R.card : ℝ) ≤ 2 * (v : ℝ) := by simpa using hm
    exact_mod_cast hcard
  · exact Nat.zero_le _

end SaturatedSheets



end Problem

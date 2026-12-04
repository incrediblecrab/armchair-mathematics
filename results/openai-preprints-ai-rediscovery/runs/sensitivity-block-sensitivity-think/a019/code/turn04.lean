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

namespace SaturatedCorner

private noncomputable def mark (p : Prop) : ℕ := if p then 1 else 0

private theorem mark_mono {p q : Prop} (h : p → q) : mark p ≤ mark q := by
  classical
  by_cases hp : p
  · simp [mark, hp, h hp]
  · simp [mark, hp]

private theorem adjacent_spoil {J : Type} [Fintype J]
    (p : (J → Bool) → Prop) (hit : ∃ z, p z)
    (one : ∀ z, p z → ∀ i j : J,
      ¬ p (flip z {i}) → ¬ p (flip z {j}) → i = j)
    (x : J → Bool) (hx : ¬ p x) : ∃ i : J, p (flip x {i}) := by
  classical
  obtain ⟨y, hy⟩ := hit
  let T : Finset J := Finset.univ.filter fun i => y i ≠ x i
  have hT : flip x T = y := by
    funext i
    cases h₁ : x i <;> cases h₂ : y i <;> simp [flip, T, h₁, h₂]
  let F : Finset (Finset J) := Finset.univ.filter fun S => p (flip x S)
  have hTF : T ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by simpa only [hT] using hy⟩
  obtain ⟨S, hSF, hmin⟩ := F.exists_min_image (fun U => U.card) ⟨T, hTF⟩
  have hs : p (flip x S) := (Finset.mem_filter.mp hSF).2
  have shorter (i : J) (hi : i ∈ S) : ¬ p (flip (flip x S) {i}) := by
    have eqn : flip (flip x S) {i} = flip x (S.erase i) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [flip, hi]
      · simp [flip, hj]
    rw [eqn]
    intro h
    have hm : S.card ≤ (S.erase i).card :=
      hmin (S.erase i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨i, hi⟩
    rw [Finset.card_erase_of_mem hi] at hm
    omega
  by_cases he : S = ∅
  · have emp : flip x (∅ : Finset J) = x := by
      funext i
      simp [flip]
    rw [he, emp] at hs
    exact (hx hs).elim
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr he
    have eqn : S = {i} := Finset.Subset.antisymm
      (fun j hj => Finset.mem_singleton.mpr (one _ hs j i (shorter j hj) (shorter i hi)))
      (Finset.singleton_subset_iff.mpr hi)
    exact ⟨i, by simpa only [eqn] using hs⟩

private theorem slice_charge {J : Type} [Fintype J]
    (p : (J → Bool) → Prop) (hit : ∃ z, p z)
    (one : ∀ z, p z → ∀ i j : J,
      ¬ p (flip z {i}) → ¬ p (flip z {j}) → i = j) :
    Fintype.card (J → Bool) ≤ ∑ x : J → Bool,
      (mark (p x) + mark (p x ∧ ∃ i : J, ¬ p (flip x {i}))) := by
  classical
  let cells (q : (J → Bool) → Prop) : Finset (J → Bool) := Finset.univ.filter q
  have memCells (q : (J → Bool) → Prop) (z : J → Bool) : z ∈ cells q ↔ q z := by
    simp [cells]
  let clean := cells fun x => ¬ p x
  let active := cells fun x => p x ∧ ∃ i : J, ¬ p (flip x {i})
  have neg (x : ↥clean) : ¬ p x.val := (memCells (fun z => ¬ p z) _).mp x.property
  let dir (x : ↥clean) : J := Classical.choose (adjacent_spoil p hit one x.val (neg x))
  have hd (x : ↥clean) : p (flip x.val {dir x}) :=
    Classical.choose_spec (adjacent_spoil p hit one x.val (neg x))
  have undo (x : J → Bool) (i : J) : flip (flip x {i}) {i} = x := by
    funext j
    by_cases h : j = i <;> simp [flip, h]
  let g (x : ↥clean) : ↥active :=
    ⟨flip x.val {dir x}, (memCells (fun z => p z ∧ ∃ i : J, ¬ p (flip z {i})) _).mpr
      ⟨hd x, dir x, by simpa only [undo] using neg x⟩⟩
  have inj : Function.Injective g := by
    intro x y e
    have ez : flip x.val {dir x} = flip y.val {dir y} :=
      congrArg (fun z : ↥active => z.val) e
    have nx : ¬ p (flip (flip x.val {dir x}) {dir x}) := by
      simpa only [undo] using neg x
    have ny : ¬ p (flip (flip x.val {dir x}) {dir y}) := by
      simpa only [ez, undo] using neg y
    have ei := one _ (hd x) (dir x) (dir y) nx ny
    apply Subtype.ext
    calc
      x.val = flip (flip x.val {dir x}) {dir x} := (undo _ _).symm
      _ = flip (flip y.val {dir y}) {dir y} := by rw [ez, ei]
      _ = y.val := undo _ _
  have hc : clean.card ≤ active.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g inj
  have count (q : (J → Bool) → Prop) :
      (cells q).card = ∑ x : J → Bool, mark (q x) := by
    calc
      _ = ∑ _x ∈ cells q, (1 : ℕ) := by simp
      _ = _ := by simp only [cells, Finset.sum_filter, mark]
  have cc : (∑ x : J → Bool, mark (¬ p x)) ≤
      ∑ x : J → Bool, mark (p x ∧ ∃ i : J, ¬ p (flip x {i})) := by
    calc
      _ = clean.card := (count (fun z => ¬ p z)).symm
      _ ≤ active.card := hc
      _ = _ := count (fun z => p z ∧ ∃ i : J, ¬ p (flip z {i}))
  have unitCost (x : J → Bool) : mark (p x) + mark (¬ p x) = 1 := by
    by_cases h : p x <;> simp [mark, h]
  calc
    Fintype.card (J → Bool) =
        ∑ x : J → Bool, (mark (p x) + mark (¬ p x)) := by simp [unitCost]
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib]
      exact Nat.add_le_add_left cc _

theorem exterior_corner_budget {J E : Type} [Fintype J] [Fintype E]
    (v : ℕ) (spoil : Bool → E → (J → Bool) → Prop) (corner : (J → Bool) → Bool)
    (somewhere : ∀ k, ∃ t x, spoil t k x)
    (one : ∀ t k x, spoil t k x → ∀ i j : J,
      ¬ spoil t k (flip x {i}) → ¬ spoil t k (flip x {j}) → i = j)
    (sheetCap : ∀ t x,
      (∑ k : E, if spoil t k x then (1 : ℕ) else 0) +
        (if corner x = true then 1 else 2) ≤ v)
    (cornerCap : ∀ x, corner x = true →
      (∑ k : E, if (∃ t, spoil t k x ∧ ∃ i : J, ¬ spoil t k (flip x {i}))
        then (1 : ℕ) else 0) ≤ v) :
    Fintype.card E ≤ max (4 * v - 8) (3 * v - 2) := by
  classical
  choose side witness hit using somewhere
  let p (k : E) (x : J → Bool) := spoil (side k) k x
  let a (k : E) (x : J → Bool) := p k x ∧ ∃ i : J, ¬ p k (flip x {i})
  have col (k : E) : Fintype.card (J → Bool) ≤
      ∑ x : J → Bool, (mark (p k x) + mark (a k x)) :=
    slice_charge (p k) ⟨witness k, hit k⟩ (one (side k) k)
  have row (x : J → Bool) :
      (∑ k : E, (mark (p k x) + mark (a k x))) ≤ max (4 * v - 8) (3 * v - 2) := by
    rw [Finset.sum_add_distrib]
    have both : (∑ k : E, mark (p k x)) ≤
        (∑ k : E, mark (spoil false k x)) + ∑ k : E, mark (spoil true k x) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro k _
      cases e : side k <;> simp only [p, e] <;> omega
    have cf : (∑ k : E, mark (spoil false k x)) +
        (if corner x = true then 1 else 2) ≤ v := sheetCap false x
    have ct : (∑ k : E, mark (spoil true k x)) +
        (if corner x = true then 1 else 2) ≤ v := sheetCap true x
    cases e : corner x with
    | false =>
      have aa : (∑ k : E, mark (a k x)) ≤ ∑ k : E, mark (p k x) :=
        Finset.sum_le_sum fun k _ => mark_mono (fun h : a k x => h.1)
      simp [e] at cf ct
      refine le_trans ?_ (Nat.le_max_left _ _)
      omega
    | true =>
      have aa : (∑ k : E, mark (a k x)) ≤
          ∑ k : E, mark (∃ t, spoil t k x ∧ ∃ i : J, ¬ spoil t k (flip x {i})) :=
        Finset.sum_le_sum fun k _ => mark_mono (fun h : a k x => ⟨side k, h⟩)
      have ac : (∑ k : E, mark (a k x)) ≤ v := by
        apply aa.trans
        refine le_trans ?_ (cornerCap x e)
        apply Finset.sum_le_sum
        intro k _
        by_cases h : ∃ t, spoil t k x ∧ ∃ i : J, ¬ spoil t k (flip x {i}) <;>
          simp [mark, h]
      simp [e] at cf ct
      refine le_trans ?_ (Nat.le_max_right _ _)
      omega
  have constSum {α : Type} [Fintype α] (b : ℕ) :
      (∑ _i : α, b) = Fintype.card α * b := by simp
  have H : Fintype.card E * Fintype.card (J → Bool) ≤
      ∑ k : E, ∑ x : J → Bool, (mark (p k x) + mark (a k x)) := by
    calc
      _ = ∑ _k : E, Fintype.card (J → Bool) := (constSum (α := E) _).symm
      _ ≤ _ := Finset.sum_le_sum fun k _ => col k
  rw [Finset.sum_comm] at H
  have H' : Fintype.card E * Fintype.card (J → Bool) ≤
      Fintype.card (J → Bool) * max (4 * v - 8) (3 * v - 2) := by
    calc
      _ ≤ ∑ x : J → Bool, ∑ k : E, (mark (p k x) + mark (a k x)) := H
      _ ≤ ∑ _x : J → Bool, max (4 * v - 8) (3 * v - 2) :=
        Finset.sum_le_sum fun x _ => row x
      _ = _ := constSum (α := J → Bool) _
  rw [Nat.mul_comm (Fintype.card (J → Bool)) (max _ _)] at H'
  by_contra! h
  have pos : 0 < Fintype.card (J → Bool) := Fintype.card_pos
  exact (not_lt_of_ge H') (Nat.mul_lt_mul_of_pos_right h pos)

private noncomputable abbrev tap {I : Type} (x : I → Bool) (i : I) :=
  flip x {i}

private theorem tap_cancel {I : Type} (x : I → Bool) (i : I) :
    tap (tap x i) i = x := by
  classical
  funext j
  by_cases h : j = i <;> simp [flip, h]

private theorem tap_comm {I : Type} (x : I → Bool) (i j : I) :
    tap (tap x i) j = tap (tap x j) i := by
  classical
  by_cases h : i = j
  · subst j; rfl
  funext k
  by_cases hk : k = i
  · subst k; simp [tap, flip, h]
  · by_cases hj : k = j
    · subst k; simp [tap, flip, Ne.symm h]
    · simp [tap, flip, hk, hj]

private theorem bool_yes {b : Bool} (h : b ≠ false) : b = true := by
  cases b <;> simp_all

private theorem fixed_except {I : Type} (x y : I → Bool) (k : I)
    (h : ∀ i, i ≠ k → y i = x i) : y = x ∨ y = tap x k := by
  classical
  by_cases hk : y k = x k
  · left
    funext i
    by_cases e : i = k
    · subst i; exact hk
    · exact h i e
  · right
    funext i
    by_cases e : i = k
    · subst i
      cases ha : x k <;> cases hb : y k <;> simp_all [flip]
    · simp [flip, e, h i e]

private theorem third_rejects {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (hx : f x = false)
    (cap : sensitivityAt f x ≤ 2) {i j k : I}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : f (tap x i) = true) (hj : f (tap x j) = true) :
    f (tap x k) = false := by
  classical
  by_contra hk
  have sub : ({i,j,k} : Finset I) ⊆
      Finset.univ.filter (fun l => f (tap x l) ≠ f x) := by
    intro l hl
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · simp [hi, hx]
    · simp [hj, hx]
    · simpa only [hx] using hk
  have h : ({i,j,k} : Finset I).card ≤ sensitivityAt f x := Finset.card_le_card sub
  have hc : ({i,j,k} : Finset I).card = 3 := by simp [hij, hik, hjk]
  omega

private theorem count_directions {I E : Type} [Fintype I] [Fintype E]
    (f : (I → Bool) → Bool) (x : I → Bool) (e : E ↪ I)
    (q : E → Prop) [DecidablePred q] (T : Finset I)
    (apart : ∀ k, e k ∉ T)
    (inside : ∀ i ∈ T, f (tap x i) ≠ f x)
    (outside : ∀ k, q k → f (tap x (e k)) ≠ f x) :
    (∑ k : E, if q k then (1 : ℕ) else 0) + T.card ≤ sensitivityAt f x := by
  classical
  let U := Finset.univ.filter q
  have dis : Disjoint (U.map e) T := by
    apply Finset.disjoint_left.mpr
    intro i hi ht
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hi
    exact apart k ht
  have sub : U.map e ∪ T ⊆ Finset.univ.filter (fun i => f (tap x i) ≠ f x) := by
    intro i hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.mp hi with h | h
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp h
      exact outside k (Finset.mem_filter.mp hk).2
    · exact inside i h
  calc
    _ = (∑ _k ∈ U, (1 : ℕ)) + T.card := by
      simp only [U, Finset.sum_filter]
    _ = (U.map e ∪ T).card := by simp [Finset.card_union_of_disjoint dis]
    _ ≤ _ := Finset.card_le_card sub

def SheetBound (v N : ℕ) : Prop :=
  ∀ {J E : Type} [Fintype J] [Fintype E]
    (spoil : Bool → E → (J → Bool) → Prop) (corner : (J → Bool) → Bool),
    (∀ k, ∃ t x, spoil t k x) →
    (∀ t k x, spoil t k x → ∀ i j : J,
      ¬ spoil t k (flip x {i}) → ¬ spoil t k (flip x {j}) → i = j) →
    (∀ t x, (∑ k : E, if spoil t k x then (1 : ℕ) else 0) +
      (if corner x = true then 1 else 2) ≤ v) →
    (∀ x, corner x = true →
      (∑ k : E, if (∃ t, spoil t k x ∧ ∃ i : J, ¬ spoil t k (flip x {i}))
        then (1 : ℕ) else 0) ≤ v) →
    Fintype.card E ≤ N

private theorem chart_bound {I J E : Type} [Fintype I] [Fintype J] [Fintype E]
    {v N : ℕ} (bound : SheetBound v N) (f : (I → Bool) → Bool)
    (lo : ∀ z, f z = false → sensitivityAt f z ≤ 2)
    (hi : ∀ z, f z = true → sensitivityAt f z ≤ v)
    (y : (J → Bool) → I → Bool) (d : J ↪ I) (e : E ↪ I) (u : Bool ↪ I)
    (ed : ∀ k i, e k ≠ d i) (eu : ∀ k t, e k ≠ u t) (du : ∀ i t, d i ≠ u t)
    (motion : ∀ x i, y (flip x {i}) = tap (y x) (d i))
    (base : ∀ x, f (y x) = false)
    (sides : ∀ t x, f (tap (y x) (u t)) = true)
    (maximal : ∀ k, ∃ t x, f (tap (tap (y x) (u t)) (e k)) = false) :
    Fintype.card E ≤ N := by
  classical
  let X (t : Bool) (x : J → Bool) := tap (y x) (u t)
  let Z (t : Bool) (k : E) (x : J → Bool) := tap (X t x) (e k)
  let C (x : J → Bool) := tap (X false x) (u true)
  let p (t : Bool) (k : E) (x : J → Bool) : Prop := f (Z t k x) = false
  have sx (t : Bool) (x : J → Bool) : f (X t x) = true := sides t x
  have cs (t : Bool) (x : J → Bool) : tap (X t x) (u (!t)) = C x := by
    cases t
    · rfl
    · exact tap_comm _ _ _
  have opp (t : Bool) : u t ≠ u (!t) := by
    intro h
    have hh := u.injective h
    cases t <;> cases hh
  have zd (t : Bool) (k : E) (x : J → Bool) (i : J) :
      tap (Z t k x) (d i) = Z t k (flip x {i}) := by
    dsimp only [Z, X]
    rw [motion, tap_comm (tap (y x) (u t)) (e k) (d i), tap_comm (y x) (u t) (d i)]
  have ret (t : Bool) (k : E) (x : J → Bool) :
      f (tap (Z t k x) (e k)) = true := by
    change f (tap (tap (X t x) (e k)) (e k)) = true
    rw [tap_cancel, sx]
  have repair (t : Bool) (k : E) (x : J → Bool) (i : J)
      (h : ¬ p t k (flip x {i})) : f (tap (Z t k x) (d i)) = true := by
    rw [zd]
    exact bool_yes h
  apply bound p (fun x => f (C x)) maximal
  · intro t k x hx i j h₁ h₂
    by_contra ne
    have off := third_rejects f (Z t k x) hx (lo _ hx) (ed k i) (ed k j)
      (fun he => ne (d.injective he)) (ret t k x) (repair t k x i h₁)
    simp [repair t k x j h₂] at off
  · intro t x
    have back : f (tap (X t x) (u t)) = false := by
      change f (tap (tap (y x) (u t)) (u t)) = false
      rw [tap_cancel, base]
    have outside (k : E) (hk : p t k x) : f (tap (X t x) (e k)) ≠ f (X t x) := by
      change f (tap (X t x) (e k)) = false at hk
      simp [hk, sx]
    cases hc : f (C x) with
    | false =>
      have A := count_directions f (X t x) e (fun k => p t k x) {u t, u (!t)}
        (fun k => by simp [eu k t, eu k (!t)])
        (by
          intro i h
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl
          · simp [back, sx]
          · simp [cs, hc, sx]) outside
      refine le_trans ?_ (A.trans (hi _ (sx t x)))
      apply Nat.add_le_add
      · apply Finset.sum_le_sum
        intro k _
        by_cases h : p t k x <;> simp [h]
      · simp [hc, opp t]
    | true =>
      have A := count_directions f (X t x) e (fun k => p t k x) {u t}
        (fun k => by simp [eu k t])
        (by intro i h; obtain rfl := Finset.mem_singleton.mp h; simp [back, sx]) outside
      refine le_trans ?_ (A.trans (hi _ (sx t x)))
      apply Nat.add_le_add
      · apply Finset.sum_le_sum
        intro k _
        by_cases h : p t k x <;> simp [h]
      · simp [hc]
  · intro x hc
    let q (k : E) : Prop := ∃ t, p t k x ∧ ∃ i : J, ¬ p t k (flip x {i})
    have outside (k : E) : q k → f (tap (C x) (e k)) ≠ f (C x) := by
      rintro ⟨t, hs, i, hr⟩
      have off := third_rejects f (Z t k x) hs (lo _ hs)
        (ed k i) (eu k (!t)) (du i (!t)) (ret t k x) (repair t k x i hr)
      have eqn : tap (Z t k x) (u (!t)) = tap (C x) (e k) := by
        change tap (tap (X t x) (e k)) (u (!t)) = _
        rw [tap_comm (X t x) (e k) (u (!t)), cs]
      rw [eqn] at off
      simp [off, hc]
    have A := count_directions f (C x) e q ∅ (by simp) (by simp) outside
    have AA : (∑ k : E, if q k then (1 : ℕ) else 0) ≤ v := by
      simpa using A.trans (hi _ hc)
    refine le_trans ?_ AA
    apply Finset.sum_le_sum
    intro k _
    by_cases h : q k
    · have h' : ∃ t, p t k x ∧ ∃ i : J, ¬ p t k (flip x {i}) := h
      simp only [if_pos h', if_pos h, le_refl]
    · have h' : ¬ ∃ t, p t k x ∧ ∃ i : J, ¬ p t k (flip x {i}) := h
      simp only [if_neg h', if_neg h, le_refl]

theorem saturated_cover_of_budget {I : Type} [Fintype I] {v N : ℕ}
    (bound : SheetBound v N) (f : (I → Bool) → Bool)
    (lo : ∀ z, f z = false → sensitivityAt f z ≤ 2)
    (hi : ∀ z, f z = true → sensitivityAt f z ≤ v)
    (x : I → Bool) (hx : f x = false) (u : Bool ↪ I)
    (hs : ∀ t, f (flip x {u t}) = true) :
    ∃ E : Finset I, E.card ≤ N ∧ ∀ B : Finset I, f (flip x B) = true →
      (∃ t, u t ∈ B) ∨ 2 ≤ (B ∩ E).card := by
  classical
  let Good (D : Finset I) : Prop := (∀ t, u t ∉ D) ∧
    ∀ z : I → Bool, (∀ i, i ∉ D → z i = x i) →
      f z = false ∧ ∀ t, f (tap z (u t)) = true
  have init : Good ∅ := by
    refine ⟨by simp, ?_⟩
    intro z hz
    have eqn : z = x := funext fun i => hz i (by simp)
    rw [eqn]
    exact ⟨hx, hs⟩
  let G := Finset.univ.filter Good
  obtain ⟨D, hD, top⟩ := G.exists_max_image (fun T => T.card)
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, init⟩⟩
  have gd : Good D := (Finset.mem_filter.mp hD).2
  let E := Finset.univ.filter (fun i : I => i ∉ D ∧ ∀ t, i ≠ u t)
  let d : ↥D ↪ I := ⟨Subtype.val, Subtype.val_injective⟩
  let e : ↥E ↪ I := ⟨Subtype.val, Subtype.val_injective⟩
  have eD (k : ↥E) : k.val ∉ D := (Finset.mem_filter.mp k.property).2.1
  have eU (k : ↥E) (t : Bool) : k.val ≠ u t := (Finset.mem_filter.mp k.property).2.2 t
  let Y (z : ↥D → Bool) (i : I) := if h : i ∈ D then z ⟨i,h⟩ else x i
  have cube (z : ↥D → Bool) : f (Y z) = false ∧ ∀ t, f (tap (Y z) (u t)) = true :=
    gd.2 _ (fun i hn => by simp [Y, hn])
  have spare (z : ↥D → Bool) (k : ↥E) : f (tap (Y z) k.val) = false :=
    third_rejects f (Y z) (cube z).1 (lo _ (cube z).1)
      (fun h => (by decide : false ≠ true) (u.injective h))
      (eU k false).symm (eU k true).symm ((cube z).2 false) ((cube z).2 true)
  have maximal (k : ↥E) :
      ∃ t z, f (tap (tap (Y z) (u t)) k.val) = false := by
    by_contra missing
    have good : Good (insert k.val D) := by
      refine ⟨fun t => by simp [(eU k t).symm, gd.1 t], ?_⟩
      intro w hw
      let z : ↥D → Bool := fun i => w i.val
      have same (i : I) (ne : i ≠ k.val) : w i = Y z i := by
        by_cases h : i ∈ D
        · simp [Y, z, h]
        · simpa [Y, h] using hw i (by simp [ne, h])
      rcases fixed_except (Y z) w k.val same with he | he
      · rw [he]; exact cube z
      · rw [he]
        refine ⟨spare z k, fun t => ?_⟩
        rw [tap_comm (Y z) k.val (u t)]
        exact bool_yes (fun h => missing ⟨t, z, h⟩)
    have hm := top (insert k.val D) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, good⟩)
    have hlt : D.card < (insert k.val D).card := by
      rw [Finset.card_insert_of_notMem (eD k)]; omega
    exact (not_le_of_gt hlt) hm
  have motion (z : ↥D → Bool) (i : ↥D) : Y (flip z {i}) = tap (Y z) (d i) := by
    funext j
    by_cases hj : j ∈ D
    · by_cases eqn : j = i.val
      · subst j; simp [Y, d, flip, i.property]
      · have ne : (⟨j,hj⟩ : ↥D) ≠ i := fun h => eqn (congrArg Subtype.val h)
        simp [Y, d, flip, hj, ne, eqn]
    · have ne : j ≠ i.val := by intro h; subst j; exact hj i.property
      simp [Y, d, flip, hj, ne]
  have ED (k : ↥E) (i : ↥D) : e k ≠ d i := by
    change k.val ≠ i.val
    intro h
    exact eD k (h ▸ i.property)
  have DU (i : ↥D) (t : Bool) : d i ≠ u t := by
    change i.val ≠ u t
    intro h
    exact gd.1 t (h ▸ i.property)
  have hn := chart_bound bound f lo hi Y d e u ED eU DU motion
    (fun z => (cube z).1) (fun t z => (cube z).2 t) maximal
  refine ⟨E, by simpa only [Fintype.card_coe] using hn, ?_⟩
  intro B accept
  by_cases hside : ∃ t, u t ∈ B
  · exact Or.inl hside
  right
  let w := flip x B
  let z : ↥D → Bool := fun i => w i.val
  have diff (i : I) (hne : w i ≠ Y z i) : i ∈ B ∩ E := by
    have hd' : i ∉ D := fun h => hne (by simp [Y, z, h])
    have hb : i ∈ B := by
      by_contra h
      exact hne (by simp [Y, w, flip, hd', h])
    exact Finset.mem_inter.mpr ⟨hb, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hd', fun t he => hside ⟨t, he ▸ hb⟩⟩⟩
  have neq : w ≠ Y z := by
    intro he
    have hh : f w = true := accept
    rw [he, (cube z).1] at hh
    contradiction
  obtain ⟨i, him⟩ : ∃ i, w i ≠ Y z i := by
    by_contra! h
    exact neq (funext h)
  let k : ↥E := ⟨i, (Finset.mem_inter.mp (diff i him)).2⟩
  have ex : ∃ j, j ≠ i ∧ w j ≠ Y z j := by
    by_contra h
    have onlyAt (j : I) (hj : j ≠ i) : w j = Y z j := by
      by_contra bad
      exact h ⟨j, hj, bad⟩
    rcases fixed_except (Y z) w i onlyAt with he | he
    · exact neq he
    · have hh : f w = true := accept
      have ff : f (tap (Y z) i) = false := spare z k
      rw [he, ff] at hh
      contradiction
  obtain ⟨j, hji, hj⟩ := ex
  have sub : ({j,i} : Finset I) ⊆ B ∩ E := by
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact diff _ hj
    · exact diff _ him
  simpa [hji] using Finset.card_le_card sub

theorem sixteen_direction_cover {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (lo : ∀ z, f z = false → sensitivityAt f z ≤ 2)
    (hi : ∀ z, f z = true → sensitivityAt f z ≤ 6)
    (x : I → Bool) (hx : f x = false) (u : Bool ↪ I)
    (hs : ∀ t, f (flip x {u t}) = true) :
    ∃ E : Finset I, E.card ≤ 16 ∧ ∀ B : Finset I, f (flip x B) = true →
      (∃ t, u t ∈ B) ∨ 2 ≤ (B ∩ E).card := by
  apply saturated_cover_of_budget (v := 6) _ f lo hi x hx u hs
  intro J E _ _
  exact exterior_corner_budget 6

/-- A row is counted even if only a proper subset of it is still accepting. -/
theorem saturated_surviving_mass {I K : Type} [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool)
    (lo : ∀ z, f z = false → sensitivityAt f z ≤ 2)
    (hi : ∀ z, f z = true → sensitivityAt f z ≤ 6)
    (x : I → Bool) (hx : f x = false) (u : Bool ↪ I)
    (hs : ∀ t, f (flip x {u t}) = true)
    (W : K → Finset I) (w : K → ℝ) (hw : ∀ k, 0 ≤ w k)
    (cap : ∀ i, (∑ k : K, if i ∈ W k then w k else 0) ≤ 1)
    (live : ∀ k, ∃ A ⊆ W k, f (flip x A) = true) :
    (∑ k : K, w k) ≤ 10 := by
  classical
  obtain ⟨E, size, cover⟩ := sixteen_direction_cover f lo hi x hx u hs
  have number (k : K) : 2 ≤ 2 * mark (u false ∈ W k) + 2 * mark (u true ∈ W k) +
      ∑ i ∈ E, mark (i ∈ W k) := by
    obtain ⟨A, sub, hit⟩ := live k
    rcases cover A hit with ⟨t, ht⟩ | he
    · have hm := sub ht
      cases t
      · have : mark (u false ∈ W k) = 1 := by simp [mark, hm]
        omega
      · have : mark (u true ∈ W k) = 1 := by simp [mark, hm]
        omega
    · have hsub : A ∩ E ⊆ W k ∩ E := by
        intro i hi'
        exact Finset.mem_inter.mpr ⟨sub (Finset.mem_inter.mp hi').1, (Finset.mem_inter.mp hi').2⟩
      have hh := he.trans (Finset.card_le_card hsub)
      have eqf : E.filter (fun i => i ∈ W k) = W k ∩ E := by
        ext i
        simp [and_comm]
      have ec : (∑ i ∈ E, mark (i ∈ W k)) = (W k ∩ E).card := by
        calc
          _ = ∑ _i ∈ E.filter (fun i => i ∈ W k), (1 : ℕ) := by
            rw [Finset.sum_filter] <;> apply Finset.sum_congr rfl <;>
              intro i _ <;> by_cases h : i ∈ W k <;> simp [mark, h]
          _ = _ := by rw [eqf]; simp
      omega
  let c (i : I) (k : K) : ℝ := (mark (i ∈ W k) : ℝ) * w k
  have load (i : I) : (∑ k : K, c i k) ≤ 1 := by
    refine le_trans ?_ (cap i)
    apply Finset.sum_le_sum
    intro k _
    by_cases h : i ∈ W k <;> simp [c, mark, h]
  have row (k : K) : 2 * w k ≤
      2 * c (u false) k + 2 * c (u true) k + ∑ i ∈ E, c i k := by
    have hn : (2 : ℝ) ≤ 2 * (mark (u false ∈ W k) : ℝ) +
        2 * (mark (u true ∈ W k) : ℝ) + ∑ i ∈ E, (mark (i ∈ W k) : ℝ) := by
      exact_mod_cast number k
    simpa only [add_mul, mul_assoc, Finset.sum_mul, c] using
      mul_le_mul_of_nonneg_right hn (hw k)
  have exterior : (∑ k : K, ∑ i ∈ E, c i k) ≤ 16 := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _i ∈ E, (1 : ℝ) := Finset.sum_le_sum fun i _ => load i
      _ = (E.card : ℝ) := by simp
      _ ≤ 16 := by exact_mod_cast size
  have H := Finset.sum_le_sum (s := (Finset.univ : Finset K)) (fun k _ => row k)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at H
  linarith only [H, exterior, load (u false), load (u true)]

theorem disjoint_survivors_le_ten {I K : Type} [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool)
    (lo : ∀ z, f z = false → sensitivityAt f z ≤ 2)
    (hi : ∀ z, f z = true → sensitivityAt f z ≤ 6)
    (x : I → Bool) (hx : f x = false) (u : Bool ↪ I)
    (hs : ∀ t, f (flip x {u t}) = true)
    (W : K → Finset I) (hd : Pairwise fun a b => Disjoint (W a) (W b))
    (live : ∀ k, ∃ A ⊆ W k, f (flip x A) = true) :
    Fintype.card K ≤ 10 := by
  classical
  have cap (i : I) : (∑ k : K, if i ∈ W k then (1 : ℝ) else 0) ≤ 1 := by
    let S := Finset.univ.filter fun k : K => i ∈ W k
    have small : S.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      by_contra ne
      exact Finset.disjoint_left.mp (hd ne) (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    calc
      _ = ∑ _k ∈ S, (1 : ℝ) := by
        simp only [S, Finset.sum_filter]
      _ = (S.card : ℝ) := by simp
      _ ≤ 1 := by exact_mod_cast small
  have hh : (Fintype.card K : ℝ) ≤ 10 := by
    simpa using saturated_surviving_mass f lo hi x hx u hs W (fun _ => (1 : ℝ))
      (fun _ => zero_le_one) cap live
  exact_mod_cast hh

theorem saturated_blockSensitivityAt_le_ten {I : Type} [Fintype I]
    (f : (I → Bool) → Bool)
    (lo : ∀ z, f z = false → sensitivityAt f z ≤ 2)
    (hi : ∀ z, f z = true → sensitivityAt f z ≤ 6)
    (x : I → Bool) (hx : f x = false) (u : Bool ↪ I)
    (hs : ∀ t, f (flip x {u t}) = true) :
    blockSensitivityAt f x ≤ 10 := by
  classical
  unfold blockSensitivityAt
  apply Finset.sup_le
  intro B _
  split
  next h =>
    have hd : Pairwise fun a b : ↥B => Disjoint a.val b.val := by
      intro a b hab
      exact h.1 _ a.property _ b.property (fun eqn => hab (Subtype.ext eqn))
    have live (a : ↥B) : ∃ A ⊆ a.val, f (flip x A) = true := by
      refine ⟨a.val, Finset.Subset.rfl, bool_yes ?_⟩
      simpa only [hx] using (h.2 a.val a.property).2
    simpa only [Fintype.card_coe] using
      disjoint_survivors_le_ten f lo hi x hx u hs (fun a : ↥B => a.val) hd live
  next => exact Nat.zero_le _

/-- At a shift where the original singleton and the mate of a pair both accept,
at least three of the thirteen original rows have lost every accepting subset. -/
theorem three_dead_rows {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (lo : ∀ z, f z = false → sensitivityAt f z ≤ 2)
    (hi : ∀ z, f z = true → sensitivityAt f z ≤ 6)
    (x : I → Bool) (hx : f x = false) (u : Bool ↪ I)
    (hs : ∀ t, f (flip x {u t}) = true)
    (W : Fin 13 → Finset I) (hd : Pairwise fun a b => Disjoint (W a) (W b)) :
    ∃ D : Finset (Fin 13), 3 ≤ D.card ∧ ∀ k ∈ D, ∀ A ⊆ W k, f (flip x A) = false := by
  classical
  let L := Finset.univ.filter fun k : Fin 13 => ∃ A ⊆ W k, f (flip x A) = true
  have live (k : ↥L) : ∃ A ⊆ W k.val, f (flip x A) = true :=
    (Finset.mem_filter.mp k.property).2
  have small : L.card ≤ 10 := by
    simpa only [Fintype.card_coe] using
      disjoint_survivors_le_ten f lo hi x hx u hs (fun k : ↥L => W k.val)
        (fun {a b} h => hd (fun e => h (Subtype.ext e))) live
  refine ⟨Finset.univ \ L, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    have sz : (Finset.univ : Finset (Fin 13)).card = 13 := by simp
    omega
  · intro k hk A ha
    by_contra hn
    have mem : k ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, A, ha, bool_yes hn⟩
    exact (Finset.mem_sdiff.mp hk).2 mem

end SaturatedCorner



end Problem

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

namespace SingletonEscape

abbrev R := Fin 13

def moveCost (d : ℕ) : ℕ := 14 * d + if 3 ≤ d then 1 else 0

private def price (d : ℕ) : ℕ :=
  if d = 1 then 28 else if d = 2 then 11 else 7

private def demand (d : ℕ) : ℕ :=
  if d = 1 then 0 else if d = 2 then 28 else if d = 3 then 11 else 7

private noncomputable def receivers {I : Type} (G : R → Finset I) (i : I) : Finset R := by
  classical
  exact Finset.univ.filter fun k => i ∈ G k

private noncomputable def load {I : Type} (W G : R → Finset I) (i : I) : ℕ :=
  ∑ k ∈ receivers G i, price (W k).card

private theorem underpaid {I : Type} [Fintype I] (W G : R → Finset I)
    (disj : Pairwise fun a b => Disjoint (W a) (W b))
    (pos : ∀ k, 0 < (W k).card)
    (cap : ∀ k, (W k).card + (G k).card ≤ 6)
    (z : R) (hz : (W z).card = 1) (onlyOne : ∀ k, (W k).card = 1 → k = z) :
    ∃ d i, i ∈ W d ∧ load W G i < demand (W d).card := by
  classical
  by_contra! paid
  have upper :
      (∑ j, ∑ i ∈ W j, load W G i) ≤ ∑ k, (G k).card * price (W k).card := by
    calc
      (∑ j, ∑ i ∈ W j, load W G i) =
          ∑ i ∈ Finset.univ.biUnion W, load W G i :=
        (Finset.sum_biUnion (by intro a ha b hb hab; exact disj hab)).symm
      _ ≤ ∑ i, load W G i := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (by intros; exact Nat.zero_le _)
      _ = ∑ k, (G k).card * price (W k).card := by
        simp only [load, receivers, Finset.sum_filter]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        have e : Finset.univ.filter (fun i => i ∈ G k) = G k := by ext; simp
        rw [← Finset.sum_filter, e] <;> simp [nsmul_eq_mul]
  have lower :
      (∑ j, (W j).card * demand (W j).card) ≤ ∑ j, ∑ i ∈ W j, load W G i := by
    apply Finset.sum_le_sum
    intro j _
    calc
      (W j).card * demand (W j).card = ∑ _i ∈ W j, demand (W j).card := by
        simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun i hi => paid j i hi
  have deficit (k : R) :
      (G k).card * price (W k).card + 12 ≤
        (W k).card * demand (W k).card + (if k = z then 152 else 0) := by
    have hc := cap k
    have hp := pos k
    by_cases e : k = z
    · subst k
      simp only [hz] at hc ⊢
      norm_num [price, demand] <;> omega
    · have h1 : (W k).card ≠ 1 := fun h => e (onlyOne k h)
      simp only [if_neg e, Nat.add_zero]
      unfold price demand
      split_ifs <;> omega
  have total := Finset.sum_le_sum (s := (Finset.univ : Finset R)) fun k _ => deficit k
  norm_num [Finset.sum_add_distrib, nsmul_eq_mul, R] at total
  omega

private theorem rows_lower {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (y : I → Bool) (V : R → Finset I) (S : Finset R)
    (sep : Pairwise fun a b => Disjoint (V a) (V b))
    (hit : ∀ k ∈ S, f (flip y (V k)) ≠ f y) :
    S.card ≤ blockSensitivityAt f y := by
  classical
  have nonempty (k) (hk : k ∈ S) : (V k).Nonempty := by
    by_contra hn
    have e := Finset.not_nonempty_iff_eq_empty.mp hn
    have fl : flip y (V k) = y := by funext j; simp [e, flip]
    exact hit k hk (congrArg f fl)
  have inj : Set.InjOn V (↑S : Set R) := by
    intro a ha b hb e
    by_contra ne
    obtain ⟨j, hj⟩ := nonempty a ha
    exact Finset.disjoint_left.mp (sep ne) hj (e ▸ hj)
  have valid :
      (∀ A ∈ S.image V, ∀ B ∈ S.image V, A ≠ B → Disjoint A B) ∧
        ∀ B ∈ S.image V, B.Nonempty ∧ f (flip y B) ≠ f y := by
    constructor
    · intro A hA B hB ne
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hB
      exact sep (fun e => ne (congrArg V e))
    · intro B hB
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hB
      exact ⟨nonempty k hk, hit k hk⟩
  unfold blockSensitivityAt
  apply Finset.le_sup_of_le (Finset.mem_univ (S.image V))
  rw [if_pos valid, Finset.card_image_of_injOn inj]

theorem one_singleton_forces_eleven {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (W : R → Finset I)
    (hx : f x = false)
    (disj : Pairwise fun a b => Disjoint (W a) (W b))
    (hit : ∀ k, f (flip x (W k)) = true)
    (minimal : ∀ k A, A ⊆ W k → A.card < (W k).card → f (flip x A) = false)
    (z : R) (hz : (W z).card = 1) (onlyOne : ∀ k, (W k).card = 1 → k = z)
    (cap : ∀ v, f v = true → sensitivityAt f v ≤ 6)
    (opt : ∀ (y : I → Bool) (V : R → Finset I), f y = false →
      (Pairwise fun a b => Disjoint (V a) (V b)) →
      (∀ k, f (flip y (V k)) = true) →
      (∑ k, moveCost (W k).card) ≤ ∑ k, moveCost (V k).card) :
    ∃ i : I, f (flip x {i}) = false ∧ 2 ≤ sensitivityAt f (flip x {i}) ∧
      11 ≤ blockSensitivityAt f (flip x {i}) := by
  classical
  let G (k : R) := Finset.univ.filter fun i : I =>
    i ∉ W k ∧ f (flip (flip x {i}) (W k)) = false
  have pos (k : R) : 0 < (W k).card := by
    by_contra! hn
    have e : W k = ∅ := Finset.card_eq_zero.mp (by omega)
    have fl : flip x (W k) = x := by funext a; simp [flip, e]
    simpa [fl, hx] using hit k
  have budget (k : R) : (W k).card + (G k).card ≤ 6 := by
    have dg : Disjoint (W k) (G k) := Finset.disjoint_left.mpr
      fun _ h h' => (Finset.mem_filter.mp h').2.1 h
    have sub : W k ∪ G k ⊆ Finset.univ.filter
        (fun i => f (flip (flip x (W k)) {i}) ≠ f (flip x (W k))) := by
      intro i hi
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.mp hi with h | h
      · have fl : flip (flip x (W k)) {i} = flip x ((W k).erase i) := by
          funext a
          by_cases e : a = i
          · subst a; simp [flip, h]
          · simp [flip, e]
        have c := Finset.card_erase_add_one h
        rw [fl, minimal k _ (Finset.erase_subset _ _) (by omega), hit k]
        decide
      · have fl : flip (flip x (W k)) {i} = flip (flip x {i}) (W k) := by
          funext a
          by_cases e : a = i
          · subst a
            by_cases b : i ∈ W k <;> simp [flip, b]
          · simp [flip, e]
        rw [fl, (Finset.mem_filter.mp h).2.2, hit k]
        decide
    calc
      _ = (W k ∪ G k).card := (Finset.card_union_of_disjoint dg).symm
      _ ≤ sensitivityAt f (flip x (W k)) := Finset.card_le_card sub
      _ ≤ 6 := cap _ (hit k)
  obtain ⟨d, i, hi, cheap⟩ := underpaid W G disj pos budget z hz onlyOne
  let y := flip x {i}
  let L := receivers G i
  have memL (k : R) : k ∈ L ↔ i ∉ W k ∧ f (flip y (W k)) = false := by
    simp [L, receivers, G, y]
  have dw : 2 ≤ (W d).card := by
    have p := pos d
    by_contra! h
    have h1 : (W d).card = 1 := by omega
    simp [h1, demand] at cheap
  have y0 : f y = false := minimal d {i} (Finset.singleton_subset_iff.mpr hi) (by simpa)
  have outside {k : R} (ne : k ≠ d) : i ∉ W k :=
    fun h => Finset.disjoint_left.mp (disj ne) h hi
  have safe (k : R) (ne : k ≠ d) (h : k ∉ L) : f (flip y (W k)) = true := by
    cases e : f (flip y (W k)) with
    | false => exact False.elim (h ((memL k).2 ⟨outside ne, e⟩))
    | true => rfl
  have donor : f (flip y ((W d).erase i)) = true := by
    have fl : flip y ((W d).erase i) = flip x (W d) := by
      funext a
      by_cases e : a = i
      · subst a; simp [y, flip, hi]
      · simp [y, flip, e]
    rw [fl, hit d]
  let V (l k : R) : Finset I :=
    if k = d then (W d).erase i else if k = l then insert i (W k) else W k
  have sep (l : R) : Pairwise fun a b => Disjoint (V l a) (V l b) := by
    have orig (k : R) (a : I) (ha : a ∈ V l k) (hn : a ≠ i) : a ∈ W k := by
      by_cases h : k = d
      · subst k; simpa [V, hn] using ha
      · by_cases e : k = l
        · simp only [V, if_neg h, if_pos e, Finset.mem_insert] at ha
          exact ha.resolve_left hn
        · simpa only [V, if_neg h, if_neg e] using ha
    have owner (k : R) (h : i ∈ V l k) : k = l := by
      by_contra hn
      by_cases e : k = d
      · subst k; simp [V] at h
      · exact outside e (by simpa [V, e, hn] using h)
    intro a b hab
    apply Finset.disjoint_left.mpr
    intro u hu hv
    by_cases e : u = i
    · subst u; exact hab ((owner a hu).trans (owner b hv).symm)
    · exact Finset.disjoint_left.mp (disj hab) (orig a u hu e) (orig b u hv e)
  have works (l k : R) (hk : k = l ∨ k ∉ L) : f (flip y (V l k)) = true := by
    by_cases hd : k = d
    · subst k; simpa [V] using donor
    by_cases hl : k = l
    · have fl : flip y (insert i (W k)) = flip x (W k) := by
        funext a
        by_cases e : a = i
        · subst a; simp [y, flip, outside hd]
        · simp [y, flip, e]
      have hv : V l k = insert i (W k) := by simp only [V, if_neg hd, if_pos hl]
      rw [hv, fl, hit k]
    · simpa [V, hd, hl] using safe k hd (hk.resolve_left hl)
  have er := Finset.card_erase_add_one hi
  have smaller : moveCost ((W d).erase i).card < moveCost (W d).card := by
    unfold moveCost
    split_ifs <;> omega
  by_cases emp : L = ∅
  · have allhit := fun k => works d k (Or.inr (by simp [emp]))
    have lo := opt y (V d) y0 (sep d) allhit
    have lt : (∑ k, moveCost (V d k).card) < ∑ k, moveCost (W k).card := by
      apply Finset.sum_lt_sum
      · intro k _
        by_cases h : k = d
        · subst k; simpa [V] using smaller.le
        · simp [V, h]
      · exact ⟨d, Finset.mem_univ _, by simpa [V] using smaller⟩
    omega
  obtain ⟨l, hl⟩ := Finset.nonempty_iff_ne_empty.mpr emp
  have each (k) (h : k ∈ L) : price (W k).card ≤ load W G i :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (price (W j).card)) h
  have count : L.card * 7 ≤ load W G i := by
    calc
      _ = ∑ _k ∈ L, 7 := by simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun k _ => by unfold price; split_ifs <;> decide
  have lpos : 0 < L.card := Finset.card_pos.mpr ⟨l, hl⟩
  by_cases pair : (W d).card = 2
  · have bound : load W G i < 28 := by simpa [demand, pair] using cheap
    have zn : z ∉ L := by
      intro h
      have := each z h
      simp [hz, price] at this
      omega
    have zd : z ≠ d := by intro h; rw [h, pair] at hz; contradiction
    have zhit := safe z zd zn
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hz
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (show ((W d).erase i).card = 1 by omega)
    have ba : b ≠ a := by
      intro e
      have bm : b ∈ (W d).erase i := by simp [hb]
      exact Finset.disjoint_left.mp (disj zd.symm) (Finset.mem_erase.mp bm).2 (by simp [ha, e])
    refine ⟨i, y0, ?_, ?_⟩
    · have sb : f (flip y {b}) ≠ f y := by rw [← hb, donor, y0]; decide
      have sa : f (flip y {a}) ≠ f y := by rw [← ha, zhit, y0]; decide
      calc
        2 = ({b,a} : Finset I).card := by simp [ba]
        _ ≤ sensitivityAt f y := by
          apply Finset.card_le_card
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, sb⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, sa⟩
    · let S := (Finset.univ : Finset R) \ L.erase l
      have cS : S.card = 13 - (L.erase l).card := by
        simpa [S, R] using Finset.card_sdiff_of_subset (Finset.subset_univ (L.erase l))
      have cL := Finset.card_erase_add_one hl
      apply le_trans (show 11 ≤ S.card by omega)
      apply rows_lower f y (V l) S (sep l)
      intro k hk
      have ok : k = l ∨ k ∉ L := by
        by_cases e : k = l
        · exact Or.inl e
        · exact Or.inr fun h => (Finset.mem_sdiff.mp hk).2 (Finset.mem_erase.mpr ⟨e, h⟩)
      rw [works l k ok, y0]
      decide
  · have triple : (W d).card = 3 := by
      by_contra hn
      have n1 : (W d).card ≠ 1 := by omega
      simp [demand, n1, pair, hn] at cheap
      omega
    have bound : load W G i < 11 := by simpa [demand, triple] using cheap
    have big : 3 ≤ (W l).card := by
      have c := each l hl
      have p := pos l
      unfold price at c
      split_ifs at c <;> omega
    have cardL : L.card = 1 := by omega
    obtain ⟨t, ht⟩ := Finset.card_eq_one.mp cardL
    have tl : l = t := by simpa [ht] using hl
    have ld : l ≠ d := fun e => (memL l).1 hl |>.1 (e ▸ hi)
    have allhit (k : R) : f (flip y (V l k)) = true := by
      apply works
      by_cases h : k = l
      · exact Or.inl h
      · exact Or.inr (by simpa [ht, ← tl] using h)
    have lo := opt y (V l) y0 (sep l) allhit
    have balance (k : R) :
        moveCost (V l k).card + (if k = d then 15 else 0) =
        moveCost (W k).card + (if k = l then 14 else 0) := by
      by_cases hd : k = d
      · subst k
        have ec : ((W d).erase i).card = 2 := by omega
        norm_num [V, moveCost, triple, ec, ld.symm]
      by_cases hk : k = l
      · subst k
        have vl : V l l = insert i (W l) := by simp [V, ld]
        have ec : (V l l).card = (W l).card + 1 := by
          rw [vl]
          exact Finset.card_insert_of_notMem (outside ld)
        simp only [ec, if_neg ld, if_pos rfl, Nat.add_zero]
        unfold moveCost
        split_ifs <;> omega
      · simp [V, hd, hk]
    have eq := Finset.sum_congr (s₁ := (Finset.univ : Finset R)) rfl (fun k _ => balance k)
    simp only [Finset.sum_add_distrib] at eq
    simp at eq
    omega

end SingletonEscape



end Problem

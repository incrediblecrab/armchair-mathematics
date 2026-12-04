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

namespace SingletonGuard

variable {I : Type} [DecidableEq I]

def additions (f : Finset I → Bool) (U X : Finset I) (c : Bool) : Finset I :=
  U.filter fun i => i ∉ X ∧ f (insert i X) = c

def deletions (f : Finset I → Bool) (X : Finset I) (c : Bool) : Finset I :=
  X.filter fun i => f (X.erase i) = c

private theorem yes {b : Bool} (h : b ≠ false) : b = true := by
  cases b <;> simp_all

private theorem no {b : Bool} (h : b ≠ true) : b = false := by
  cases b <;> simp_all

private theorem safe_add {f : Finset I → Bool} {U B : Finset I} {i : I}
    (hb : f B = true) (hi : i ∈ U) (hg : i ∉ additions f U B false) :
    f (insert i B) = true := by
  by_cases h : i ∈ B
  · simpa only [Finset.insert_eq_of_mem h] using hb
  · exact yes fun e => hg (Finset.mem_filter.mpr ⟨hi, h, e⟩)

private theorem two_members {T : Finset I} {i j : I}
    (hne : i ≠ j) (hi : i ∈ T) (hj : j ∈ T) : 2 ≤ T.card := by
  have sub : ({i,j} : Finset I) ⊆ T :=
    Finset.insert_subset_iff.mpr ⟨hi, Finset.singleton_subset_iff.mpr hj⟩
  simpa [hne] using Finset.card_le_card sub

private theorem square {f : Finset I → Bool}
    (hd : ∀ X, f X = false → (deletions f X true).card ≤ 1)
    (X : Finset I) (i j : I)
    (hi : f (insert i X) = true) (hj : f (insert j X) = true) :
    f (insert j (insert i X)) = true := by
  by_cases hj' : j ∈ insert i X
  · simpa only [Finset.insert_eq_of_mem hj'] using hi
  by_cases hi' : i ∈ X
  · simpa only [Finset.insert_eq_of_mem hi'] using hj
  have hji : j ≠ i := fun e => hj' (by simp [e])
  have hij : i ∉ insert j X := by simp [Ne.symm hji, hi']
  apply yes
  intro bad
  have dj : j ∈ deletions f (insert j (insert i X)) true := by
    simp [deletions, hj', hi]
  have di : i ∈ deletions f (insert j (insert i X)) true := by
    rw [Finset.insert_comm j i]
    simp [deletions, hij, hj]
  have lo := two_members hji dj di
  have up := hd _ bad
  omega

private theorem cone {f : Finset I → Bool}
    (hd : ∀ X, f X = false → (deletions f X true).card ≤ 1)
    {A B : Finset I} (hb : f B = true)
    (seed : ∀ i ∈ A, f (insert i B) = true) : f (A ∪ B) = true := by
  have grow (S : Finset I) : S ⊆ A →
      f (S ∪ B) = true ∧ ∀ j ∈ A, f (insert j (S ∪ B)) = true := by
    induction S using Finset.induction_on with
    | empty =>
      intro _
      simpa only [Finset.empty_union] using And.intro hb seed
    | @insert i S _ ih =>
      intro h
      obtain ⟨hi,hs⟩ := Finset.insert_subset_iff.mp h
      obtain ⟨_,prev⟩ := ih hs
      have e : insert i S ∪ B = insert i (S ∪ B) := by
        ext k
        simp [or_assoc]
      rw [e]
      exact ⟨prev i hi, fun j hj => square hd _ i j (prev i hi) (prev j hj)⟩
  exact (grow A Finset.Subset.rfl).1

private theorem valley {f : Finset I → Bool} {U : Finset I}
    (cap : ∀ X ⊆ U, f X = false →
      (additions f U X true).card + 2 * (deletions f X true).card ≤ 2)
    {X : Finset I} (hx : X ⊆ U) {i j : I} (hi : i ∈ U) (hj : j ∈ U)
    (hc : f X = true) (hr : f (insert i X) = false) :
    f (insert j (insert i X)) = false := by
  by_cases h : j ∈ insert i X
  · simpa only [Finset.insert_eq_of_mem h] using hr
  have hi' : i ∉ X := by
    intro he
    simpa [Finset.insert_eq_of_mem he, hc] using hr
  have di : i ∈ deletions f (insert i X) true := by
    simp [deletions, hi', hc]
  apply no
  intro ht
  have aj : j ∈ additions f U (insert i X) true :=
    Finset.mem_filter.mpr ⟨hj, h, ht⟩
  have p := Finset.card_pos.mpr ⟨i,di⟩
  have q := Finset.card_pos.mpr ⟨j,aj⟩
  have lim := cap _ (Finset.insert_subset_iff.mpr ⟨hi,hx⟩) hr
  omega

private theorem boundary {f : Finset I → Bool} {U V : Finset I}
    (hv : V ⊆ U) (hz : f ∅ = false)
    (cap : ∀ X ⊆ U, f X = false → (additions f U X true).card ≤ 2) :
    ∃ M ⊆ V, f M = false ∧ (V \ M).card ≤ 2 := by
  let F := V.powerset.filter fun X => f X = false
  have hf : F.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),hz⟩⟩
  obtain ⟨M,hm,largest⟩ := Finset.exists_max_image F (fun X => X.card) hf
  obtain ⟨hmv,hr⟩ := Finset.mem_filter.mp hm
  have mv := Finset.mem_powerset.mp hmv
  refine ⟨M,mv,hr,le_trans (Finset.card_le_card ?_) (cap M (mv.trans hv) hr)⟩
  intro i hi
  obtain ⟨hiv,him⟩ := Finset.mem_sdiff.mp hi
  refine Finset.mem_filter.mpr ⟨hv hiv,him,yes fun bad => ?_⟩
  have hmem : insert i M ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hiv,mv⟩),bad⟩
  have he := largest _ hmem
  simp [him] at he

private theorem minimal_term {f : Finset I → Bool} {X : Finset I} (hx : f X = true) :
    ∃ C ⊆ X, f C = true ∧ ∀ i ∈ C, f (C.erase i) = false := by
  let F := X.powerset.filter fun Y => f Y = true
  have hf : F.Nonempty := ⟨X,Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr Finset.Subset.rfl,hx⟩⟩
  obtain ⟨C,hC,smallest⟩ := Finset.exists_min_image F (fun Y => Y.card) hf
  obtain ⟨hc,h⟩ := Finset.mem_filter.mp hC
  have sub := Finset.mem_powerset.mp hc
  refine ⟨C,sub,h,fun i hi => no fun bad => ?_⟩
  have mem : C.erase i ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans sub),bad⟩
  have le := smallest _ mem
  change C.card ≤ (C.erase i).card at le
  rw [Finset.card_erase_of_mem hi] at le
  have pos := Finset.card_pos.mpr ⟨i,hi⟩
  omega

private theorem split_cost (U D M : Finset I) :
    (U \ M).card ≤ D.card + ((U \ D) \ M).card := by
  calc
    _ ≤ (D ∪ ((U \ D) \ M)).card := by
      apply Finset.card_le_card
      intro i hi
      obtain ⟨hu,hm⟩ := Finset.mem_sdiff.mp hi
      by_cases hd : i ∈ D
      · exact Finset.mem_union_left _ hd
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hu,hd⟩,hm⟩)
    _ ≤ _ := Finset.card_union_le _ _

private theorem face_two {f : Finset I → Bool} (U : Finset I) (hz : f ∅ = false)
    (hd : ∀ X, f X = false → (deletions f X true).card ≤ 1)
    (h0 : ∀ X ⊆ U, f X = false →
      (additions f U X true).card + 2 * (deletions f X true).card ≤ 2)
    (h1 : ∀ X ⊆ U, f X = true →
      (additions f U X false).card + 2 * (deletions f X false).card ≤ 6) :
    ∃ M ⊆ U, (U \ M).card ≤ 4 ∧ ∀ X ⊆ M, f X = false := by
  have cap (X : Finset I) (hX : X ⊆ U) (hr : f X = false) :
      (additions f U X true).card ≤ 2 := by
    have := h0 X hX hr
    omega
  suffices cut : ∃ D : Finset I, D.card ≤ 2 ∧
      ∀ M ⊆ U \ D, f M = false → ∀ X ⊆ M, f X = false by
    obtain ⟨D,price,cold⟩ := cut
    have sub : U \ D ⊆ U := fun _ h => (Finset.mem_sdiff.mp h).1
    obtain ⟨M,hm,hr,hc⟩ := boundary sub hz cap
    exact ⟨M,hm.trans sub,by have := split_cost U D M; omega,cold M hm hr⟩
  by_cases hp : ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧
      f {a} = false ∧ f {b} = false ∧ f {a,b} = true
  · obtain ⟨a,ha,b,hb,hab,sa,sb,pin⟩ := hp
    let B : Finset I := {a,b}
    let G := additions f U B false
    have bU : B ⊆ U := Finset.insert_subset_iff.mpr ⟨ha,Finset.singleton_subset_iff.mpr hb⟩
    have da : a ∈ deletions f B false := by simp [deletions,B,hab,sb]
    have db : b ∈ deletions f B false := by
      rw [show B = {b,a} by ext k; simp [B,or_comm]]
      simp [deletions, Ne.symm hab, sa]
    have d2 := two_members hab da db
    have budget := h1 B bU pin
    have g2 : G.card ≤ 2 := by dsimp [G]; omega
    refine ⟨G,g2,?_⟩
    let V := U \ G
    have vu : V ⊆ U := fun _ h => (Finset.mem_sdiff.mp h).1
    have av : a ∈ V := by simp [V,G,additions,B,ha]
    have bv : b ∈ V := by simp [V,G,additions,B,hb]
    have anchor (Y : Finset I) (hy : Y ⊆ V) : f (insert b (insert a Y)) = true := by
      have e : Y ∪ B = insert b (insert a Y) := by
        ext k
        simp [B,or_assoc,or_left_comm,or_comm]
      rw [← e]
      exact cone hd pin fun i hi => safe_add pin (vu (hy hi)) (Finset.mem_sdiff.mp (hy hi)).2
    have step (Y : Finset I) (hy : Y ⊆ V) (ht : f Y = true) (j : I) (hj : j ∈ V) :
        f (insert j Y) = true := by
      apply yes
      intro bad
      have ax : f (insert a Y) = true := by
        apply yes
        intro badA
        have v := valley h0 (hy.trans vu) ha hb ht badA
        rw [anchor Y hy] at v
        contradiction
      have badJA : f (insert j (insert a Y)) = false := by
        rw [Finset.insert_comm j a]
        exact valley h0 (hy.trans vu) (vu hj) ha ht bad
      have v := valley h0 (Finset.insert_subset_iff.mpr ⟨ha,hy.trans vu⟩) (vu hj) hb ax badJA
      rw [Finset.insert_comm j a Y, anchor _ (Finset.insert_subset_iff.mpr ⟨hj,hy⟩)] at v
      contradiction
    intro M hm hr X hX
    apply no
    intro ht
    have hot := cone hd ht (A := M) fun j hj => step X (hX.trans hm) ht j (hm hj)
    rw [Finset.union_eq_left.mpr hX,hr] at hot
    contradiction
  · let S := additions f U ∅ true
    refine ⟨S,cap ∅ (Finset.empty_subset _) hz,?_⟩
    intro M hm hr X hX
    apply no
    intro ht
    obtain ⟨C,cX,hc,hmin⟩ := minimal_term ht
    have cm := cX.trans hX
    have cv := cm.trans hm
    have cu : C ⊆ U := fun _ hi => (Finset.mem_sdiff.mp (cv hi)).1
    have sing (i : I) (hi : i ∈ C) : f {i} = false := by
      apply no
      intro hit
      exact (Finset.mem_sdiff.mp (cv hi)).2
        (Finset.mem_filter.mpr ⟨cu hi,by simp,by simpa using hit⟩)
    have big : 3 ≤ C.card := by
      by_contra! small
      have casesC : C.card = 0 ∨ C.card = 1 ∨ C.card = 2 := by omega
      rcases casesC with e | e | e
      · simpa [Finset.card_eq_zero.mp e,hz] using hc
      · obtain ⟨i,he⟩ := Finset.card_eq_one.mp e
        have h := sing i (by simp [he])
        rw [he,h] at hc
        contradiction
      · obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp e
        have ha : a ∈ C := by simp [he]
        have hb : b ∈ C := by simp [he]
        exact hp ⟨a,cu ha,b,cu hb,hab,sing a ha,sing b hb,he ▸ hc⟩
    have dC : deletions f C false = C := by
      ext i
      exact ⟨fun h => (Finset.mem_filter.mp h).1,
        fun hi => Finset.mem_filter.mpr ⟨hi,hmin i hi⟩⟩
    have lim := h1 C cu hc
    rw [dC] at lim
    have emptyG : additions f U C false = ∅ := Finset.card_eq_zero.mp (by omega)
    have hot := cone hd hc (A := M) fun i hi =>
      safe_add hc (Finset.mem_sdiff.mp (hm hi)).1 (by simp [emptyG])
    rw [Finset.union_eq_left.mpr cm,hr] at hot
    contradiction

/-- At weighted budget `(3,2)`, one accepting singleton suffices for a
    nine-coordinate zero-certificate, regardless of the other singletons. -/
theorem nine_coordinate_certificate [Fintype I] (f : Finset I → Bool)
    (hz : f ∅ = false) (u : I) (hu : f {u} = true)
    (h0 : ∀ X, f X = false →
      (additions f Finset.univ X true).card + 2 * (deletions f X true).card ≤ 3)
    (h1 : ∀ X, f X = true →
      (additions f Finset.univ X false).card + 2 * (deletions f X false).card ≤ 6) :
    ∃ T : Finset I, T.card ≤ 9 ∧ ∀ X, Disjoint X T → f X = false := by
  have hd (X : Finset I) (hr : f X = false) : (deletions f X true).card ≤ 1 := by
    have := h0 X hr
    omega
  let G := additions f Finset.univ {u} false
  let D := insert u G
  let U := Finset.univ \ D
  have du : u ∈ deletions f {u} false := by simp [deletions,hz]
  have pos := Finset.card_pos.mpr ⟨u,du⟩
  have lim := h1 {u} hu
  have g4 : G.card ≤ 4 := by dsimp [G]; omega
  have ug : u ∉ G := by simp [G,additions]
  have d5 : D.card ≤ 5 := by simpa [D,ug] using (show G.card + 1 ≤ 5 by omega)
  have out : u ∉ U := by simp [U,D]
  have lit (X : Finset I) (hx : X ⊆ U) : f (insert u X) = true := by
    have e : X ∪ {u} = insert u X := by ext k; simp [or_comm]
    rw [← e]
    apply cone hd hu
    intro i hi
    apply safe_add hu (Finset.mem_univ i)
    intro hg
    exact (Finset.mem_sdiff.mp (hx hi)).2 (Finset.mem_insert_of_mem hg)
  have sub (X : Finset I) (c : Bool) :
      additions f U X c ⊆ additions f Finset.univ X c := fun i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  have free0 (X : Finset I) (hx : X ⊆ U) (hr : f X = false) :
      (additions f U X true).card + 2 * (deletions f X true).card ≤ 2 := by
    have extra : u ∉ additions f U X true := fun h => out (Finset.mem_filter.mp h).1
    have inc : insert u (additions f U X true) ⊆ additions f Finset.univ X true :=
      Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,fun h => out (hx h),lit X hx⟩,sub _ _⟩
    have count := Finset.card_le_card inc
    rw [Finset.card_insert_of_notMem extra] at count
    have := h0 X hr
    omega
  have free1 (X : Finset I) (_ : X ⊆ U) (ht : f X = true) :
      (additions f U X false).card + 2 * (deletions f X false).card ≤ 6 := by
    exact le_trans (Nat.add_le_add_right (Finset.card_le_card (sub X false)) _) (h1 X ht)
  obtain ⟨M,_,cost,cold⟩ := face_two U hz hd free0 free1
  refine ⟨Finset.univ \ M,?_,?_⟩
  · have split := split_cost Finset.univ D M
    change (Finset.univ \ M).card ≤ D.card + (U \ M).card at split
    omega
  · intro X h
    apply cold X
    intro i hi
    by_contra hm
    exact Finset.disjoint_left.mp h hi (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hm⟩)

end SingletonGuard



end Problem

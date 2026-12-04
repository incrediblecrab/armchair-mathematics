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

namespace FractionalSeedKernel

open Finset
open scoped Classical

private theorem sparse_cone {K V : Type*} [Fintype K]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (v : K → V) (w : K → ℝ) (hw : ∀ j, 0 ≤ w j) :
    ∃ q : K → ℝ, (∀ j, 0 ≤ q j) ∧
      (∀ j, 0 < q j → 0 < w j) ∧
      (∑ j, q j • v j) = (∑ j, w j • v j) ∧
      (univ.filter fun j => 0 < q j).card ≤ Module.finrank ℝ V := by
  classical
  let y := ∑ j, w j • v j
  let U := univ.filter fun j => 0 < w j
  let Q (n : ℕ) := ∃ (s : Finset K) (a : K → ℝ),
    s ⊆ U ∧ s.card = n ∧ (∀ j ∈ s, 0 ≤ a j) ∧ (∑ j ∈ s, a j • v j) = y
  have init : (∑ j ∈ U, w j • v j) = y := by
    apply sum_subset (subset_univ U)
    intro j hj hn
    have h : ¬ 0 < w j := fun h => hn (mem_filter.mpr ⟨hj, h⟩)
    simp [le_antisymm (le_of_not_gt h) (hw j)]
  have ex : ∃ n, Q n :=
    ⟨U.card, U, w, Finset.Subset.rfl, rfl, fun j _ => hw j, init⟩
  obtain ⟨s, a, hsU, hs, ha, hy⟩ := Nat.find_spec ex
  by_cases small : s.card ≤ Module.finrank ℝ V
  · let q (j : K) := if j ∈ s then a j else 0
    have sub : (univ.filter fun j => 0 < q j) ⊆ s := by
      intro j hj
      have hp := (mem_filter.mp hj).2
      by_contra hn
      simp [q, hn] at hp
    refine ⟨q, ?_, ?_, ?_, (card_le_card sub).trans small⟩
    · intro j
      by_cases hj : j ∈ s
      · simpa [q, hj] using ha j hj
      · simp [q, hj]
    · intro j hj
      exact (mem_filter.mp (hsU (sub (mem_filter.mpr ⟨mem_univ _, hj⟩)))).2
    · calc
        (∑ j, q j • v j) = ∑ j ∈ s, q j • v j :=
          (sum_subset (subset_univ s) (fun j _ hn => by simp [q, hn])).symm
        _ = ∑ j ∈ s, a j • v j := sum_congr rfl fun j hj => by simp [q, hj]
        _ = _ := hy
  · exfalso
    have hdep : ¬ LinearIndependent ℝ (fun j : ↥s => v j.val) := by
      intro h
      apply small
      simpa using h.fintype_card_le_finrank
    have dep : ∃ g : ↥s → ℝ, (∑ j, g j • v j.val) = 0 ∧ ∃ j, g j ≠ 0 := by
      by_contra! H
      apply hdep
      apply Fintype.linearIndependent_iff.mpr
      intro g hg
      first | exact H g hg | exact funext (H g hg)
    have posdep : ∃ g : ↥s → ℝ, (∑ j, g j • v j.val) = 0 ∧ ∃ j, 0 < g j := by
      obtain ⟨g, hg, j, hj⟩ := dep
      rcases lt_or_gt_of_ne hj with h | h
      · refine ⟨fun i => -g i, ?_, j, neg_pos.mpr h⟩
        simp only [neg_smul, sum_neg_distrib, hg, neg_zero]
      · exact ⟨g, hg, j, h⟩
    obtain ⟨g, hg, j, hj⟩ := posdep
    let T := univ.filter fun i : ↥s => 0 < g i
    have hT : T.Nonempty := ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
    obtain ⟨u, hu, hleast⟩ := T.exists_min_image (fun i : ↥s => a i.val / g i) hT
    have hgu : 0 < g u := (mem_filter.mp hu).2
    let b := a u.val / g u
    have hb : 0 ≤ b := div_nonneg (ha _ u.property) hgu.le
    let d (i : K) := if hi : i ∈ s then g ⟨i, hi⟩ else 0
    let a' (i : K) := a i - b * d i
    have ha' (i : K) (hi : i ∈ s) : 0 ≤ a' i := by
      simp only [a', d, dif_pos hi]
      apply sub_nonneg.mpr
      by_cases h : 0 < g ⟨i, hi⟩
      · exact (le_div_iff₀ h).mp
          (hleast ⟨i, hi⟩ (mem_filter.mpr ⟨mem_univ _, h⟩))
      · exact (mul_nonpos_of_nonneg_of_nonpos hb (le_of_not_gt h)).trans (ha i hi)
    have hau : a' u.val = 0 := by
      simp only [a', d, dif_pos u.property, b, div_mul_cancel₀ _ hgu.ne', sub_self]
    have hd : (∑ i ∈ s, d i • v i) = 0 := by
      calc
        _ = ∑ i : ↥s, d i.val • v i.val :=
          (sum_attach s (fun i => d i • v i)).symm
        _ = ∑ i : ↥s, g i • v i.val := sum_congr rfl fun i _ => by simp [d, i.property]
        _ = 0 := hg
    have hy' : (∑ i ∈ s, a' i • v i) = y := by
      simp only [a', sub_smul, mul_smul, sum_sub_distrib, ← Finset.smul_sum,
        hd, smul_zero, sub_zero, hy]
    have hnew : Q (s.erase u.val).card := by
      refine ⟨s.erase u.val, a', (erase_subset _ _).trans hsU, rfl,
        fun i hi => ha' i ((erase_subset _ _) hi), ?_⟩
      calc
        _ = ∑ i ∈ s, a' i • v i := by
          apply sum_subset (erase_subset _ _)
          intro i hi hn
          have he : i = u.val := by
            by_contra h
            exact hn (mem_erase.mpr ⟨h, hi⟩)
          simp [he, hau]
        _ = y := hy'
    have low := Nat.find_min' ex hnew
    have hpos := card_pos.mpr (show s.Nonempty from ⟨u.val, u.property⟩)
    have he := card_erase_of_mem u.property
    omega

noncomputable def load {I J : Type*} [Fintype J] (B : J → Finset I)
    (p : J → ℝ) (i : I) : ℝ :=
  ∑ j, if i ∈ B j then p j else 0

private theorem total_load {I J : Type*} [Fintype I] [Fintype J]
    (B : J → Finset I) (p : J → ℝ) :
    (∑ i, load B p i) = ∑ j, ((B j).card : ℝ) * p j := by
  classical
  unfold load
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  have hf : (univ.filter fun i => i ∈ B j) = B j := by ext; simp
  rw [← sum_filter, hf]
  simp [nsmul_eq_mul]

private theorem count_pos {K : Type*} [Fintype K] (p : K → ℝ) :
    (univ.filter fun j => 0 < p j).card = ∑ j, if 0 < p j then 1 else 0 := by
  classical
  rw [← sum_filter]
  simp

/-- A strict unit-load fractional seed of rank `r` and mass above `k` needs
at most `r*k+1` original blocks. In particular the rank-three, mass-above-nine
search is complete on at most 28 blocks, hence at most 84 used coordinates.
Slack variables count the nonsaturated coordinates against the same dimension
bound as the positive blocks. -/
theorem sparse_excess {I J : Type*} [Fintype I] [Fintype J]
    (B : J → Finset I) (w : J → ℝ) (r k : ℕ)
    (hr : ∀ j, (B j).card ≤ r) (hw : ∀ j, 0 ≤ w j)
    (hload : ∀ i, load B w i ≤ 1) (hexcess : (k : ℝ) < ∑ j, w j) :
    ∃ p : J → ℝ, (∀ j, 0 ≤ p j) ∧ (∀ j, 0 < p j → 0 < w j) ∧
      (∀ i, load B p i ≤ 1) ∧ (k : ℝ) < ∑ j, p j ∧
      (univ.filter fun j => 0 < p j).card ≤ r*k+1 := by
  classical
  let M := ∑ j, w j
  let t := min M ((k : ℝ) + 1 / ((r : ℝ) + 1))
  have hk : (0 : ℝ) ≤ k := by positivity
  have hm : 0 < M := hk.trans_lt hexcess
  have ht : (k : ℝ) < t := lt_min hexcess (by dsimp; positivity)
  let a := t / M
  have ha : 0 ≤ a := div_nonneg (hk.trans ht.le) hm.le
  have ha1 : a ≤ 1 := (div_le_iff₀ hm).mpr (by simpa using
    (min_le_left M ((k : ℝ) + 1 / ((r : ℝ) + 1))))
  let w' (j : J) := a * w j
  have hm' : (∑ j, w' j) = t := by
    simp only [w', ← mul_sum]
    exact div_mul_cancel₀ _ hm.ne'
  have hl' (i : I) : load B w' i ≤ 1 := by
    have h : load B w' i = a * load B w i := by
      unfold load
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      by_cases hj : i ∈ B j <;> simp [hj, w']
    rw [h]
    exact (mul_le_mul_of_nonneg_left (hload i) ha).trans (by simpa using ha1)
  let v : J ⊕ I → Option I → ℝ
    | .inl _, none => 1
    | .inl j, some i => if i ∈ B j then 1 else 0
    | .inr _, none => 0
    | .inr h, some i => if h = i then 1 else 0
  let z : J ⊕ I → ℝ := Sum.elim w' (fun i => 1 - load B w' i)
  have hz : ∀ b, 0 ≤ z b := by
    rintro (j | i)
    · exact mul_nonneg ha (hw j)
    · exact sub_nonneg.mpr (hl' i)
  obtain ⟨q, hq, hsub, heq, hcard⟩ := sparse_cone v z hz
  let p (j : J) := q (.inl j)
  have mass (c : J ⊕ I → ℝ) :
      (∑ b, c b • v b) none = ∑ j, c (.inl j) := by
    simp [Fintype.sum_sum_type, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v]
  have coord (c : J ⊕ I → ℝ) (i : I) :
      (∑ b, c b • v b) (some i) = load B (fun j => c (.inl j)) i + c (.inr i) := by
    simp [Fintype.sum_sum_type, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v,
      load, mul_ite]
  have hpM : (∑ j, p j) = t := by
    have e := congrFun heq none
    rw [mass, mass] at e
    exact e.trans hm'
  have bal (i : I) : load B p i + q (.inr i) = 1 := by
    have e := congrFun heq (some i)
    rw [coord, coord] at e
    change load B p i + q (.inr i) = load B w' i + (1 - load B w' i) at e
    linarith
  refine ⟨p, fun j => hq (.inl j), ?_, ?_, hpM.symm ▸ ht, ?_⟩
  · intro j hj
    have h : 0 < a * w j := hsub (.inl j) hj
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos ha hn)) h
  · intro i
    linarith [bal i, hq (.inr i)]
  · let D := ∑ i : I, if 0 < q (.inr i) then 1 else (0 : ℕ)
    let N := ∑ i : I, if 0 < q (.inr i) then 0 else (1 : ℕ)
    have partition : D + N = Fintype.card I := by
      dsimp only [D, N]
      rw [← sum_add_distrib]
      calc
        _ = ∑ _i : I, (1 : ℕ) := by
          apply sum_congr rfl
          intro i _
          by_cases h : 0 < q (.inr i) <;> simp [h]
        _ = _ := by simp
    have hN : (N : ℝ) ≤ ∑ i, load B p i := by
      dsimp only [N]
      rw [Nat.cast_sum]
      apply sum_le_sum
      intro i _
      by_cases h : 0 < q (.inr i)
      · simp only [if_pos h, Nat.cast_zero]
        exact sum_nonneg fun j _ => by
          by_cases hj : i ∈ B j <;> simp [hj, p, hq]
      · have he := le_antisymm (le_of_not_gt h) (hq (.inr i))
        simp only [if_neg h, Nat.cast_one]
        linarith [bal i]
    have bound : (∑ i, load B p i) ≤ (r : ℝ) * t := by
      rw [total_load, ← hpM, mul_sum]
      apply sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr j) (hq (.inl j))
    have hr0 : (0 : ℝ) ≤ r := by positivity
    have frac : (r : ℝ) * (1 / ((r : ℝ) + 1)) < 1 := by
      rw [← mul_div_assoc, mul_one]
      apply (div_lt_iff₀ (by positivity : 0 < (r : ℝ) + 1)).mpr
      linarith
    have hreal : (N : ℝ) < (r : ℝ)*k+1 := by
      calc
        _ ≤ _ := hN.trans bound
        _ ≤ (r : ℝ) * ((k : ℝ) + 1 / ((r : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hr0
        _ < _ := by rw [mul_add]; linarith
    have hn : N < r*k+1 := by exact_mod_cast hreal
    have rank : Module.finrank ℝ (Option I → ℝ) = Fintype.card I + 1 := by simp
    rw [rank, count_pos, Fintype.sum_sum_type] at hcard
    change (∑ j, if 0 < p j then 1 else (0 : ℕ)) + D ≤ Fintype.card I + 1 at hcard
    rw [count_pos]
    omega

end FractionalSeedKernel



end Problem

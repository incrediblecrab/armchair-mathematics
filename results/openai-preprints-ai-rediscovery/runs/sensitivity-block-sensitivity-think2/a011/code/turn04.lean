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

namespace PricedStable

def up {I : Type} [Fintype I] [DecidableEq I]
    (f : Finset I → Bool) (X : Finset I) : Finset I :=
  Finset.univ.filter fun i => i ∉ X ∧ f (insert i X) ≠ f X

def down {I : Type} [DecidableEq I]
    (f : Finset I → Bool) (X : Finset I) : Finset I :=
  X.filter fun i => f (X.erase i) ≠ f X

private theorem indicator_sum {I : Type} [Fintype I] [DecidableEq I]
    (D : Finset I) (v : I → ℝ) :
    (∑ i : I, if i ∈ D then v i else 0) = ∑ i ∈ D, v i := by
  have h : Finset.univ.filter (fun i => i ∈ D) = D := by ext; simp
  rw [← Finset.sum_filter, h]

/-- A common cut for each guard class suffices even with squared coordinate
capacities. The cut is charged by the ratio of two selected coordinate prices. -/
theorem class_cut_bound {I K : Type} [Fintype I] [DecidableEq I] [Fintype K]
    (A G : K → Finset I) (H : Finset I → Finset I)
    (w : I → ℝ) (hw : ∀ i, 0 < w i) (a : K → ℝ) (ha : ∀ k, 0 ≤ a k)
    (s t : ℝ) (ht : 0 ≤ t)
    (load : ∀ i, (∑ k ∈ Finset.univ.filter (fun k => i ∈ A k), a k) ≤ (w i)^2)
    (meet : ∀ k, (A k ∩ H (G k)).Nonempty)
    (cut : ∀ k, (∑ i ∈ H (G k), w i) ≤ s)
    (budget : ∀ k, ∀ i ∈ A k, s * w i + (∑ j ∈ G k, (w j)^2) ≤ t)
    (separate : ∀ k l, G k ≠ G l →
      2 ≤ (A l ∩ G k).card + (A k ∩ G l).card) :
    (∑ k, a k) ≤ t := by
  classical
  choose p hp using meet
  have pa (k) : p k ∈ A k := (Finset.mem_inter.mp (hp k)).1
  have ph (k) : p k ∈ H (G k) := (Finset.mem_inter.mp (hp k)).2
  let z (k : K) (i : I) : ℝ :=
    (if i ∈ H (G k) then w (p k) / w i else 0) + (if i ∈ G k then 1 else 0)
  have hz (k i) : 0 ≤ z k i := by
    dsimp only [z]
    apply add_nonneg
    · split <;> positivity [hw (p k), hw i]
    · split <;> norm_num
  have energy (k) : (∑ i, (w i)^2 * z k i) ≤ t := by
    have term (i) : (w i)^2 * z k i =
        (if i ∈ H (G k) then w i * w (p k) else 0) +
        (if i ∈ G k then (w i)^2 else 0) := by
      by_cases h : i ∈ H (G k) <;> by_cases g : i ∈ G k <;>
        simp [z, h, g] <;> field_simp [(hw i).ne'] <;> ring
    simp_rw [term]
    rw [Finset.sum_add_distrib, indicator_sum, indicator_sum, ← Finset.sum_mul]
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (cut k) (hw (p k)).le) _).trans
      (budget k _ (pa k))
  let T (k l : K) : ℝ := ∑ i ∈ A l, z k i
  have direct (k l) (h : G k = G l) : w (p k) / w (p l) ≤ T k l := by
    have m : p l ∈ H (G k) := h ▸ ph l
    calc
      _ ≤ z k (p l) := by
        simp only [z, if_pos m, le_add_iff_nonneg_right]
        split <;> norm_num
      _ ≤ _ := Finset.single_le_sum (fun i _ => hz k i) (pa l)
  have guard (k l) : ((A l ∩ G k).card : ℝ) ≤ T k l := by
    calc
      _ = ∑ i ∈ A l, if i ∈ G k then (1 : ℝ) else 0 := by
        have h : (A l).filter (fun i => i ∈ G k) = A l ∩ G k := by ext; simp
        rw [← Finset.sum_filter, h]
        simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        dsimp only [z]
        apply le_add_of_nonneg_left
        split <;> positivity [hw (p k), hw i]
  have pair (k l) : 2 ≤ T k l + T l k := by
    by_cases h : G k = G l
    · calc
        (2 : ℝ) ≤ ((w (p k))^2 + (w (p l))^2) / (w (p k) * w (p l)) :=
          (le_div_iff₀ (mul_pos (hw _) (hw _))).2 (by
            nlinarith only [sq_nonneg (w (p k) - w (p l))])
        _ = w (p k) / w (p l) + w (p l) / w (p k) := by
          field_simp [(hw (p k)).ne', (hw (p l)).ne'] <;> ring
        _ ≤ _ := add_le_add (direct k l h) (direct l k h.symm)
    · have h' : (2 : ℝ) ≤ ((A l ∩ G k).card : ℝ) + ((A k ∩ G l).card : ℝ) := by
        exact_mod_cast separate k l h
      exact h'.trans (add_le_add (guard k l) (guard l k))
  have row (k) : (∑ l, a l * T k l) ≤ t := by
    calc
      _ = ∑ l, ∑ i : I, (if i ∈ A l then a l else 0) * z k i := by
        apply Finset.sum_congr rfl
        intro l _
        dsimp only [T]
        rw [← indicator_sum (A l) (z k), Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i ∈ A l <;> simp [h]
      _ = ∑ i : I, ∑ l, (if i ∈ A l then a l else 0) * z k i := Finset.sum_comm
      _ = ∑ i : I, (∑ l ∈ Finset.univ.filter (fun l => i ∈ A l), a l) * z k i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_filter, Finset.sum_mul]
      _ ≤ ∑ i, (w i)^2 * z k i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (load i) (hz k i)
      _ ≤ t := energy k
  let M := ∑ k, a k
  let U := ∑ k, ∑ l, a k * (a l * T k l)
  have upper : U ≤ M * t := by
    dsimp only [U, M]
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ => by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (row k) (ha k)
  have low : (∑ k, ∑ l, a k * (a l * 2)) ≤
      ∑ k, ∑ l, (a k * (a l * T k l) + a l * (a k * T l k)) := by
    apply Finset.sum_le_sum
    intro k _
    apply Finset.sum_le_sum
    intro l _
    calc
      _ = (a k * a l) * 2 := by ring
      _ ≤ (a k * a l) * (T k l + T l k) :=
        mul_le_mul_of_nonneg_left (pair k l) (mul_nonneg (ha k) (ha l))
      _ = _ := by ring
  have swap : (∑ k, ∑ l, a l * (a k * T l k)) = U := Finset.sum_comm
  have lhs : (∑ k, ∑ l, a k * (a l * 2)) = M * (M * 2) := by
    simp only [M, ← Finset.mul_sum, ← Finset.sum_mul]
  simp only [Finset.sum_add_distrib] at low
  rw [lhs, swap] at low
  change M * (M * 2) ≤ U + U at low
  change M ≤ t
  by_contra! bad
  nlinarith only [low, upper, mul_pos (ht.trans_lt bad) (sub_pos.mpr bad)]

/-- The square bound for arbitrary positive coordinate prices and arbitrary
positive side ratio, provided accepting upward edges preserve the forbidden
additions. At unit prices and extreme side ratio this stability is precisely
the property obtained from the saturated rejecting stars. -/
theorem fractional_square {I K : Type} [Fintype I] [DecidableEq I] [Fintype K]
    (f : Finset I → Bool) (root : f ∅ = false)
    (w : I → ℝ) (hw : ∀ i, 0 < w i) (s q : ℝ) (hs : 0 ≤ s) (hq : 0 < q)
    (cap₀ : ∀ X, f X = false →
      (∑ i ∈ up f X, w i) + q * (∑ i ∈ down f X, w i) ≤ s)
    (cap₁ : ∀ X, f X = true →
      (∑ i ∈ up f X, w i) + q * (∑ i ∈ down f X, w i) ≤ s * q)
    (stable : ∀ X i, i ∉ X → f X = true → f (insert i X) = true →
      up f (insert i X) = up f X)
    (B : K → Finset I) (hit : ∀ k, f (B k) = true)
    (a : K → ℝ) (ha : ∀ k, 0 ≤ a k)
    (load : ∀ i, (∑ k ∈ Finset.univ.filter (fun k => i ∈ B k), a k) ≤ (w i)^2) :
    (∑ k, a k) ≤ s^2 := by
  classical
  have cone (A D : Finset I) (hA : f A = true) (hd : Disjoint D (up f A)) :
      f (D ∪ A) = true ∧ up f (D ∪ A) = up f A := by
    induction D using Finset.induction_on with
    | empty => simp [hA]
    | @insert i D hi ih =>
      obtain ⟨hc, hg⟩ := ih (hd.mono_left (Finset.subset_insert i D))
      have e : insert i D ∪ A = insert i (D ∪ A) := by ext; simp
      rw [e]
      by_cases m : i ∈ D ∪ A
      · simpa only [Finset.insert_eq_of_mem m] using And.intro hc hg
      · have ht : f (insert i (D ∪ A)) = true := by
          by_contra hn
          have hm : i ∈ up f (D ∪ A) := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, m, by simpa only [hc] using hn⟩
          exact Finset.disjoint_left.mp hd (Finset.mem_insert_self _ _) (hg ▸ hm)
        exact ⟨ht, (stable _ i m hc ht).trans hg⟩
  have extend (A T : Finset I) (hA : f A = true) (sub : A ⊆ T)
      (hd : Disjoint T (up f A)) : f T = true ∧ up f T = up f A := by
    simpa only [Finset.union_eq_left.mpr sub] using cone A T hA hd
  have unhit (A T : Finset I) (hA : f A = true) (sub : A ⊆ T) (ht : f T = true)
      (size : (T ∩ up f A).card ≤ 1) : Disjoint T (up f A) := by
    apply Finset.disjoint_left.mpr
    intro i hi hg
    have eq : ({i} : Finset I) = T ∩ up f A := Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hi, hg⟩))
      (by simpa using size)
    have sub' : A ⊆ T.erase i := by
      intro j hj
      refine Finset.mem_erase.mpr ⟨?_, sub hj⟩
      rintro rfl
      exact (Finset.mem_filter.mp hg).2.1 hj
    have dis : Disjoint (T.erase i) (up f A) := by
      apply Finset.disjoint_left.mpr
      intro j hj gj
      have m := Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hj).2, gj⟩
      rw [← eq] at m
      exact (Finset.mem_erase.mp hj).1 (Finset.mem_singleton.mp m)
    obtain ⟨ht', hg'⟩ := extend A _ hA sub' dis
    have mi : i ∈ up f (T.erase i) := by rwa [hg']
    exact (Finset.mem_filter.mp mi).2.2 (by rw [Finset.insert_erase hi, ht, ht'])
  have minimal (k : K) : ∃ A ⊆ B k, f A = true ∧ ∀ i ∈ A, i ∈ down f A := by
    let S := (B k).powerset.filter fun X => f X = true
    have mem : B k ∈ S := by simp [S, hit k]
    obtain ⟨A, hA, least⟩ := Finset.exists_min_image S Finset.card ⟨_, mem⟩
    have prop : A ⊆ B k ∧ f A = true := by simpa [S] using hA
    refine ⟨A, prop.1, prop.2, ?_⟩
    intro i hi
    apply Finset.mem_filter.mpr
    refine ⟨hi, ?_⟩
    intro he
    have m : A.erase i ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans prop.1), he.trans prop.2⟩
    have l := least (A.erase i) m
    have pos := Finset.card_pos.mpr ⟨i, hi⟩
    rw [Finset.card_erase_of_mem hi] at l
    omega
  choose A sub alive del using minimal
  let G (k : K) := up f (A k)
  have cut (g : Finset I) : ∃ H : Finset I, (∑ i ∈ H, w i) ≤ s ∧
      ∀ k, G k = g → (A k ∩ H).Nonempty := by
    let F : Finset I := Finset.univ \ g
    let S := F.powerset.filter fun X => f X = false
    have m₀ : ∅ ∈ S := by simp [S, root]
    obtain ⟨D, hd, maximal⟩ := Finset.exists_max_image S Finset.card ⟨∅, m₀⟩
    have prop : D ⊆ F ∧ f D = false := by simpa [S] using hd
    have incl : F \ D ⊆ up f D := by
      intro i hi
      obtain ⟨hF, hD⟩ := Finset.mem_sdiff.mp hi
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, hD, ?_⟩
      intro eq
      have ins : insert i D ⊆ F := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hF
        · exact prop.1 hj
      have lim := maximal (insert i D)
        (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ins, eq.trans prop.2⟩)
      simp [hD] at lim
    refine ⟨F \ D, ?_, ?_⟩
    · have le₁ : (∑ i ∈ F \ D, w i) ≤ ∑ i ∈ up f D, w i :=
        Finset.sum_le_sum_of_subset_of_nonneg incl fun i _ _ => (hw i).le
      have nn := mul_nonneg hq.le (Finset.sum_nonneg
        (s := down f D) (fun i _ => (hw i).le))
      linarith only [le₁, nn, cap₀ D prop.2]
    · intro k hk
      by_contra hn
      have ins : A k ⊆ D := by
        intro i hi
        by_contra hD
        have ng : i ∉ g := by
          rw [← hk]
          exact fun m => (Finset.mem_filter.mp m).2.1 hi
        exact hn ⟨i, Finset.mem_inter.mpr ⟨hi, Finset.mem_sdiff.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ng⟩, hD⟩⟩⟩
      have dis : Disjoint D (G k) := Finset.disjoint_left.mpr fun i hi hg =>
        (Finset.mem_sdiff.mp (prop.1 hi)).2 (hk ▸ hg)
      have clash := (extend _ _ (alive k) ins dis).1
      simp [prop.2] at clash
  choose H hH hM using cut
  apply class_cut_bound A G H w hw a ha s (s^2) (sq_nonneg _)
  · intro i
    apply le_trans _ (load i)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub k (Finset.mem_filter.mp h).2⟩
    · exact fun k _ _ => ha k
  · exact fun k => hM _ k rfl
  · exact fun k => hH _
  · intro k i hi
    have cheap (j) (hj : j ∈ G k) : w j ≤ s / q := by
      obtain ⟨nj, diff⟩ := (Finset.mem_filter.mp hj).2
      have hy : f (insert j (A k)) = false := by simpa [alive k] using diff
      have m : j ∈ down f (insert j (A k)) := by simp [down, nj, alive k, hy]
      have one := Finset.single_le_sum (fun j _ => (hw j).le) m
      have nn := Finset.sum_nonneg (s := up f (insert j (A k))) (fun j _ => (hw j).le)
      apply (le_div_iff₀ hq).2
      linarith only [mul_le_mul_of_nonneg_left one hq.le, nn, cap₀ _ hy]
    have E : (∑ j ∈ G k, (w j)^2) ≤ (s/q) * ∑ j ∈ G k, w j := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj => by
        simpa only [pow_two] using mul_le_mul_of_nonneg_right (cheap j hj) (hw j).le
    have one := Finset.single_le_sum (fun j _ => (hw j).le) (del k i hi)
    have lim := cap₁ _ (alive k)
    change (∑ j ∈ G k, w j) + q * (∑ j ∈ down f (A k), w j) ≤ s*q at lim
    have raw : (∑ j ∈ G k, w j) ≤ q * (s-w i) := by
      linarith only [lim, mul_le_mul_of_nonneg_left one hq.le]
    calc
      _ ≤ s * w i + (s/q) * (q * (s-w i)) :=
        add_le_add_left (E.trans (mul_le_mul_of_nonneg_left raw (div_nonneg hs hq.le))) _
      _ = s^2 := by field_simp [hq.ne'] <;> ring
  · intro k l ne
    by_contra! small
    let T := A k ∪ A l
    have sk : A k ⊆ T := Finset.subset_union_left
    have sl : A l ⊆ T := Finset.subset_union_right
    have inter (U V : Finset I) : (U ∪ V) ∩ up f U = V ∩ up f U := by
      ext i
      simp only [up, Finset.mem_inter, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]
      tauto
    have ek : T ∩ G k = A l ∩ G k := inter _ _
    have el : T ∩ G l = A k ∩ G l := by
      dsimp only [T]
      rw [Finset.union_comm]
      exact inter _ _
    have sum : (T ∩ G k).card + (T ∩ G l).card ≤ 1 := by rw [ek, el]; omega
    have zeroDis (U V : Finset I) (h : (U ∩ V).card = 0) : Disjoint U V :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h)
    have ht : f T = true := by
      by_cases z : (T ∩ G k).card = 0
      · exact (extend _ T (alive k) sk (zeroDis T (G k) z)).1
      · exact (extend _ T (alive l) sl (zeroDis T (G l) (by omega))).1
    have bk : (T ∩ G k).card ≤ 1 := by omega
    have bl : (T ∩ G l).card ≤ 1 := by omega
    have dk := unhit _ T (alive k) sk ht bk
    have dl := unhit _ T (alive l) sl ht bl
    exact ne ((extend _ T (alive k) sk dk).2.symm.trans (extend _ T (alive l) sl dl).2)

end PricedStable



end Problem

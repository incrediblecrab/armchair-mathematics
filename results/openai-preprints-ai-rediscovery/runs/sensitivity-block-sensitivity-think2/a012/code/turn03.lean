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

namespace AntipodalSheets

private theorem incidence_sum {X J : Type} [Fintype X] [DecidableEq X]
    (S : J → Finset X) (K : Finset J) :
    (∑ x : X, (K.filter fun i => x ∈ S i).card) = ∑ i ∈ K, (S i).card := by
  classical
  calc
    _ = ∑ x : X, ∑ i ∈ K, (if x ∈ S i then 1 else 0 : ℕ) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.sum_filter] <;> simp
    _ = ∑ i ∈ K, ∑ x : X, (if x ∈ S i then 1 else 0 : ℕ) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      have e : Finset.univ.filter (fun x : X => x ∈ S i) = S i := by
        ext x
        simp
      rw [← Finset.sum_filter, e] <;> simp

set_option maxHeartbeats 2000000 in
theorem no_ten_sheets {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    (nbr : X → Finset X) (opp : X → X) (invol : Function.Involutive opp)
    (connected : ∀ U : Finset X, U.Nonempty →
      (∀ x ∈ U, nbr x ⊆ U) → U = Finset.univ)
    (S : Fin 10 → Finset X) (T : X → Fin 10 → Finset (Fin 10))
    (L : Finset (Fin 10))
    (hsym : ∀ x i j, j ∈ T x i ↔ i ∈ T x j)
    (root : ∀ x : X, (Finset.univ.filter fun i => x ∈ S i).card ≤ 3)
    (onCap : ∀ i x, x ∈ S i →
      (nbr x \ S i).card + ((Finset.univ.erase i) \ T x i).card ≤ 2)
    (offCap : ∀ i x, x ∉ S i →
      (nbr x ∩ S i).card + (T x i).card ≤ 3)
    (light : ∀ i ∈ L, 4 * (S i).card = Fintype.card X ∧
      (∀ x ∈ S i, 2 ≤ (nbr x \ S i).card) ∧
      (∀ x, x ∉ S i → opp x ∉ S i → (nbr x ∩ S i).Nonempty))
    (heavy : ∀ i ∉ L, 3 * Fintype.card X ≤ 8 * (S i).card) : False := by
  classical
  let A (x : X) := Finset.univ.filter fun i => x ∈ S i
  let G (x : X) := L.filter fun i => x ∈ S i
  let H (x : X) := (Lᶜ).filter fun i => x ∈ S i
  let miss (x : X) (j : Fin 10) := (Finset.univ.erase j) \ T x j
  have partition_card (x : X) : (G x).card + (H x).card = (A x).card := by
    have hd : Disjoint (G x) (H x) := by
      refine Finset.disjoint_left.mpr ?_
      intro i hg hh
      have hc : i ∈ Lᶜ := (Finset.mem_filter.mp hh).1
      exact (Finset.mem_compl.mp hc) (Finset.mem_filter.mp hg).1
    have hu : G x ∪ H x = A x := by
      ext i
      by_cases h : i ∈ L <;> simp [G, H, A, h]
    rw [← Finset.card_union_of_disjoint hd, hu]
  have ten : L.card + (Lᶜ).card = 10 := by
    have hd : Disjoint L Lᶜ := Finset.disjoint_left.mpr fun _ h k =>
      (Finset.mem_compl.mp k) h
    have hu : L ∪ Lᶜ = Finset.univ := by
      ext i
      by_cases h : i ∈ L <;> simp [h]
    rw [← Finset.card_union_of_disjoint hd, hu] <;> decide
  have saturated_cut (x : X) (sat : (A x).card = 3) :
      L.card + (G x).card + (∑ j ∈ H x, (nbr x \ S j).card) ≤
        6 + (G (opp x)).card := by
    have cover : L ⊆ (G x ∪ G (opp x)) ∪ (H x).biUnion (miss x) := by
      intro i hi
      by_cases hx : x ∈ S i
      · exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr
          (.inl (Finset.mem_filter.mpr ⟨hi, hx⟩))))
      by_cases ho : opp x ∈ S i
      · exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr
          (.inr (Finset.mem_filter.mpr ⟨hi, ho⟩))))
      have hn := Finset.card_pos.mpr ((light i hi).2.2 x hx ho)
      have cap := offCap i x hx
      have few : (T x i).card < (A x).card := by omega
      have find : ∃ j ∈ A x, j ∉ T x i := by
        by_contra! h
        exact (not_le_of_gt few) (Finset.card_le_card (show A x ⊆ T x i from h))
      obtain ⟨j, hj, hjm⟩ := find
      have hjS : x ∈ S j := (Finset.mem_filter.mp hj).2
      have ne : i ≠ j := by
        rintro rfl
        exact hx hjS
      have hm : i ∈ miss x j := Finset.mem_sdiff.mpr
        ⟨Finset.mem_erase.mpr ⟨ne, Finset.mem_univ _⟩, fun h => hjm ((hsym x i j).mpr h)⟩
      have hjL : j ∉ L := by
        intro h
        have h₁ := (light j h).2.1 x hjS
        have h₂ : (nbr x \ S j).card + (miss x j).card ≤ 2 := onCap j x hjS
        have h₃ := Finset.card_pos.mpr (show (miss x j).Nonempty from ⟨i, hm⟩)
        omega
      have hjH : j ∈ H x := Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hjL, hjS⟩
      exact Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr ⟨j, hjH, hm⟩))
    have cover_count : L.card ≤ (G x).card + (G (opp x)).card +
        ∑ j ∈ H x, (miss x j).card := calc
      _ ≤ ((G x ∪ G (opp x)) ∪ (H x).biUnion (miss x)).card := Finset.card_le_card cover
      _ ≤ (G x ∪ G (opp x)).card + ((H x).biUnion (miss x)).card :=
        Finset.card_union_le _ _
      _ ≤ _ := add_le_add (Finset.card_union_le _ _) Finset.card_biUnion_le
    have spare : (∑ j ∈ H x, (nbr x \ S j).card) + (∑ j ∈ H x, (miss x j).card) ≤
        (H x).card * 2 := by
      rw [← Finset.sum_add_distrib]
      calc
        _ ≤ ∑ _j ∈ H x, 2 := Finset.sum_le_sum fun j hj =>
          onCap j x (Finset.mem_filter.mp hj).2
        _ = _ := by simp
    have p := partition_card x
    omega
  let N := Fintype.card X
  let U := ∑ x : X, (A x).card
  let V := ∑ x : X, (G x).card
  let W := ∑ x : X, (H x).card
  have pos : 0 < N := Fintype.card_pos
  have total : V + W = U := by
    change (∑ x : X, (G x).card) + (∑ x : X, (H x).card) = ∑ x : X, (A x).card
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => partition_card x
  have lm : 4 * V = L.card * N := by
    have e : V = ∑ i ∈ L, (S i).card := incidence_sum S L
    rw [e, Finset.mul_sum]
    calc
      _ = ∑ _i ∈ L, N := Finset.sum_congr rfl fun i hi => (light i hi).1
      _ = _ := by simp
  have hm : (Lᶜ).card * (3 * N) ≤ 8 * W := by
    have e : W = ∑ i ∈ Lᶜ, (S i).card := incidence_sum S Lᶜ
    rw [e, Finset.mul_sum]
    calc
      _ = ∑ _i ∈ Lᶜ, 3 * N := by simp
      _ ≤ _ := Finset.sum_le_sum fun i hi => heavy i (Finset.mem_compl.mp hi)
  have mass : 30 * N ≤ 8 * U + L.card * N := by
    have e : (L.card + (Lᶜ).card) * N = 10 * N := congrArg (fun z : ℕ => z * N) ten
    nlinarith only [e, total, lm, hm]
  have ceiling : U ≤ 3 * N := calc
    U ≤ ∑ _x : X, 3 := Finset.sum_le_sum fun x _ => root x
    _ = _ := by simp [N, Nat.mul_comm]
  by_cases low : L.card ≤ 6
  · have six : L.card = 6 := by
      by_contra ne
      have five : L.card ≤ 5 := by omega
      have b := Nat.mul_le_mul_right N five
      nlinarith only [b, pos, mass, ceiling]
    have allMass : U = 3 * N := by
      rw [six] at mass
      omega
    have sat (x : X) : (A x).card = 3 := by
      by_contra h
      have lt : (A x).card < 3 := lt_of_le_of_ne (root x) h
      have bad : U < ∑ _y : X, 3 := Finset.sum_lt_sum
        (fun y _ => (show (A y).card ≤ 3 from root y)) ⟨x, Finset.mem_univ _, lt⟩
      have e : (∑ _y : X, 3) = 3 * N := by simp [N, Nat.mul_comm]
      omega
    have zero (x : X) : (∑ j ∈ H x, (nbr x \ S j).card) = 0 := by
      have a := saturated_cut x (sat x)
      have b := saturated_cut (opp x) (sat (opp x))
      rw [invol x] at b
      omega
    have full (i : Fin 10) (hi : i ∉ L) : S i = Finset.univ := by
      apply connected
      · apply Finset.card_pos.mp
        have b : 3 * N ≤ 8 * (S i).card := heavy i hi
        omega
      · intro x hx y hy
        by_contra out
        have p := Finset.card_pos.mpr
          (show (nbr x \ S i).Nonempty from ⟨y, Finset.mem_sdiff.mpr ⟨hy, out⟩⟩)
        have mem : i ∈ H x := Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hi, hx⟩
        have b := Finset.single_le_sum (fun j _ => Nat.zero_le ((nbr x \ S j).card)) mem
        have z := zero x
        omega
    let x := Classical.choice (inferInstance : Nonempty X)
    have sub : Lᶜ ⊆ A x := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [full i (Finset.mem_compl.mp hi)]⟩
    have b := Finset.card_le_card sub
    have r := sat x
    omega
  · have seven : 7 ≤ L.card := by omega
    have lc (x : X) : (G x).card ≤ 2 := by
      by_contra! bad
      have p := partition_card x
      have r : (A x).card ≤ 3 := root x
      have e : (A x).card = 3 := by omega
      have cut := saturated_cut x e
      have p' := partition_card (opp x)
      have r' : (A (opp x)).card ≤ 3 := root _
      omega
    have point (x : X) : (A x).card + (G x).card ≤ 4 := by
      by_cases e : (A x).card = 3
      · have cut := saturated_cut x e
        have b := lc (opp x)
        omega
      · have a : (A x).card ≤ 3 := root x
        have b := lc x
        omega
    have bound : U + V ≤ 4 * N := calc
      U + V = ∑ x : X, ((A x).card + (G x).card) := by
        simp only [U, V, Finset.sum_add_distrib]
      _ ≤ ∑ _x : X, 4 := Finset.sum_le_sum fun x _ => point x
      _ = _ := by simp [N, Nat.mul_comm]
    have b := Nat.mul_le_mul_right N seven
    nlinarith only [b, pos, mass, lm, bound]

end AntipodalSheets

namespace SheetGap

def V : ℕ → Type
  | 0 => Unit
  | n+1 => Bool × V n

noncomputable def tick (p : Prop) : ℕ := if p then 1 else 0

private theorem tick_yes {p : Prop} (hp : p) : tick p = 1 := by simp [tick, hp]

noncomputable def volume : (n : ℕ) → (V n → Prop) → ℕ
  | 0, P => if P () then 1 else 0
  | n+1, P => volume n (fun z => P (false,z)) + volume n (fun z => P (true,z))

noncomputable def hits : (n : ℕ) → V n → (V n → Prop) → ℕ
  | 0, _, _ => 0
  | n+1, x, P => tick (P (!x.1,x.2)) + hits n x.2 (fun z => P (x.1,z))

inductive Box : (n k : ℕ) → (V n → Prop) → Prop
  | base : Box 0 0 (fun _ => True)
  | free {n k : ℕ} {P : V n → Prop} (h : Box n k P) :
      Box (n+1) k (fun x => P x.2)
  | pin {n k : ℕ} {P : V n → Prop} (b : Bool) (h : Box n k P) :
      Box (n+1) (k+1) (fun x => x.1 = b ∧ P x.2)

private theorem hits_none (n : ℕ) (x : V n) : hits n x (fun _ => False) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [hits, tick, ih]

private theorem volume_none (n : ℕ) : volume n (fun _ => False) = 0 := by
  induction n with
  | zero => simp [volume]
  | succ n ih => simp [volume, ih]

theorem box_edges {n k : ℕ} {P : V n → Prop} (box : Box n k P) :
    ∀ x, (P x → hits n x (fun y => ¬ P y) = k) ∧ (¬ P x → hits n x P ≤ 1) := by
  induction box with
  | base => simp [hits]
  | @free n k P h ih =>
    rintro ⟨b,z⟩
    obtain ⟨a,c⟩ := ih z
    constructor
    · intro hz
      change P z at hz
      simpa [hits, tick, hz] using a hz
    · intro hz
      change ¬ P z at hz
      simpa [hits, tick, hz] using c hz
  | @pin n k P b h ih =>
    rintro ⟨t,z⟩
    by_cases e : t = b
    · subst t
      have nb : (!b) ≠ b := by cases b <;> decide
      constructor
      · intro hx
        have hp : P z := hx.2
        simp [hits, tick, nb, (ih z).1 hp, Nat.add_comm]
      · intro hx
        have hp : ¬ P z := fun q => hx ⟨rfl,q⟩
        simpa [hits, tick, nb] using (ih z).2 hp
    · constructor
      · exact fun hz => (e hz.1).elim
      · intro _
        change tick ((!t) = b ∧ P z) + hits n z (fun y => t = b ∧ P y) ≤ 1
        simp only [e, false_and, hits_none, Nat.add_zero]
        unfold tick
        split <;> decide

private theorem volume_diff (n : ℕ) (P Q : V n → Prop) (sub : ∀ x, P x → Q x) :
    volume n Q = volume n P + volume n (fun y => Q y ∧ ¬ P y) := by
  induction n with
  | zero =>
    have h := sub ()
    by_cases a : P () <;> by_cases b : Q () <;> simp_all [volume]
  | succ n ih =>
    have a := ih (fun z => P (false,z)) (fun z => Q (false,z)) (fun z => sub (false,z))
    have b := ih (fun z => P (true,z)) (fun z => Q (true,z)) (fun z => sub (true,z))
    simp only [volume]
    omega

private theorem hits_diff (n : ℕ) (x : V n) (P Q : V n → Prop) :
    hits n x (fun y => ¬ (Q y ∧ ¬ P y)) ≤ hits n x (fun y => ¬ Q y) + hits n x P := by
  induction n with
  | zero => simp [hits]
  | succ n ih =>
    rcases x with ⟨b,z⟩
    have a := ih z (fun y => P (b,y)) (fun y => Q (b,y))
    have t : tick (¬ (Q (!b,z) ∧ ¬ P (!b,z))) ≤
        tick (¬ Q (!b,z)) + tick (P (!b,z)) := by
      by_cases h : Q (!b,z) <;> by_cases g : P (!b,z) <;> simp [tick,h,g]
    simp only [hits]
    omega

private theorem other_bit {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

set_option maxHeartbeats 2000000 in
theorem density_gap (n k : ℕ) (P : V n → Prop) (live : ∃ x, P x)
    (cost : ∀ x, P x → hits n x (fun y => ¬ P y) ≤ k) :
    (2^k * volume n P = 2^n ∧ Box n k P) ∨
      3 * 2^n ≤ 2 * (2^k * volume n P) := by
  classical
  induction n generalizing k with
  | zero =>
    have allP : ∀ y : V 0, P y := by
      obtain ⟨x,hx⟩ := live
      intro y
      have e : y = x := Subsingleton.elim (α := Unit) y x
      simpa [e] using hx
    have eqP : P = (fun _ => True) := funext fun y => propext (iff_true_intro (allP y))
    subst P
    cases k with
    | zero => exact Or.inl ⟨by simp [volume], Box.base⟩
    | succ k =>
      right
      have h : 0 < (2:ℕ)^k := by positivity
      simp only [volume, ite_true, Nat.mul_one, pow_zero, pow_succ]
      omega
  | succ n ih =>
    let S (c : Bool) (y : V n) := P (c,y)
    have cap (c : Bool) (y : V n) (hy : S c y) :
        tick (¬ S (!c) y) + hits n y (fun t => ¬ S c t) ≤ k := cost (c,y) hy
    have vol (c : Bool) :
        volume (n+1) P = volume n (S c) + volume n (S (!c)) := by
      cases c <;> simp [volume, S, Nat.add_comm]
    obtain ⟨⟨b,z⟩,hz⟩ := live
    change S b z at hz
    by_cases other : ∃ y, S (!b) y
    · have caps (c : Bool) (y : V n) (hy : S c y) :
          hits n y (fun t => ¬ S c t) ≤ k := by
        have h := cap c y hy
        omega
      have liftLight (c : Bool) (sz : 2^k * volume n (S c) = 2^n)
          (box : Box n k (S c)) :
          (2^k * volume (n+1) P = 2^(n+1) ∧ Box (n+1) k P) ∨
          3 * 2^(n+1) ≤ 2 * (2^k * volume (n+1) P) := by
        have sub (y : V n) (hy : S c y) : S (!c) y := by
          by_contra hf
          have a := cap c y hy
          rw [tick_yes hf, (box_edges box y).1 hy] at a
          omega
        by_cases rev : ∀ y, S (!c) y → S c y
        · have eqS : S (!c) = S c := funext fun y => propext ⟨rev y, sub y⟩
          have eqP : P = (fun x : V (n+1) => S c x.2) := by
            funext x
            rcases x with ⟨a,y⟩
            change S a y = S c y
            by_cases h : a = c
            · rw [h]
            · rw [other_bit h, eqS]
          left
          constructor
          · rw [vol c, eqS, Nat.mul_add, sz, pow_succ]
            omega
          · rw [eqP]
            exact Box.free box
        · push_neg at rev
          let E (y : V n) := S (!c) y ∧ ¬ S c y
          have non : ∃ y, E y := rev
          have bound (y : V n) (hy : E y) : hits n y (fun t => ¬ E t) ≤ k := by
            have a := cap (!c) y hy.1
            rw [Bool.not_not, tick_yes hy.2] at a
            have g := (box_edges box y).2 hy.2
            have d := hits_diff n y (S c) (S (!c))
            change hits n y (fun t => ¬ E t) ≤ _ at d
            omega
          have lb : 2^n ≤ 2^k * volume n E := by
            rcases ih k E non bound with h | h
            · exact h.1.ge
            · omega
          have sumE : volume n (S (!c)) = volume n (S c) + volume n E :=
            volume_diff n (S c) (S (!c)) sub
          right
          rw [vol c, sumE, pow_succ]
          simp only [Nat.mul_add, sz]
          omega
      rcases ih k (S b) ⟨z,hz⟩ (caps b) with h | h
      · exact liftLight b h.1 h.2
      rcases ih k (S (!b)) other (caps (!b)) with g | g
      · exact liftLight (!b) g.1 g.2
      · right
        rw [vol b, Nat.mul_add, pow_succ]
        omega
    · have empty (y : V n) : ¬ S (!b) y := fun h => other ⟨y,h⟩
      have eqEmpty : S (!b) = (fun _ => False) :=
        funext fun y => propext ⟨empty y, False.elim⟩
      have same : volume (n+1) P = volume n (S b) := by
        rw [vol b, eqEmpty, volume_none, Nat.add_zero]
      cases k with
      | zero =>
        have bad := cap b z hz
        rw [tick_yes (empty z)] at bad
        omega
      | succ k =>
        have small (y : V n) (hy : S b y) : hits n y (fun t => ¬ S b t) ≤ k := by
          have h := cap b y hy
          rw [tick_yes (empty y)] at h
          omega
        rcases ih k (S b) ⟨z,hz⟩ small with h | h
        · left
          constructor
          · rw [same]
            simp only [pow_succ]
            nlinarith only [h.1]
          · have eqP : P = (fun x : V (n+1) => x.1 = b ∧ S b x.2) := by
              funext x
              rcases x with ⟨a,y⟩
              apply propext
              change S a y ↔ a = b ∧ S b y
              by_cases e : a = b
              · simp [e]
              · exact iff_of_false (other_bit e ▸ empty y) (fun h => e h.1)
            rw [eqP]
            exact Box.pin b h.2
        · right
          rw [same]
          simp only [pow_succ]
          nlinarith only [h]

def anti : (n : ℕ) → V n → V n
  | 0, _ => ()
  | n+1, x => (!x.1, anti n x.2)

private theorem anti_twice (n : ℕ) (x : V n) : anti n (anti n x) = x := by
  induction n with
  | zero => cases x; rfl
  | succ n ih => rcases x with ⟨b,z⟩; simp [anti, ih]

private theorem box_shadow {n k : ℕ} {P : V n → Prop} (box : Box n k P) :
    ∀ x, (k = 0 → P x) ∧
      (k = 1 → (P x ∨ P (anti n x)) ∧ (¬P x → 0 < hits n x P)) ∧
      (k = 2 → ¬P x → ¬P (anti n x) → 0 < hits n x P) := by
  induction box with
  | base => simp
  | @free n k P h ih =>
    rintro ⟨b,z⟩
    obtain ⟨z0,z1,z2⟩ := ih z
    refine ⟨z0, fun e => ⟨(z1 e).1, fun hx => ?_⟩, fun e hx ho => ?_⟩
    · have p := (z1 e).2 hx
      change 0 < tick (P z) + hits n z P
      omega
    · have p := z2 e hx ho
      change 0 < tick (P z) + hits n z P
      omega
  | @pin n k P b h ih =>
    rintro ⟨t,z⟩
    obtain ⟨z0,z1,_⟩ := ih z
    refine ⟨fun e => by omega, ?_, ?_⟩
    · intro e
      have zero : k = 0 := by omega
      have p := z0 zero
      have q := (ih (anti n z)).1 zero
      constructor
      · by_cases te : t = b
        · exact Or.inl ⟨te,p⟩
        · have v : (!t) = b := by simpa using congrArg Bool.not (other_bit te)
          exact Or.inr ⟨v,q⟩
      · intro hx
        have ne : t ≠ b := fun he => hx ⟨he,p⟩
        have v : (!t) = b := by simpa using congrArg Bool.not (other_bit ne)
        change 0 < tick ((!t) = b ∧ P z) + _
        rw [tick_yes (And.intro v p)]
        omega
    · intro e hx ho
      have one : k = 1 := by omega
      by_cases te : t = b
      · subst t
        have hp : ¬ P z := fun a => hx ⟨rfl,a⟩
        have nb : (!b) ≠ b := by cases b <;> decide
        simpa [hits, tick, nb] using (z1 one).2 hp
      · have v : (!t) = b := by simpa using congrArg Bool.not (other_bit te)
        have q : ¬ P (anti n z) := fun a => ho ⟨v,a⟩
        have p : P z := (z1 one).1.resolve_right q
        change 0 < tick ((!t) = b ∧ P z) + _
        rw [tick_yes (And.intro v p)]
        omega

instance cubeFintype (n : ℕ) : Fintype (V n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih =>
    letI : Fintype (V n) := ih
    exact inferInstanceAs (Fintype (Bool × V n))

private theorem card_cube (n : ℕ) : Fintype.card (V n) = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Fintype.card (Bool × V n) = 2^(n+1)
    rw [Fintype.card_prod, Fintype.card_bool, ih, pow_succ, Nat.mul_comm]

private def half {n : ℕ} (b : Bool) : V n ↪ V (n+1) :=
  ⟨fun z => (b,z), fun _ _ e => congrArg Prod.snd e⟩

private theorem card_region (n : ℕ) (P : V n → Prop) :
    (Finset.univ.filter P).card = volume n P := by
  classical
  induction n with
  | zero =>
    by_cases h : P ()
    · have e : Finset.univ.filter P = {()} := by
        ext x
        cases x
        simp [h]
      rw [e]
      simp [volume, h]
    · have e : Finset.univ.filter P = ∅ := by
        ext x
        cases x
        simp [h]
      rw [e]
      simp [volume, h]
  | succ n ih =>
    let U (b : Bool) : Finset (V (n+1)) :=
      ((Finset.univ : Finset (V n)).filter fun z => P (b,z)).map (half b)
    have mem (b t : Bool) (z : V n) : (t,z) ∈ U b ↔ t = b ∧ P (b,z) := by
      simp only [U, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨u,hu,e⟩
        change (b,u) = (t,z) at e
        cases e
        exact ⟨rfl,hu⟩
      · rintro ⟨rfl,hz⟩
        exact ⟨z,hz,rfl⟩
    have union_eq : Finset.univ.filter P = U false ∪ U true := by
      ext ⟨b,z⟩
      cases b <;> simp [mem]
    have hd : Disjoint (U false) (U true) := by
      apply Finset.disjoint_left.mpr
      rintro ⟨b,z⟩ hf ht
      exact Bool.false_ne_true (((mem false b z).mp hf).1.symm.trans ((mem true b z).mp ht).1)
    rw [union_eq, Finset.card_union_of_disjoint hd]
    simp only [U, Finset.card_map, ih, volume]

noncomputable def nbrs : (n : ℕ) → V n → Finset (V n)
  | 0, _ => ∅
  | n+1, x => insert (!x.1,x.2) ((nbrs n x.2).map (half x.1))

private theorem card_half {n : ℕ} (b : Bool) (K : Finset (V n)) (P : V (n+1) → Prop) :
    (((K.map (half b)).filter P).card) = (K.filter fun z => P (b,z)).card := by
  classical
  have e : (K.map (half b)).filter P = (K.filter fun z => P (b,z)).map (half b) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨⟨z,hz,rfl⟩,hp⟩
      exact ⟨z,⟨hz,hp⟩,rfl⟩
    · rintro ⟨z,⟨hz,hp⟩,rfl⟩
      exact ⟨⟨z,hz,rfl⟩,hp⟩
  rw [e, Finset.card_map]

private theorem neighbors_filter (n : ℕ) (x : V n) (P : V n → Prop) :
    ((nbrs n x).filter P).card = hits n x P := by
  classical
  induction n with
  | zero => simp [nbrs, hits]
  | succ n ih =>
    rcases x with ⟨b,z⟩
    have nm : (!b,z) ∉ (nbrs n z).map (half b) := by
      intro h
      obtain ⟨u,_,e⟩ := Finset.mem_map.mp h
      have bad : b = !b := congrArg Prod.fst e
      cases b <;> contradiction
    have nf : (!b,z) ∉ ((nbrs n z).map (half b)).filter P :=
      fun h => nm (Finset.mem_filter.mp h).1
    by_cases hp : P (!b,z) <;>
      simp [nbrs, Finset.filter_insert, hp, nf, nm, card_half, ih, hits, tick, Nat.add_comm]

private theorem cube_connected (n : ℕ) (U : Finset (V n)) (live : U.Nonempty)
    (closed : ∀ x ∈ U, nbrs n x ⊆ U) : U = Finset.univ := by
  classical
  have cost (x : V n) (hx : x ∈ U) : hits n x (fun y => y ∉ U) ≤ 0 := by
    rw [← neighbors_filter]
    have e : (nbrs n x).filter (fun y => y ∉ U) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨hn,hout⟩ := Finset.mem_filter.mp hy
      exact hout (closed x hx hn)
    simp [e]
  rcases density_gap n 0 (fun x => x ∈ U) live cost with h | h
  · exact Finset.eq_univ_iff_forall.mpr fun x => (box_shadow h.2 x).1 rfl
  · have ub : volume n (fun x => x ∈ U) ≤ 2^n := by
      rw [← card_region, ← card_cube]
      exact Finset.card_le_univ _
    have p : 0 < (2:ℕ)^n := by positivity
    simp only [pow_zero, one_mul] at h
    omega

set_option maxHeartbeats 2000000 in
theorem no_ten_live_cube_sheets (n : ℕ) (S : Fin 10 → V n → Prop)
    (T : V n → Fin 10 → Finset (Fin 10))
    (live : ∀ i, ∃ x, S i x)
    (sym : ∀ x i j, j ∈ T x i ↔ i ∈ T x j)
    (root : ∀ x, (Finset.univ.filter fun i => S i x).card ≤ 3)
    (onCap : ∀ i x, S i x →
      hits n x (fun y => ¬ S i y) + ((Finset.univ.erase i) \ T x i).card ≤ 2)
    (offCap : ∀ i x, ¬ S i x →
      hits n x (S i) + (T x i).card ≤ 3) : False := by
  classical
  letI : Nonempty (V n) := ⟨Classical.choose (live 0)⟩
  let R (i : Fin 10) := Finset.univ.filter (S i)
  let L := Finset.univ.filter fun i => 4 * volume n (S i) = 2^n ∧ Box n 2 (S i)
  have mem (i : Fin 10) (x : V n) : x ∈ R i ↔ S i x := by simp [R]
  have diff (i : Fin 10) (x : V n) :
      (nbrs n x \ R i).card = hits n x (fun y => ¬ S i y) := by
    have e : nbrs n x \ R i = (nbrs n x).filter (fun y => ¬ S i y) := by
      ext y
      simp [R]
    rw [e, neighbors_filter]
  have inter (i : Fin 10) (x : V n) :
      (nbrs n x ∩ R i).card = hits n x (S i) := by
    have e : nbrs n x ∩ R i = (nbrs n x).filter (S i) := by
      ext y
      simp [R]
    rw [e, neighbors_filter]
  apply AntipodalSheets.no_ten_sheets (nbrs n) (anti n) (anti_twice n)
    (cube_connected n) R T L sym
  · intro x
    simpa only [mem] using root x
  · intro i x hx
    rw [diff]
    exact onCap i x ((mem i x).mp hx)
  · intro i x hx
    rw [inter]
    exact offCap i x (fun h => hx ((mem i x).mpr h))
  · intro i hi
    have h : 4 * volume n (S i) = 2^n ∧ Box n 2 (S i) := (Finset.mem_filter.mp hi).2
    refine ⟨?_, ?_, ?_⟩
    · simpa only [R, card_region, card_cube] using h.1
    · intro x hx
      rw [diff, (box_edges h.2 x).1 ((mem i x).mp hx)]
    · intro x hx ho
      apply Finset.card_pos.mp
      rw [inter]
      exact (box_shadow h.2 x).2.2 rfl
        (fun p => hx ((mem i x).mpr p)) (fun p => ho ((mem i _).mpr p))
  · intro i hi
    have cap (x : V n) (hx : S i x) : hits n x (fun y => ¬ S i y) ≤ 2 := by
      have a := onCap i x hx
      omega
    rcases density_gap n 2 (S i) (live i) cap with h | h
    · exact (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)).elim
    · change 3 * 2^n ≤ 2 * (4 * volume n (S i)) at h
      simp only [R, card_region, card_cube]
      omega

def toggle (B : Finset (Fin 10)) (j : Fin 10) : Finset (Fin 10) :=
  if j ∈ B then B.erase j else insert j B

set_option maxHeartbeats 2000000 in
/-- A rejecting face with ten exterior directions can be extended in at least
one of them if every sensitive star has size at most three. -/
theorem extend_rejecting_face (n : ℕ) (f : V n → Finset (Fin 10) → Bool)
    (base : ∀ x, f x ∅ = false)
    (cap : ∀ x B, hits n x (fun y => f y B ≠ f x B) +
      (Finset.univ.filter fun j => f x (toggle B j) ≠ f x B).card ≤ 3) :
    ∃ i : Fin 10, ∀ x, f x {i} = false := by
  classical
  by_contra! bad
  let S (i : Fin 10) (x : V n) := f x {i} = true
  let T (x : V n) (i : Fin 10) :=
    (Finset.univ.erase i).filter fun j => f x {i,j} = true
  apply no_ten_live_cube_sheets n S T
  · intro i
    obtain ⟨x,hx⟩ := bad i
    exact ⟨x, by cases h : f x {i} <;> simp_all [S]⟩
  · intro x i j
    simp only [T, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    rw [Finset.pair_comm i j, ne_comm]
  · intro x
    have c := cap x ∅
    have e : (Finset.univ.filter fun j => f x (toggle ∅ j) ≠ f x ∅) =
        Finset.univ.filter (fun j => S j x) := by
      ext j
      simp [S, toggle, base]
    rw [e] at c
    omega
  · intro i x hx
    change f x {i} = true at hx
    have c := cap x {i}
    let M := (Finset.univ.erase i) \ T x i
    have eqM : (Finset.univ.filter fun j => f x (toggle {i} j) ≠ f x {i}) =
        insert i M := by
      ext j
      by_cases e : j = i
      · subst j
        simp [toggle, hx, base]
      · simp [M, T, toggle, e, Ne.symm e, hx, Finset.pair_comm j i]
    have absent : i ∉ M := by simp [M]
    rw [eqM, Finset.card_insert_of_notMem absent, hx] at c
    change hits n x (fun y => ¬ f y {i} = true) + M.card ≤ 2
    omega
  · intro i x hx
    have hf : f x {i} = false := by
      cases e : f x {i} <;> simp_all [S]
    have c := cap x {i}
    have eqT : (Finset.univ.filter fun j => f x (toggle {i} j) ≠ f x {i}) = T x i := by
      ext j
      by_cases e : j = i
      · subst j
        simp [T, toggle, base, hf]
      · simp [T, toggle, e, Ne.symm e, hf, Finset.pair_comm j i]
    rw [eqT, hf] at c
    have ep : (fun y => f y {i} ≠ false) = S i := by
      funext y
      simp [S]
    rwa [ep] at c

end SheetGap



end Problem

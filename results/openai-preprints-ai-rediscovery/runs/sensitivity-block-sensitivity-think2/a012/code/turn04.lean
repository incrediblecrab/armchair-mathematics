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

namespace SheetGap

abbrev V : ℕ → Type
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
  | succ n ih =>
    rcases x with ⟨b,z⟩
    change (!(!b), anti n (anti n z)) = (b,z)
    rw [Bool.not_not, ih z]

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

private def agg : (n : ℕ) → (V n → ℕ) → ℕ
  | 0, f => f ()
  | n+1, f => agg n (fun z => f (false,z)) + agg n (fun z => f (true,z))

private theorem agg_const (n c : ℕ) : agg n (fun _ => c) = c * 2^n := by
  induction n with
  | zero => simp [agg]
  | succ n ih => rw [agg, ih, pow_succ, ← Nat.mul_assoc]; omega

private theorem agg_add (n : ℕ) (f g : V n → ℕ) :
    agg n (fun x => f x + g x) = agg n f + agg n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have a := ih (fun z => f (false,z)) (fun z => g (false,z))
    have b := ih (fun z => f (true,z)) (fun z => g (true,z))
    simp only [agg]
    omega

private theorem agg_le (n : ℕ) (f g : V n → ℕ) (h : ∀ z, f z ≤ g z) :
    agg n f ≤ agg n g := by
  induction n with
  | zero => exact h ()
  | succ n ih =>
    exact add_le_add (ih _ _ (fun z => h (false,z))) (ih _ _ (fun z => h (true,z)))

private theorem agg_lt (n : ℕ) (f g : V n → ℕ) (h : ∀ z, f z ≤ g z)
    (lt : ∃ z, f z < g z) : agg n f < agg n g := by
  induction n with
  | zero => obtain ⟨⟨⟩,hz⟩ := lt; exact hz
  | succ n ih =>
    obtain ⟨⟨b,z⟩,hz⟩ := lt
    cases b with
    | false =>
      exact add_lt_add_of_lt_of_le (ih _ _ (fun y => h (false,y)) ⟨z,hz⟩)
        (agg_le n _ _ (fun y => h (true,y)))
    | true =>
      exact add_lt_add_of_le_of_lt (agg_le n _ _ (fun y => h (false,y)))
        (ih _ _ (fun y => h (true,y)) ⟨z,hz⟩)

private theorem volume_le (n : ℕ) (P : V n → Prop) : volume n P ≤ 2^n := by
  induction n with
  | zero => by_cases hp : P () <;> simp [volume,hp]
  | succ n ih =>
    have a := ih (fun z => P (false,z))
    have b := ih (fun z => P (true,z))
    rw [volume, pow_succ]
    omega

noncomputable def pick {I : Type} (D : Finset I) (P : I → Prop) : Finset I := D.filter P

private theorem incidence (n : ℕ) (S : Fin 10 → V n → Prop) (K : Finset (Fin 10)) :
    agg n (fun x => (pick K (fun i => S i x)).card) = ∑ i ∈ K, volume n (S i) := by
  classical
  induction n with
  | zero =>
    change (K.filter (fun i => S i ())).card = ∑ i ∈ K, (if S i () then 1 else 0 : ℕ)
    rw [← Finset.sum_filter] <;> simp
  | succ n ih =>
    have a := ih (fun i z => S i (false,z))
    have b := ih (fun i z => S i (true,z))
    simp only [agg, volume, Finset.sum_add_distrib]
    exact congrArg₂ Nat.add a b

set_option maxHeartbeats 2000000 in
theorem no_ten_live_cube_sheets (n : ℕ) (S : Fin 10 → V n → Prop)
    (T : V n → Fin 10 → Finset (Fin 10))
    (live : ∀ i, ∃ x, S i x)
    (sym : ∀ x i j, j ∈ T x i ↔ i ∈ T x j)
    (root : ∀ x, (pick Finset.univ (fun i => S i x)).card ≤ 3)
    (onCap : ∀ i x, S i x →
      hits n x (fun y => ¬ S i y) + ((Finset.univ.erase i) \ T x i).card ≤ 2)
    (offCap : ∀ i x, ¬ S i x →
      hits n x (S i) + (T x i).card ≤ 3) : False := by
  classical
  let L := pick Finset.univ (fun i => 4 * volume n (S i) = 2^n ∧ Box n 2 (S i))
  have light (i : Fin 10) (hi : i ∈ L) :
      4 * volume n (S i) = 2^n ∧ Box n 2 (S i) := (Finset.mem_filter.mp hi).2
  have heavy (i : Fin 10) (hi : i ∉ L) : 3 * 2^n ≤ 8 * volume n (S i) := by
    have cap (x : V n) (hx : S i x) : hits n x (fun y => ¬ S i y) ≤ 2 := by
      have a := onCap i x hx
      omega
    rcases density_gap n 2 (S i) (live i) cap with h | h
    · exact (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)).elim
    · change 3 * 2^n ≤ 2 * (4 * volume n (S i)) at h
      omega
  let A (x : V n) := pick Finset.univ (fun i => S i x)
  let G (x : V n) := pick L (fun i => S i x)
  let H (x : V n) := pick Lᶜ (fun i => S i x)
  let miss (x : V n) (j : Fin 10) := (Finset.univ.erase j) \ T x j
  let bd (x : V n) (j : Fin 10) := hits n x (fun y => ¬ S j y)
  have part (x : V n) : (G x).card + (H x).card = (A x).card := by
    have hd : Disjoint (G x) (H x) := by
      refine Finset.disjoint_left.mpr ?_
      intro i hg hh
      have hc : i ∈ Lᶜ := (Finset.mem_filter.mp hh).1
      exact (Finset.mem_compl.mp hc) (Finset.mem_filter.mp hg).1
    have hu : G x ∪ H x = A x := by
      ext i
      by_cases h : i ∈ L <;> simp [G, H, A, pick, h]
    rw [← Finset.card_union_of_disjoint hd, hu]
  have ten : L.card + (Lᶜ).card = 10 := by
    have hd : Disjoint L Lᶜ := Finset.disjoint_left.mpr fun _ h k =>
      (Finset.mem_compl.mp k) h
    have hu : L ∪ Lᶜ = Finset.univ := by ext i; by_cases h : i ∈ L <;> simp [h]
    rw [← Finset.card_union_of_disjoint hd, hu] <;> decide
  have cut (x : V n) (sat : (A x).card = 3) :
      L.card + (G x).card + (∑ j ∈ H x, bd x j) ≤ 6 + (G (anti n x)).card := by
    have cover : L ⊆ (G x ∪ G (anti n x)) ∪ (H x).biUnion (miss x) := by
      intro i hi
      by_cases hx : S i x
      · exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr
          (.inl (Finset.mem_filter.mpr ⟨hi, hx⟩))))
      by_cases ho : S i (anti n x)
      · exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr
          (.inr (Finset.mem_filter.mpr ⟨hi, ho⟩))))
      have hn := (box_shadow (light i hi).2 x).2.2 rfl hx ho
      have cap := offCap i x hx
      have few : (T x i).card < (A x).card := by omega
      have find : ∃ j ∈ A x, j ∉ T x i := by
        by_contra! h
        exact (not_le_of_gt few) (Finset.card_le_card (show A x ⊆ T x i from h))
      obtain ⟨j, hj, hjm⟩ := find
      have hjS : S j x := (Finset.mem_filter.mp hj).2
      have ne : i ≠ j := by rintro rfl; exact hx hjS
      have hm : i ∈ miss x j := Finset.mem_sdiff.mpr
        ⟨Finset.mem_erase.mpr ⟨ne, Finset.mem_univ _⟩, fun h => hjm ((sym x i j).mpr h)⟩
      have hjL : j ∉ L := by
        intro h
        have a : bd x j = 2 := (box_edges (light j h).2 x).1 hjS
        have b : bd x j + (miss x j).card ≤ 2 := onCap j x hjS
        have c := Finset.card_pos.mpr (show (miss x j).Nonempty from ⟨i, hm⟩)
        omega
      have hjH : j ∈ H x := Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hjL, hjS⟩
      exact Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr ⟨j, hjH, hm⟩))
    have count : L.card ≤ (G x).card + (G (anti n x)).card +
        ∑ j ∈ H x, (miss x j).card := calc
      _ ≤ ((G x ∪ G (anti n x)) ∪ (H x).biUnion (miss x)).card := Finset.card_le_card cover
      _ ≤ (G x ∪ G (anti n x)).card + ((H x).biUnion (miss x)).card :=
        Finset.card_union_le _ _
      _ ≤ _ := add_le_add (Finset.card_union_le _ _) Finset.card_biUnion_le
    have spare : (∑ j ∈ H x, bd x j) + (∑ j ∈ H x, (miss x j).card) ≤
        (H x).card * 2 := by
      rw [← Finset.sum_add_distrib]
      calc
        _ ≤ ∑ _j ∈ H x, 2 := Finset.sum_le_sum fun j hj =>
          onCap j x (Finset.mem_filter.mp hj).2
        _ = _ := by simp
    have p := part x
    omega
  let N := 2^n
  let U := agg n (fun x => (A x).card)
  let Vg := agg n (fun x => (G x).card)
  let W := agg n (fun x => (H x).card)
  have pos : 0 < N := by dsimp [N]; positivity
  have total : Vg + W = U := by
    change agg n (fun x => (G x).card) + agg n (fun x => (H x).card) = _
    rw [← agg_add]
    exact congrArg (agg n) (funext part)
  have lm : 4 * Vg = L.card * N := by
    have e : Vg = ∑ i ∈ L, volume n (S i) := incidence n S L
    rw [e, Finset.mul_sum]
    calc
      _ = ∑ _i ∈ L, N := Finset.sum_congr rfl fun i hi => (light i hi).1
      _ = _ := by simp
  have hm : (Lᶜ).card * (3 * N) ≤ 8 * W := by
    have e : W = ∑ i ∈ Lᶜ, volume n (S i) := incidence n S Lᶜ
    rw [e, Finset.mul_sum]
    calc
      _ = ∑ _i ∈ Lᶜ, 3 * N := by simp
      _ ≤ _ := Finset.sum_le_sum fun i hi => heavy i (Finset.mem_compl.mp hi)
  have mass : 30 * N ≤ 8 * U + L.card * N := by
    have e : (L.card + (Lᶜ).card) * N = 10 * N := congrArg (fun z : ℕ => z * N) ten
    nlinarith only [e, total, lm, hm]
  have ceiling : U ≤ 3 * N :=
    (agg_le n (fun x => (A x).card) (fun _ => 3) root).trans_eq (agg_const n 3)
  by_cases low : L.card ≤ 6
  · have six : L.card = 6 := by
      by_contra ne
      have five : L.card ≤ 5 := by omega
      have b := Nat.mul_le_mul_right N five
      nlinarith only [b, pos, mass, ceiling]
    have allMass : U = 3 * N := by rw [six] at mass; omega
    have sat (x : V n) : (A x).card = 3 := by
      by_contra h
      have lt : (A x).card < 3 := lt_of_le_of_ne (root x) h
      have bad : U < 3 * N :=
        (agg_lt n (fun y => (A y).card) (fun _ => 3) root ⟨x,lt⟩).trans_eq (agg_const n 3)
      omega
    have zero (x : V n) : (∑ j ∈ H x, bd x j) = 0 := by
      have a := cut x (sat x)
      have b := cut (anti n x) (sat (anti n x))
      rw [anti_twice n x] at b
      omega
    have full (i : Fin 10) (hi : i ∉ L) : ∀ x, S i x := by
      have zc (x : V n) (hx : S i x) : bd x i ≤ 0 := by
        have mem : i ∈ H x := Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hi,hx⟩
        have b := Finset.single_le_sum (fun j _ => Nat.zero_le (bd x j)) mem
        have z := zero x
        omega
      rcases density_gap n 0 (S i) (live i) zc with h | h
      · exact fun x => (box_shadow h.2 x).1 rfl
      · have u := volume_le n (S i)
        have p : 0 < (2:ℕ)^n := pos
        simp only [pow_zero, one_mul] at h
        omega
    obtain ⟨x,_⟩ := live 0
    have sub : Lᶜ ⊆ A x := fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, full i (Finset.mem_compl.mp hi) x⟩
    have b := Finset.card_le_card sub
    have r := sat x
    omega
  · have seven : 7 ≤ L.card := by omega
    have lc (x : V n) : (G x).card ≤ 2 := by
      by_contra! bad
      have p := part x
      have r : (A x).card ≤ 3 := root x
      have e : (A x).card = 3 := by omega
      have c := cut x e
      have p' := part (anti n x)
      have r' : (A (anti n x)).card ≤ 3 := root _
      omega
    have point (x : V n) : (A x).card + (G x).card ≤ 4 := by
      by_cases e : (A x).card = 3
      · have c := cut x e
        have b := lc (anti n x)
        omega
      · have a : (A x).card ≤ 3 := root x
        have b := lc x
        omega
    have bound : U + Vg ≤ 4 * N := calc
      _ = agg n (fun x => (A x).card + (G x).card) :=
        (agg_add n (fun x => (A x).card) (fun x => (G x).card)).symm
      _ ≤ agg n (fun _ => 4) := agg_le n _ _ point
      _ = _ := agg_const n 4
    have b := Nat.mul_le_mul_right N seven
    nlinarith only [b, pos, mass, lm, bound]

def toggle {I : Type} [DecidableEq I] (B : Finset I) (j : I) : Finset I :=
  if j ∈ B then B.erase j else insert j B

def Budget {I : Type} [DecidableEq I] (n : ℕ) (D : Finset I)
    (f : V n → Finset I → Bool) : Prop :=
  ∀ x B, B ⊆ D → hits n x (fun y => f y B ≠ f x B) +
    (pick D (fun j => f x (toggle B j) ≠ f x B)).card ≤ 3

private theorem count_image {I : Type} (D : Finset I) (e : Fin 10 ↪ I)
    (he : ∀ i, e i ∈ D) (K : Finset (Fin 10)) (q : I → Prop)
    (good : ∀ j ∈ K, q (e j)) : K.card ≤ (pick D q).card := by
  classical
  have sub : K.map e ⊆ pick D q := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    exact Finset.mem_filter.mpr ⟨he j, good j hj⟩
  simpa only [Finset.card_map] using Finset.card_le_card sub

set_option maxHeartbeats 2000000 in
theorem extend_rejecting_face {I : Type} [DecidableEq I] (n : ℕ) (D : Finset I)
    (f : V n → Finset I → Bool) (base : ∀ x, f x ∅ = false)
    (cap : Budget n D f) (large : 10 ≤ D.card) :
    ∃ i ∈ D, ∀ x, f x {i} = false := by
  classical
  obtain ⟨K,hKD,hK⟩ := Finset.exists_subset_card_eq large
  let a : Fin 10 ≃ ↥K := Fintype.equivOfCardEq (by simpa using hK.symm)
  let e : Fin 10 ↪ I := ⟨fun j => (a j).val, fun _ _ h => a.injective (Subtype.ext h)⟩
  have he (j : Fin 10) : e j ∈ D := hKD (a j).property
  have row (i : Fin 10) : ({e i} : Finset I) ⊆ D := Finset.singleton_subset_iff.mpr (he i)
  by_contra! bad
  let S (i : Fin 10) (x : V n) := f x {e i} = true
  let T (x : V n) (i : Fin 10) :=
    pick (Finset.univ.erase i) (fun j => f x {e i,e j} = true)
  apply no_ten_live_cube_sheets n S T
  · intro i
    obtain ⟨x,hx⟩ := bad (e i) (he i)
    exact ⟨x, by cases h : f x {e i} <;> simp_all [S]⟩
  · intro x i j
    simp only [T, pick, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    rw [Finset.pair_comm (e i) (e j), ne_comm]
  · intro x
    let C := pick Finset.univ (fun i => S i x)
    have z := cap x ∅ (Finset.empty_subset _)
    have le := count_image D e he C (fun j => f x (toggle ∅ j) ≠ f x ∅) (by
      intro j hj
      have h : f x {e j} = true := (Finset.mem_filter.mp hj).2
      simp [toggle, base, h])
    change C.card ≤ 3
    exact le.trans ((Nat.le_add_left _ _).trans z)
  · intro i x hx
    change f x {e i} = true at hx
    let M := (Finset.univ.erase i) \ T x i
    have absent : i ∉ M := by simp [M]
    let q (j : I) := f x (toggle {e i} j) ≠ f x {e i}
    have le := count_image D e he (insert i M) q (by
      intro j hj
      rcases Finset.mem_insert.mp hj with h | h
      · subst j; simp [q,toggle,hx,base]
      · obtain ⟨her,ht⟩ := Finset.mem_sdiff.mp h
        have ne : j ≠ i := (Finset.mem_erase.mp her).1
        have en : e j ≠ e i := fun eq => ne (e.injective eq)
        have hp : ¬ f x {e i,e j} = true := fun p => ht (Finset.mem_filter.mpr ⟨her,p⟩)
        simpa only [q, toggle, Finset.mem_singleton, en, if_false, hx,
          Finset.pair_comm (e j) (e i)] using hp)
    rw [Finset.card_insert_of_notMem absent] at le
    have c := cap x {e i} (row i)
    change hits n x (fun y => f y {e i} ≠ f x {e i}) + (pick D q).card ≤ 3 at c
    rw [hx] at c
    change hits n x (fun y => f y {e i} ≠ true) + M.card ≤ 2
    omega
  · intro i x hx
    have hf : f x {e i} = false := by cases h : f x {e i} <;> simp_all [S]
    let q (j : I) := f x (toggle {e i} j) ≠ f x {e i}
    have le := count_image D e he (T x i) q (by
      intro j hj
      obtain ⟨her,hp⟩ := Finset.mem_filter.mp hj
      have ne : j ≠ i := (Finset.mem_erase.mp her).1
      have en : e j ≠ e i := fun eq => ne (e.injective eq)
      simp [q, toggle, en, hf, Finset.pair_comm (e j) (e i), hp])
    have c := cap x {e i} (row i)
    change hits n x (fun y => f y {e i} ≠ f x {e i}) + (pick D q).card ≤ 3 at c
    have eq : (fun y => f y {e i} ≠ f x {e i}) = S i := by
      funext y
      simp [S,hf]
    rw [eq] at c
    exact (Nat.add_le_add_left le _).trans c

private def grow {I : Type} [DecidableEq I] (i : I) : Bool → Finset I → Finset I
  | false, B => B
  | true, B => insert i B

private theorem grow_self {I : Type} [DecidableEq I] (i : I) (b : Bool) (B : Finset I)
    (hi : i ∉ B) : grow i (!b) B = toggle (grow i b B) i := by
  cases b <;> simp [grow,toggle,hi]

private theorem grow_other {I : Type} [DecidableEq I] (i j : I) (b : Bool) (B : Finset I)
    (ne : j ≠ i) : grow i b (toggle B j) = toggle (grow i b B) j := by
  cases b with
  | false => rfl
  | true =>
    change insert i (toggle B j) = toggle (insert i B) j
    ext k
    by_cases hj : j ∈ B <;> by_cases hk : k = i <;> by_cases hkj : k = j <;>
      simp_all [toggle]

private theorem pick_insert {I : Type} [DecidableEq I] (i : I) (E : Finset I)
    (hi : i ∉ E) (q : I → Prop) :
    (pick (insert i E) q).card = tick (q i) + (pick E q).card := by
  classical
  have hn : i ∉ pick E q := fun h => hi (Finset.mem_filter.mp h).1
  by_cases h : q i
  · have eq : pick (insert i E) q = insert i (pick E q) := by
      ext j
      by_cases e : j = i <;> simp [pick,e,h]
    rw [eq, Finset.card_insert_of_notMem hn, tick_yes h, Nat.add_comm]
  · have eq : pick (insert i E) q = pick E q := by
      ext j
      by_cases e : j = i <;> simp [pick,e,h]
    simp [eq,tick,h]

private theorem easy_cover {I : Type} (n : ℕ) (D : Finset I) (f : V n → Finset I → Bool)
    (base : ∀ z, f z ∅ = false) (small : D.card ≤ 9) :
    ∃ H ⊆ D, H.card ≤ 9 ∧ ∀ x B, B ⊆ D → Disjoint B H → f x B = false := by
  refine ⟨D, Finset.Subset.rfl, small, ?_⟩
  intro x B sub dis
  have eq : B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
    (fun j hj => Finset.disjoint_left.mp dis hj (sub hj))
  simpa only [eq] using base x

set_option maxHeartbeats 2000000 in
private theorem face_cover {I : Type} [DecidableEq I] (m : ℕ) :
    ∀ (n : ℕ) (D : Finset I) (f : V n → Finset I → Bool), D.card ≤ m →
      (∀ z, f z ∅ = false) → Budget n D f →
      ∃ H ⊆ D, H.card ≤ 9 ∧ ∀ x B, B ⊆ D → Disjoint B H → f x B = false := by
  induction m with
  | zero =>
    intro n D f size base _
    exact easy_cover n D f base (by omega)
  | succ m ih =>
    intro n D f size base cap
    by_cases small : D.card ≤ 9
    · exact easy_cover n D f base small
    obtain ⟨i,hi,extension⟩ := extend_rejecting_face n D f base cap (by omega)
    let E := D.erase i
    have ni : i ∉ E := Finset.notMem_erase i D
    have ins : insert i E = D := Finset.insert_erase hi
    let g (u : V (n+1)) (B : Finset I) := f u.2 (grow i u.1 B)
    have gb (u : V (n+1)) : g u ∅ = false := by
      rcases u with ⟨b,z⟩
      cases b with
      | false => exact base z
      | true => simpa [g,grow] using extension z
    have gc : Budget (n+1) E g := by
      rintro ⟨b,z⟩ B sub
      let C := grow i b B
      let q (j : I) := f z (toggle C j) ≠ f z C
      let p (j : I) := g (b,z) (toggle B j) ≠ g (b,z) B
      have bi : i ∉ B := fun h => ni (sub h)
      have subC : C ⊆ D := by
        have sub' : B ⊆ D := sub.trans (Finset.erase_subset _ _)
        cases b with
        | false => exact sub'
        | true => exact Finset.insert_subset hi sub'
      have eq : pick E q = pick E p := by
        ext j
        by_cases hj : j ∈ E
        · have ne : j ≠ i := (Finset.mem_erase.mp hj).1
          simp only [pick, Finset.mem_filter, hj, true_and, p, q, g, C, grow_other i j b B ne]
        · simp [pick,hj]
      have full : (pick D q).card = tick (q i) + (pick E p).card := calc
        _ = (pick (insert i E) q).card := congrArg (fun W => (pick W q).card) ins.symm
        _ = _ := by rw [pick_insert i E ni q, eq]
      have tEq : tick (f z (grow i (!b) B) ≠ f z C) = tick (q i) :=
        congrArg (fun A => tick (f z A ≠ f z C)) (grow_self i b B bi)
      have c : hits n z (fun y => f y C ≠ f z C) + (pick D q).card ≤ 3 := cap z C subC
      rw [full] at c
      change tick (f z (grow i (!b) B) ≠ f z C) +
        hits n z (fun y => f y C ≠ f z C) + (pick E p).card ≤ 3
      rw [tEq]
      omega
    have sm : E.card ≤ m := by
      have e : E.card = D.card - 1 := Finset.card_erase_of_mem hi
      omega
    obtain ⟨H,hHE,hs,hgood⟩ := ih (n+1) E g sm gb gc
    refine ⟨H,hHE.trans (Finset.erase_subset _ _),hs,?_⟩
    intro x B sub dis
    have sB : B.erase i ⊆ E := by
      intro j hj
      obtain ⟨ne,hb⟩ := Finset.mem_erase.mp hj
      exact Finset.mem_erase.mpr ⟨ne,sub hb⟩
    have dB : Disjoint (B.erase i) H := dis.mono_left (Finset.erase_subset _ _)
    by_cases bi : i ∈ B
    · have h := hgood (true,x) (B.erase i) sB dB
      change f x (insert i (B.erase i)) = false at h
      rwa [Finset.insert_erase bi] at h
    · have h := hgood (false,x) (B.erase i) sB dB
      change f x (B.erase i) = false at h
      rwa [Finset.erase_eq_of_notMem bi] at h

private theorem flip_toggle {I : Type} [DecidableEq I] (x : I → Bool) (B : Finset I) (i : I) :
    flip x (toggle B i) = flip (flip x B) {i} := by
  classical
  funext j
  by_cases e : j = i
  · subst j
    by_cases hi : i ∈ B <;> simp [flip,toggle,hi]
  · by_cases hi : i ∈ B <;> simp [flip,toggle,hi,e]

set_option maxHeartbeats 2000000 in
theorem sensitivity_three_certificate {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (hs : sensitivity f ≤ 3) (x : I → Bool) :
    ∃ H : Finset I, H.card ≤ 9 ∧ ∀ B : Finset I, Disjoint B H → f (flip x B) = f x := by
  classical
  let g (_ : V 0) (B : Finset I) := decide (f (flip x B) ≠ f x)
  have base (u : V 0) : g u ∅ = false := by
    have e : flip x ∅ = x := by funext j; simp [flip]
    simp [g,e]
  have cap : Budget 0 Finset.univ g := by
    intro u B _
    let K := pick Finset.univ (fun j => g u (toggle B j) ≠ g u B)
    have sub : K ⊆ Finset.univ.filter (fun j => f (flip (flip x B) {j}) ≠ f (flip x B)) := by
      intro j hj
      have ne : g u (toggle B j) ≠ g u B := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => ne ?_⟩
      simp only [g,flip_toggle,h]
    change 0 + K.card ≤ 3
    rw [Nat.zero_add]
    calc
      K.card ≤ sensitivityAt f (flip x B) := Finset.card_le_card sub
      _ ≤ sensitivity f := Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ _)
      _ ≤ 3 := hs
  obtain ⟨H,_,size,good⟩ := face_cover (Finset.univ : Finset I).card 0
    Finset.univ g le_rfl base cap
  refine ⟨H,size,?_⟩
  intro B dis
  have h := good () B (Finset.subset_univ _) dis
  simpa [g] using h

end SheetGap



end Problem

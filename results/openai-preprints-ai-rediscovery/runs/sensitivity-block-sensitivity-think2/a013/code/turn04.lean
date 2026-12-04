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

namespace RowSeparator

variable {I J : Type} [DecidableEq I] [DecidableEq J]

def Squares (f : Finset I → Bool) : Prop :=
  ∀ A i j, f A = true → f (insert i A) = true → f (insert j A) = true →
    f (insert i (insert j A)) = true

def OneRepair (f : Finset I → Bool) : Prop :=
  ∀ A z i j, f A = true → f (insert z A) = false →
    f (insert i (insert z A)) = true → f (insert j (insert z A)) = true → i = j

inductive Walk (f : Finset I → Bool) (A : Finset I) : Finset I → Prop where
  | start (h : f A = true) : Walk f A A
  | add {X : Finset I} (p : Walk f A X) (i : I) (h : f (insert i X) = true) :
      Walk f A (insert i X)

variable {f : Finset I → Bool}

private theorem Walk.hit {A X : Finset I} (p : Walk f A X) : f X = true := by
  cases p with
  | start h => exact h
  | add _ _ h => exact h

private theorem Walk.sub {A X : Finset I} (p : Walk f A X) : A ⊆ X := by
  induction p with
  | start _ => exact Finset.Subset.rfl
  | add _ _ _ ih => exact ih.trans (Finset.subset_insert _ _)

private theorem cat {A B C : Finset I} (p : Walk f A B) (q : Walk f B C) :
    Walk f A C := by
  induction q with
  | start _ => exact p
  | add _ i h ih => exact .add ih i h

private theorem liftBit (sq : Squares f) {A X : Finset I}
    (p : Walk f A X) (i : I) (hi : f (insert i A) = true) :
    Walk f (insert i A) (insert i X) := by
  induction p with
  | start _ => exact .start hi
  | @add X p j hj ih =>
    rw [Finset.insert_comm i j]
    exact .add ih j (sq X j i p.hit hj ih.hit)

private theorem union_of_sub {X Y : Finset I} (h : X ⊆ Y) : X ∪ Y = Y := by
  ext i
  simp only [Finset.mem_union]
  exact ⟨fun e => e.elim (fun hi => h hi) id, Or.inr⟩

private theorem walk_union (sq : Squares f) {A X Y : Finset I}
    (p : Walk f A X) (q : Walk f A Y) : Walk f X (X ∪ Y) := by
  induction p with
  | start _ => simpa only [union_of_sub q.sub] using q
  | @add X p i hi ih =>
    rw [Finset.insert_union]
    exact liftBit sq ih i hi

private theorem between (sq : Squares f) {A X Y : Finset I}
    (p : Walk f A X) (q : Walk f A Y) (h : X ⊆ Y) : Walk f X Y := by
  simpa only [union_of_sub h] using walk_union sq p q

private theorem mandatory (sq : Squares f) (one : OneRepair f)
    {A Y : Finset I} (p : Walk f A Y) {z i : I}
    (avoid : i ∉ Y) (off : f (insert z A) = false)
    (hi : f (insert i A) = true) (fixes : f (insert z (insert i A)) = true) :
    f (insert z Y) = false := by
  induction p with
  | start _ => exact off
  | @add X p j hj ih =>
    have ni : i ∉ X := fun h => avoid (Finset.mem_insert_of_mem h)
    have ne : i ≠ j := by
      rintro rfl
      exact avoid (Finset.mem_insert_self _ _)
    have still := ih ni
    have fixesX := (liftBit sq (liftBit sq p i hi) z fixes).hit
    cases e : f (insert z (insert j X)) with
    | false => rfl
    | true =>
      exact (ne (one X z i j p.hit still
        (by rw [Finset.insert_comm i z]; exact fixesX)
        (by rw [Finset.insert_comm j z]; exact e))).elim

private theorem disjoint_unlock (sq : Squares f) (one : OneRepair f)
    {A X Y : Finset I} {z : I} (p : Walk f A X) (q : Walk f A Y)
    (meet : ∀ i ∈ X, i ∈ Y → i ∈ A)
    (hitX : f (insert z X) = true) (hitY : f (insert z Y) = true) :
    f (insert z A) = true := by
  induction p with
  | start _ => exact hitX
  | @add X p i hi ih =>
    by_cases earlier : f (insert z X) = true
    · exact ih (fun t ht htY => meet t (Finset.mem_insert_of_mem ht) htY) earlier
    · have off : f (insert z X) = false := by
        cases e : f (insert z X) with
        | false => rfl
        | true => exact (earlier e).elim
      have niX : i ∉ X := fun h =>
        earlier (by simpa only [Finset.insert_eq_of_mem h] using hitX)
      have niY : i ∉ Y := fun h =>
        niX (p.sub (meet i (Finset.mem_insert_self _ _) h))
      have avoid : i ∉ X ∪ Y := fun h => (Finset.mem_union.mp h).elim niX niY
      have bad := mandatory sq one (walk_union sq p q) avoid off hi hitX
      have good := (liftBit sq (walk_union sq q p) z hitY).hit
      rw [Finset.union_comm Y X] at good
      simp [bad] at good

private theorem walk_inter (sq : Squares f) (one : OneRepair f)
    {A X Y : Finset I} (p : Walk f A X) (q : Walk f A Y) :
    Walk f A (X ∩ Y) := by
  induction p with
  | start ha =>
    have e : A ∩ Y = A := by
      ext t
      simp only [Finset.mem_inter]
      exact ⟨And.left, fun h => ⟨h, q.sub h⟩⟩
    rw [e]
    exact .start ha
  | @add X p i hi ih =>
    by_cases hy : i ∈ Y
    · have e : (insert i X) ∩ Y = insert i (X ∩ Y) := by
        ext t
        by_cases ht : t = i
        · subst t; simp [hy]
        · simp [ht]
      rw [e]
      apply Walk.add ih
      exact disjoint_unlock sq one
        (between sq ih p (fun _ h => (Finset.mem_inter.mp h).1))
        (between sq ih q (fun _ h => (Finset.mem_inter.mp h).2))
        (fun _ hx hY => Finset.mem_inter.mpr ⟨hx, hY⟩)
        hi (by simpa only [Finset.insert_eq_of_mem hy] using q.hit)
    · have e : (insert i X) ∩ Y = X ∩ Y := by
        ext t
        by_cases ht : t = i
        · subst t; simp [hy]
        · simp [ht]
      rw [e]
      exact ih

private def Join (f : Finset I → Bool) (A B : Finset I) : Prop :=
  Walk f A (A ∪ B) ∧ Walk f B (A ∪ B)

private def Bridge (f : Finset I → Bool) (U A B : Finset I) : Prop :=
  ∃ T ⊆ U, Walk f A T ∧ Walk f B T

private theorem bridge_trans (sq : Squares f) {U A B C : Finset I}
    (p : Bridge f U A B) (q : Bridge f U B C) : Bridge f U A C := by
  obtain ⟨X, hx, ax, bx⟩ := p
  obtain ⟨Y, hy, by', cy⟩ := q
  refine ⟨X ∪ Y, Finset.union_subset hx hy, cat ax (walk_union sq bx by'), ?_⟩
  rw [Finset.union_comm]
  exact cat cy (walk_union sq by' bx)

def guardsIn (f : Finset I → Bool) (A B : Finset I) : Finset I :=
  B.filter fun i => f (insert i A) = false

private theorem walk_fill (sq : Squares f) (A S : Finset I) (ha : f A = true)
    (hs : ∀ i ∈ S, f (insert i A) = true) : Walk f A (A ∪ S) := by
  induction S using Finset.induction_on with
  | empty => simpa using (Walk.start ha)
  | @insert i S hi ih =>
    have p := ih (fun j hj => hs j (Finset.mem_insert_of_mem hj))
    rw [Finset.union_insert]
    exact .add p i (liftBit sq p i (hs i (Finset.mem_insert_self _ _))).hit

private theorem good_bit {A B : Finset I} {i : I} (hi : i ∈ B)
    (hn : i ∉ guardsIn f A B) : f (insert i A) = true := by
  cases e : f (insert i A) with
  | true => rfl
  | false => exact (hn (Finset.mem_filter.mpr ⟨hi, e⟩)).elim

private theorem free_walk (sq : Squares f) {A B : Finset I} (ha : f A = true)
    (h : (guardsIn f A B).card = 0) : Walk f A (A ∪ B) := by
  have e := Finset.card_eq_zero.mp h
  exact walk_fill sq A B ha (fun _ hi => good_bit hi (by simp [e]))

private theorem almost_walk (sq : Squares f) {A B : Finset I} (ha : f A = true)
    (h : (guardsIn f A B).card ≤ 1) (hit : f (A ∪ B) = true) : Walk f A (A ∪ B) := by
  by_cases hz : (guardsIn f A B).Nonempty
  · obtain ⟨z, hz⟩ := hz
    have e : {z} = guardsIn f A B := Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr hz) (by simpa using h)
    have p := walk_fill sq A (B.erase z) ha (by
      intro i hi
      obtain ⟨hne, hiB⟩ := Finset.mem_erase.mp hi
      apply good_bit hiB
      rw [← e]
      simpa using hne)
    have eq : insert z (A ∪ B.erase z) = A ∪ B := by
      rw [← Finset.union_insert, Finset.insert_erase (Finset.mem_filter.mp hz).1]
    rw [← eq]
    exact .add p z (by rw [eq]; exact hit)
  · exact free_walk sq ha (by simp [Finset.not_nonempty_iff_eq_empty.mp hz])

private theorem cheap_join (sq : Squares f) {A B : Finset I}
    (ha : f A = true) (hb : f B = true)
    (h : (guardsIn f A B).card + (guardsIn f B A).card < 2) : Join f A B := by
  have h₁ : (guardsIn f A B).card ≤ 1 := by omega
  have h₂ : (guardsIn f B A).card ≤ 1 := by omega
  have hit : f (A ∪ B) = true := by
    by_cases z : (guardsIn f A B).card = 0
    · exact (free_walk sq ha z).hit
    · rw [Finset.union_comm]
      exact (free_walk sq hb (B := A) (by omega)).hit
  exact ⟨almost_walk sq ha h₁ hit, by
    rw [Finset.union_comm] at hit ⊢
    exact almost_walk sq hb h₂ hit⟩

private theorem cut_region (sq : Squares f) (one : OneRepair f)
    (K : Finset J) (R : J → Finset I)
    (sep : Pairwise fun j k => Disjoint (R j) (R k))
    {a b : J} (ha : a ∈ K) (hb : b ∈ K) (no : ¬Join f (R a) (R b)) :
    ∃ D ⊆ K, (K \ D).card ≤ 1 ∧ a ∈ D ∧ b ∈ D ∧
      ¬Bridge f (D.biUnion R) (R a) (R b) := by
  classical
  let U := K.biUnion R
  by_cases con : Bridge f U (R a) (R b)
  · let F := U.powerset.filter fun T => Walk f (R a) T ∧ Walk f (R b) T
    have mem (T : Finset I) : T ∈ F ↔ T ⊆ U ∧ Walk f (R a) T ∧ Walk f (R b) T := by
      simp only [F, Finset.mem_filter, Finset.mem_powerset]
    obtain ⟨T, ht, p, q⟩ := con
    obtain ⟨M, hm, least⟩ := Finset.exists_min_image F (fun S => S.card)
      ⟨T, (mem T).2 ⟨ht, p, q⟩⟩
    obtain ⟨hMU, pa, pb⟩ := (mem M).1 hm
    obtain ⟨i, hi, outside⟩ : ∃ i ∈ M, i ∉ R a ∪ R b := by
      by_contra! h
      have e := Finset.Subset.antisymm h (Finset.union_subset pa.sub pb.sub)
      apply no
      exact ⟨e ▸ pa, e ▸ pb⟩
    obtain ⟨l, hl, hil⟩ := Finset.mem_biUnion.mp (hMU hi)
    have al : a ≠ l := fun e => outside (Finset.mem_union_left _ (e.symm ▸ hil))
    have bl : b ≠ l := fun e => outside (Finset.mem_union_right _ (e.symm ▸ hil))
    refine ⟨K.erase l, Finset.erase_subset _ _, ?_, Finset.mem_erase.mpr ⟨al, ha⟩,
      Finset.mem_erase.mpr ⟨bl, hb⟩, ?_⟩
    · have sub : K \ K.erase l ⊆ {l} := by
        intro j hj
        obtain ⟨hjK, hn⟩ := Finset.mem_sdiff.mp hj
        exact Finset.mem_singleton.mpr (by
          by_contra ne
          exact hn (Finset.mem_erase.mpr ⟨ne, hjK⟩))
      simpa using Finset.card_le_card sub
    · rintro ⟨S, hS, sa, sb⟩
      have hN := least (M ∩ S) ((mem _).2 ⟨Finset.inter_subset_left.trans hMU,
        walk_inter sq one pa sa, walk_inter sq one pb sb⟩)
      have e : M ∩ S = M := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hN
      have hiS := (Finset.mem_inter.mp (show i ∈ M ∩ S by rw [e]; exact hi)).2
      obtain ⟨j, hj, hij⟩ := Finset.mem_biUnion.mp (hS hiS)
      exact Finset.disjoint_left.mp (sep (Finset.mem_erase.mp hj).1) hij hil
  · exact ⟨K, Finset.Subset.rfl, by simp, ha, hb, con⟩

/-- Either removing at most one row separates two nonempty parts with at
least two guard incidences per cross-pair, or the whole family is rigid:
each row has a bit guarded by *every* other row, except for rows that
simultaneously furnish distinct sensitive additions at one rejecting input. -/
theorem separator_or_rigid (sq : Squares f) (one : OneRepair f)
    (origin : f ∅ = false) (K : Finset J) (R : J → Finset I)
    (sep : Pairwise fun j k => Disjoint (R j) (R k))
    (rows : ∀ j ∈ K, f (R j) = true) :
    (∃ D ⊆ K, (K \ D).card ≤ 1 ∧ ∃ L ⊆ D, L.Nonempty ∧ (D \ L).Nonempty ∧
      ∀ j ∈ L, ∀ k ∈ D \ L,
        2 ≤ (guardsIn f (R j) (R k)).card + (guardsIn f (R k) (R j)).card) ∨
    (∃ H ⊆ K, ∃ M : Finset I, f M = false ∧
      (∀ k ∈ H, ∃ i ∈ R k, f (insert i M) = true) ∧
      ∀ k ∈ K, k ∉ H → ∃ z ∈ R k, ∀ l ∈ K, l ≠ k → f (insert z (R l)) = false) := by
  classical
  by_cases allJ : ∀ j ∈ K, ∀ k ∈ K, Join f (R j) (R k)
  · right
    let H := K.filter fun k => ∀ j ∈ K, ∀ z ∈ R k, f (insert z (R j)) = true
    let V := H.biUnion R
    let F := V.powerset.filter fun S => f S = false
    have mem (S : Finset I) : S ∈ F ↔ S ⊆ V ∧ f S = false := by
      simp only [F, Finset.mem_filter, Finset.mem_powerset]
    obtain ⟨M, hm, maximal⟩ := Finset.exists_max_image F (fun S => S.card)
      ⟨∅, (mem _).2 ⟨Finset.empty_subset _, origin⟩⟩
    obtain ⟨hmV, off⟩ := (mem M).1 hm
    refine ⟨H, Finset.filter_subset _ _, M, off, ?_, ?_⟩
    · intro k hk
      have hkK := (Finset.mem_filter.mp hk).1
      obtain ⟨i, hi, ni⟩ : ∃ i ∈ R k, i ∉ M := by
        by_contra! sub
        have good := walk_fill sq (R k) M (rows k hkK) (by
          intro z hz
          obtain ⟨l, hl, hzl⟩ := Finset.mem_biUnion.mp (hmV hz)
          exact (Finset.mem_filter.mp hl).2 k hkK z hzl)
        have h := good.hit
        rw [union_of_sub sub, off] at h
        contradiction
      refine ⟨i, hi, ?_⟩
      cases h : f (insert i M) with
      | true => rfl
      | false =>
        have bad := maximal (insert i M) ((mem _).2 ⟨Finset.insert_subset
          (Finset.mem_biUnion.mpr ⟨k, hk, hi⟩) hmV, h⟩)
        simp [ni] at bad
    · intro k hk hn
      obtain ⟨j, hj, z, hz, bad⟩ : ∃ j ∈ K, ∃ z ∈ R k, f (insert z (R j)) ≠ true := by
        by_contra! good
        exact hn (Finset.mem_filter.mpr ⟨hk, good⟩)
      refine ⟨z, hz, ?_⟩
      intro l hl hlk
      cases e : f (insert z (R l)) with
      | false => rfl
      | true =>
        obtain ⟨p, _⟩ := allJ j hj k hk
        obtain ⟨q, r⟩ := allJ j hj l hl
        apply False.elim
        apply bad
        apply disjoint_unlock sq one p q
        · intro i hx hy
          rcases Finset.mem_union.mp hx with h | h
          · exact h
          rcases Finset.mem_union.mp hy with h' | h'
          · exact h'
          exact (Finset.disjoint_left.mp (sep hlk) h' h).elim
        · rw [Finset.insert_eq_of_mem (Finset.mem_union_right _ hz)]
          exact p.hit
        · exact (liftBit sq r z e).hit
  · left
    push_neg at allJ
    obtain ⟨a, ha, b, hb, no⟩ := allJ
    obtain ⟨D, hDK, size, haD, hbD, cut⟩ := cut_region sq one K R sep ha hb no
    let U := D.biUnion R
    let L := D.filter fun j => Bridge f U (R a) (R j)
    have sub (j : J) (hj : j ∈ D) : R j ⊆ U :=
      fun _ hi => Finset.mem_biUnion.mpr ⟨j, hj, hi⟩
    have haL : a ∈ L := Finset.mem_filter.mpr ⟨haD, R a, sub a haD,
      .start (rows a ha), .start (rows a ha)⟩
    have hbL : b ∉ L := fun h => cut (Finset.mem_filter.mp h).2
    refine ⟨D, hDK, size, L, Finset.filter_subset _ _, ⟨a, haL⟩,
      ⟨b, Finset.mem_sdiff.mpr ⟨hbD, hbL⟩⟩, ?_⟩
    intro j hj k hk
    obtain ⟨hjD, con⟩ := Finset.mem_filter.mp hj
    obtain ⟨hkD, notL⟩ := Finset.mem_sdiff.mp hk
    by_contra! cheap
    obtain ⟨p, q⟩ := cheap_join sq (rows j (hDK hjD)) (rows k (hDK hkD)) cheap
    exact notL (Finset.mem_filter.mpr ⟨hkD, bridge_trans sq con
      ⟨R j ∪ R k, Finset.union_subset (sub j hjD) (sub k hkD), p, q⟩⟩)

end RowSeparator



end Problem

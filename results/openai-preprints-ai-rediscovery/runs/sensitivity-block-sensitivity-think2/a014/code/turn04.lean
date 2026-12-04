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

namespace PortCircuit

noncomputable def price {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (p : I → ℝ) : ℝ :=
  ∑ i, if f (flip x {i}) ≠ f x then p i else 0

theorem price_one {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) : price f x (fun _ => 1) = (sensitivityAt f x : ℝ) := by
  classical
  simp only [price, sensitivityAt, Finset.sum_boole]

private theorem price_mono {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) {p q : I → ℝ} (h : ∀ i, p i ≤ q i) :
    price f x p ≤ price f x q := by
  classical
  unfold price
  apply Finset.sum_le_sum
  intro i _
  split_ifs <;> first | exact h i | exact le_rfl

private theorem price_scale {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) (a : ℝ) (p : I → ℝ) :
    price f x (fun i => a * p i) = a * price f x p := by
  classical
  unfold price
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

def slice {I : Type} {J : I → Type} (y : Sigma J → Bool) (i : I)
    (j : J i) : Bool := y ⟨i, j⟩

def readout {I : Type} {J : I → Type} (g : ∀ i, (J i → Bool) → Bool)
    (y : Sigma J → Bool) (i : I) : Bool := g i (slice y i)

def plug {I : Type} {J : I → Type} (f : (I → Bool) → Bool)
    (g : ∀ i, (J i → Bool) → Bool) (y : Sigma J → Bool) : Bool :=
  f (readout g y)

private theorem eq_neg {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

private theorem cross_plug {I : Type} {J : I → Type}
    (f : (I → Bool) → Bool) (g : ∀ i, (J i → Bool) → Bool)
    (y : Sigma J → Bool) (i : I) (j : J i) :
    plug f g (flip y {⟨i, j⟩}) ≠ plug f g y ↔
      f (flip (readout g y) {i}) ≠ f (readout g y) ∧
      g i (flip (slice y i) {j}) ≠ g i (slice y i) := by
  classical
  have self : slice (flip y {⟨i, j⟩}) i = flip (slice y i) {j} := by
    funext k
    by_cases h : k = j
    · subst k
      simp [slice, flip]
    · have ne : (⟨i, k⟩ : Sigma J) ≠ ⟨i, j⟩ := by
        intro e
        apply h
        simpa using e
      simp [slice, flip, h, ne]
  have at_i : readout g (flip y {⟨i, j⟩}) i = g i (flip (slice y i) {j}) :=
    congrArg (g i) self
  have off (k : I) (h : k ≠ i) :
      readout g (flip y {⟨i, j⟩}) k = readout g y k := by
    apply congrArg (g k)
    funext l
    have ne : (⟨k, l⟩ : Sigma J) ≠ ⟨i, j⟩ :=
      fun e => h (congrArg Sigma.fst e)
    simp [slice, flip, ne]
  by_cases h : g i (flip (slice y i) {j}) = g i (slice y i)
  · have e : readout g (flip y {⟨i, j⟩}) = readout g y := by
      funext k
      by_cases hk : k = i
      · subst k
        exact at_i.trans h
      · exact off k hk
    simp [plug, e, h]
  · have e : readout g (flip y {⟨i, j⟩}) = flip (readout g y) {i} := by
      funext k
      by_cases hk : k = i
      · subst k
        simpa [flip, readout] using at_i.trans (eq_neg h)
      · simpa [flip, hk] using off k hk
    simp [plug, e, h]

theorem price_plug {I : Type} [Fintype I] {J : I → Type}
    [∀ i, Fintype (J i)] (f : (I → Bool) → Bool)
    (g : ∀ i, (J i → Bool) → Bool) (y : Sigma J → Bool) (p : Sigma J → ℝ) :
    price (plug f g) y p =
      price f (readout g y)
        (fun i => price (g i) (slice y i) (fun j => p ⟨i, j⟩)) := by
  classical
  unfold price
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : f (flip (readout g y) {i}) ≠ f (readout g y) <;>
    simp [cross_plug, h]

structure Realizes {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (s : Bool → ℝ) (R : Type) : Prop where
  zero : f (fun _ => false) = false
  bound : ∀ x, (sensitivityAt f x : ℝ) ≤ s (f x)
  packing : ∃ w : R → I → Bool, (∀ r, f (w r) = true) ∧
    ∀ r t i, w r i = true → w t i = true → r = t

theorem routed_substitution {I : Type} [Fintype I] {J K : I → Type}
    [∀ i, Fintype (J i)] {R : Type}
    (f : (I → Bool) → Bool) (g : ∀ i, (J i → Bool) → Bool)
    (s : ∀ _ : I, Bool → ℝ) (S : Bool → ℝ)
    (built : ∀ i, Realizes (g i) (s i) (K i))
    (hz : f (fun _ => false) = false)
    (budget : ∀ x, price f x (fun i => s i (x i)) ≤ S (f x))
    (route : ∀ i, R → Option (K i))
    (unique_port : ∀ i r t k, route i r = some k → route i t = some k → r = t)
    (hit : ∀ r, f (fun i => (route i r).isSome) = true) :
    Realizes (plug f g) S R := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · have e : readout g (fun _ => false) = fun _ => false :=
      funext fun i => (built i).zero
    simpa only [plug, e] using hz
  · intro y
    rw [← price_one, price_plug]
    refine le_trans (price_mono _ _ ?_) (budget (readout g y))
    intro i
    rw [price_one]
    exact (built i).bound _
  · choose w hw sep using fun i => (built i).packing
    let word (r : R) (v : Sigma J) : Bool :=
      match route v.1 r with
      | none => false
      | some k => w v.1 k v.2
    refine ⟨word, ?_, ?_⟩
    · intro r
      have e (i : I) : readout g (word r) i = (route i r).isSome := by
        cases hr : route i r with
        | none =>
          have l : slice (word r) i = fun _ => false := by
            funext j
            simp [slice, word, hr]
          change g i (slice (word r) i) = false
          rw [l, (built i).zero]
        | some k =>
          have l : slice (word r) i = w i k := by
            funext j
            simp [slice, word, hr]
          change g i (slice (word r) i) = true
          rw [l, hw i k]
      exact (congrArg f (funext e)).trans (hit r)
    · intro r t v hr ht
      obtain ⟨i, j⟩ := v
      cases er : route i r with
      | none => simp [word, er] at hr
      | some u =>
        cases et : route i t with
        | none => simp [word, et] at ht
        | some v =>
          have eq : u = v := sep i u v j
            (by simpa [word, er] using hr) (by simpa [word, et] using ht)
          subst v
          exact unique_port i r t u er et

private theorem pull_flip {I J : Type} (e : I ≃ J) (y : J → Bool) (i : I) :
    (flip y {e i}) ∘ e = flip (y ∘ e) {i} := by
  classical
  funext k
  by_cases h : k = i
  · subst k
    simp [flip]
  · have h' : e k ≠ e i := fun eq => h (e.injective eq)
    simp [flip, h, h']

theorem relabel {I J R : Type} [Fintype I] [Fintype J] (e : I ≃ J)
    {f : (I → Bool) → Bool} {s : Bool → ℝ} (h : Realizes f s R) :
    Realizes (fun y : J → Bool => f (y ∘ e)) s R := by
  classical
  refine ⟨h.zero, ?_, ?_⟩
  · intro y
    rw [← price_one]
    let a (j : J) : ℝ := if f ((flip y {j}) ∘ e) ≠ f (y ∘ e) then 1 else 0
    change (∑ j, a j) ≤ s (f (y ∘ e))
    calc
      (∑ j, a j) = ∑ i, a (e i) := (e.sum_comp a).symm
      _ = price f (y ∘ e) (fun _ => 1) := by simp only [a, price, pull_flip]
      _ ≤ _ := by rw [price_one]; exact h.bound _
  · obtain ⟨w, hw, sep⟩ := h.packing
    refine ⟨fun r j => w r (e.symm j), ?_, ?_⟩
    · intro r
      simpa [Function.comp_def] using hw r
    · intro r t j
      exact sep r t (e.symm j)

theorem card_le_blocks {I R : Type} [Fintype I] [Fintype R]
    {f : (I → Bool) → Bool} {s : Bool → ℝ} (h : Realizes f s R) :
    Fintype.card R ≤ blockSensitivity f := by
  classical
  obtain ⟨w, hw, sep⟩ := h.packing
  let z : I → Bool := fun _ => false
  let B (r : R) := Finset.univ.filter fun i => w r i = true
  have memB (r : R) (i : I) : i ∈ B r ↔ w r i = true := by simp [B]
  have fb (r : R) : flip z (B r) = w r := by
    funext i
    cases hi : w r i <;> simp [flip, z, B, hi]
  have hit (r : R) : f (flip z (B r)) ≠ f z := by
    simp [fb, hw, z, h.zero]
  have hn (r : R) : (B r).Nonempty := by
    by_contra hempty
    have he := Finset.not_nonempty_iff_eq_empty.mp hempty
    have ez : flip z (B r) = z := by
      rw [he]
      funext i
      simp [flip]
    exact hit r (congrArg f ez)
  have inj : Function.Injective B := by
    intro r t eq
    obtain ⟨i, hi⟩ := hn r
    exact sep r t i ((memB r i).mp hi) ((memB t i).mp (eq ▸ hi))
  let blocks := Finset.univ.image B
  have cb : blocks.card = Fintype.card R := by
    simp [blocks, Finset.card_image_of_injective _ inj]
  have ok : (∀ A ∈ blocks, ∀ D ∈ blocks, A ≠ D → Disjoint A D) ∧
      (∀ A ∈ blocks, A.Nonempty ∧ f (flip z A) ≠ f z) := by
    constructor
    · intro A hA D hD ne
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hD
      apply Finset.disjoint_left.mpr
      intro i hi hj
      exact ne (congrArg B (sep r t i ((memB r i).mp hi) ((memB t i).mp hj)))
    · intro A hA
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hA
      exact ⟨hn r, hit r⟩
  calc
    Fintype.card R = blocks.card := cb.symm
    _ ≤ blockSensitivityAt f z := by
      unfold blockSensitivityAt
      apply Finset.le_sup_of_le (Finset.mem_univ blocks)
      simp only [if_pos ok, le_refl]
    _ ≤ blockSensitivity f :=
      Finset.le_sup (f := blockSensitivityAt f) (Finset.mem_univ z)

theorem bound_of_P (hP : P) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (I R : Type) [Fintype I] [Fintype R] (f : (I → Bool) → Bool) (n : ℕ),
      Realizes f (fun _ => (n : ℝ)) R → (Fintype.card R : ℝ) ≤ C * (n : ℝ)^2 := by
  classical
  obtain ⟨C, hC⟩ := hP
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro I R _ _ f n h
  let e := Fintype.equivFin I
  let g (x : Fin (Fintype.card I) → Bool) := f (x ∘ e)
  have hg : Realizes g (fun _ => (n : ℝ)) R := relabel e h
  have hs : sensitivity g ≤ n := by
    unfold sensitivity
    apply Finset.sup_le
    intro x _
    exact_mod_cast hg.bound x
  calc
    (Fintype.card R : ℝ) ≤ (blockSensitivity g : ℝ) := by
      exact_mod_cast card_le_blocks hg
    _ ≤ C * (sensitivity g : ℝ)^2 := hC _ g
    _ ≤ max C 0 * (sensitivity g : ℝ)^2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    _ ≤ max C 0 * (n : ℝ)^2 := by
      apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hs) _

private theorem transport {I R Q : Type} [Fintype I] {f : (I → Bool) → Bool}
    {s t : Bool → ℝ} (h : Realizes f s R) (e : Q ≃ R) (ht : ∀ c, s c ≤ t c) :
    Realizes f t Q := by
  obtain ⟨w, hw, sep⟩ := h.packing
  exact ⟨h.zero, fun x => (h.bound x).trans (ht _),
    fun q => w (e q), fun q => hw (e q),
    fun a b i ha hb => e.injective (sep _ _ i ha hb)⟩

structure Circuit where
  Pins : Type
  fin : Fintype Pins
  run : (Pins → Bool) → Bool

attribute [local instance] Circuit.fin

def Can (Q : Type) (s : Bool → ℝ) : Prop :=
  ∃ D : Circuit, Realizes D.run s Q

private noncomputable def twin {A : Type} (x : A × Bool → Bool) : Bool :=
  decide ((∀ a, x (a,false) = x (a,true)) ∧ ∃ a, x (a,false) = true)

private theorem twin_true {A : Type} (x : A × Bool → Bool) :
    twin x = true ↔ (∀ a, x (a,false) = x (a,true)) ∧ ∃ a, x (a,false) = true := by
  classical
  simp [twin]

private theorem twins (A : Type) [Fintype A] :
    Realizes (@twin A) (fun c => if c then 2 * (Fintype.card A : ℝ) else 2) A := by
  classical
  refine ⟨by simp [twin], ?_, ?_⟩
  · intro x
    cases he : twin x with
    | true =>
      have h : sensitivityAt twin x ≤ Fintype.card (A × Bool) := Finset.card_le_univ _
      have h' : sensitivityAt twin x ≤ 2 * Fintype.card A := by
        simpa [Fintype.card_prod, Nat.mul_comm] using h
      change (sensitivityAt twin x : ℝ) ≤ 2 * (Fintype.card A : ℝ)
      exact_mod_cast h'
    | false =>
      let U := Finset.univ.filter fun i : A × Bool => twin (flip x {i}) ≠ twin x
      have agree (i : A × Bool) (hi : i ∈ U) :
          ∀ a, flip x {i} (a,false) = flip x {i} (a,true) := by
        have hc : twin (flip x {i}) ≠ twin x := (Finset.mem_filter.mp hi).2
        apply ((twin_true _).mp (show twin (flip x {i}) = true by
          simpa only [he, Bool.not_false] using eq_neg hc)).1
      have hsize : U.card ≤ 2 := by
        by_cases same : ∀ a, x (a,false) = x (a,true)
        · have sub : U ⊆ (∅ : Finset (A × Bool)) := by
            rintro ⟨a,b⟩ hi
            have hh := agree (a,b) hi a
            cases b <;> cases hv : x (a,true) <;> simp [flip, same a, hv] at hh
          exact (Finset.card_le_card sub).trans (by simp)
        · push_neg at same
          obtain ⟨a,ha⟩ := same
          have sub : U ⊆ {(a,false),(a,true)} := by
            rintro ⟨b,t⟩ hi
            by_cases hab : a = b
            · subst b
              cases t <;> simp
            · have hh := agree (b,t) hi a
              exact (ha (by simpa [flip, hab] using hh)).elim
          exact (Finset.card_le_card sub).trans (by simp)
      change (U.card : ℝ) ≤ 2
      exact_mod_cast hsize
  · refine ⟨fun a v => decide (v.1 = a), ?_, ?_⟩
    · intro a
      apply (twin_true _).mpr
      exact ⟨fun _ => rfl, a, by simp⟩
    · intro a b v ha hb
      exact (of_decide_eq_true ha).symm.trans (of_decide_eq_true hb)

private noncomputable def anyBit {A : Type} (x : A → Bool) : Bool :=
  decide (∃ a, x a = true)

private theorem anyBit_true {A : Type} (x : A → Bool) :
    anyBit x = true ↔ ∃ a, x a = true := by
  classical
  simp [anyBit]

theorem square_grid (A : Type) [Fintype A] :
    Can (A × A) (fun _ => 2 * (Fintype.card A : ℝ)) := by
  classical
  let g := fun _ : A => @twin A
  refine ⟨⟨Σ _ : A, A × Bool, inferInstance, plug (@anyBit A) g⟩, ?_⟩
  refine routed_substitution (@anyBit A) g
    (fun _ c => if c then 2 * (Fintype.card A : ℝ) else 2)
    (fun _ => 2 * (Fintype.card A : ℝ)) (fun _ => twins A)
    (by simp [anyBit]) ?_
    (fun i (r : A × A) => if r.1 = i then some r.2 else none) ?_ ?_
  · intro x
    by_cases h : ∃ a, x a = true
    · obtain ⟨a,ha⟩ := h
      have off (i : A) (hi : i ≠ a) : anyBit (flip x {i}) = anyBit x := by
        have h₁ : ∃ j, flip x {i} j = true := ⟨a, by simp [flip, Ne.symm hi, ha]⟩
        simp [anyBit, h₁, show ∃ j, x j = true from ⟨a, ha⟩]
      unfold price
      calc
        _ ≤ ∑ i : A, (if i = a then 2 * (Fintype.card A : ℝ) else 0) := by
          apply Finset.sum_le_sum
          intro i _
          by_cases hi : i = a
          · subst i
            by_cases hc : anyBit (flip x {a}) ≠ anyBit x <;> simp [hc, ha] <;> positivity
          · simp [hi, off i hi]
        _ = _ := by simp
    · have hx (i : A) : x i = false := by
        cases e : x i with
        | false => rfl
        | true => exact (h ⟨i,e⟩).elim
      unfold price
      calc
        _ ≤ ∑ _i : A, (2 : ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          by_cases hc : anyBit (flip x {i}) ≠ anyBit x <;> simp [hc, hx]
        _ = _ := by simp [nsmul_eq_mul, mul_comm]
  · rintro i ⟨a,b⟩ ⟨c,d⟩ k hr ht
    by_cases h₁ : a = i <;> by_cases h₂ : c = i <;> simp_all
  · rintro ⟨a,b⟩
    apply (anyBit_true _).mpr
    exact ⟨a, by simp⟩

theorem square_port_seed_notP {I R : Type} [Fintype I] [Fintype R]
    (f : (I → Bool) → Bool) (T : I → Type) [∀ i, Fintype (T i)]
    (k : ℕ) (hk : 0 < k) (v : Bool → ℕ) (hv : ∀ c, 1 ≤ v c)
    (hz : f (fun _ => false) = false)
    (budget : ∀ x, price f x (fun i => (Fintype.card (T i) : ℝ) * (v (x i) : ℝ))
      ≤ (k : ℝ) * (v (f x) : ℝ))
    (route : ∀ i, R → Option (T i × T i))
    (unique_port : ∀ i r t p, route i r = some p → route i t = some p → r = t)
    (hit : ∀ r, f (fun i => (route i r).isSome) = true)
    (gain : k^2 < Fintype.card R) : ¬ P := by
  classical
  let m := Fintype.card R
  have build (n : ℕ) : ∀ (A : Type) [Fintype A],
      Can (Fin (m^n * Fintype.card A ^ 2))
        (fun c => 2 * (Fintype.card A : ℝ) * (k : ℝ)^n * (v c : ℝ)) := by
    induction n with
    | zero =>
      intro A _
      obtain ⟨D,h⟩ := square_grid A
      let e : Fin (m^0 * Fintype.card A ^ 2) ≃ A × A :=
        Fintype.equivOfCardEq (by simp [pow_two])
      refine ⟨D, transport h e ?_⟩
      intro c
      simp only [pow_zero, mul_one]
      exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hv c)
    | succ n ih =>
      intro A _
      let D := Fin (m^n * Fintype.card A ^ 2)
      choose H hH using fun i : I => ih (A × T i)
      let a : ℝ := 2 * (Fintype.card A : ℝ) * (k : ℝ)^n
      have built (i : I) :
          Realizes (H i).run (fun c => a * ((Fintype.card (T i) : ℝ) * (v c : ℝ)))
            (D × (T i × T i)) := by
        let e : (D × (T i × T i)) ≃ Fin (m^n * Fintype.card (A × T i)^2) :=
          Fintype.equivOfCardEq (by simp [D, Fintype.card_prod, pow_two] <;> ring)
        apply transport (hH i) e
        intro c
        apply le_of_eq
        simp [a, Fintype.card_prod] <;> ring
      have lifted : Realizes (plug f (fun i => (H i).run))
          (fun c => 2 * (Fintype.card A : ℝ) * (k : ℝ)^(n+1) * (v c : ℝ))
          (D × R) := by
        refine routed_substitution f (fun i => (H i).run) _ _ built hz ?_
          (fun i q => (route i q.2).map fun z => (q.1,z)) ?_ ?_
        · intro x
          rw [price_scale]
          calc
            _ ≤ a * ((k : ℝ) * (v (f x) : ℝ)) :=
              mul_le_mul_of_nonneg_left (budget x) (by dsimp [a]; positivity)
            _ = _ := by dsimp [a]; rw [pow_succ]; ring
        · rintro i ⟨d,r⟩ ⟨e,t⟩ ⟨u,z⟩ hr ht
          cases h₁ : route i r with
          | none => simp [h₁] at hr
          | some l =>
            cases h₂ : route i t with
            | none => simp [h₂] at ht
            | some j =>
              have p : d = u ∧ l = z := by simpa [h₁] using hr
              have q : e = u ∧ j = z := by simpa [h₂] using ht
              exact Prod.ext (p.1.trans q.1.symm)
                (unique_port i r t z (h₁.trans (congrArg some p.2))
                  (h₂.trans (congrArg some q.2)))
        · rintro ⟨d,r⟩
          have e (i : I) :
              ((route i r).map (fun z => (d,z))).isSome = (route i r).isSome := by
            cases route i r <;> rfl
          exact (congrArg f (funext e)).trans (hit r)
      let e : Fin (m^(n+1) * Fintype.card A ^ 2) ≃ D × R :=
        Fintype.equivOfCardEq (by simp [D, m, pow_succ] <;> ring)
      exact ⟨⟨Σ i, (H i).Pins, inferInstance, plug f (fun i => (H i).run)⟩,
        transport lifted e (fun _ => le_rfl)⟩
  intro hP
  obtain ⟨C, _, hC⟩ := bound_of_P hP
  let V := max (v false) (v true)
  have vv (c : Bool) : v c ≤ V := by
    cases c
    · exact le_max_left _ _
    · exact le_max_right _ _
  have each (n : ℕ) :
      (m : ℝ)^n ≤ C * (2 * (k : ℝ)^n * (V : ℝ))^2 := by
    obtain ⟨G,hG⟩ := build n Unit
    let N := 2 * k^n * V
    have hh : Realizes G.run (fun _ => (N : ℝ)) (Fin (m^n * Fintype.card Unit ^ 2)) := by
      apply transport hG (Equiv.refl _)
      intro c
      simp only [N, Fintype.card_unit, Nat.cast_one, mul_one, Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_pow]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast vv c) (by positivity)
    simpa [N] using hC G.Pins (Fin (m^n * Fintype.card Unit ^ 2)) G.run N hh
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  let q := (m : ℝ) / (k : ℝ)^2
  have hq : 1 < q := by
    apply (lt_div_iff₀ (by positivity : 0 < (k : ℝ)^2)).2
    rw [one_mul]
    exact_mod_cast gain
  have bounded (n : ℕ) : q^n ≤ C * (2 * (V : ℝ))^2 := by
    dsimp [q]
    rw [div_pow]
    apply (div_le_iff₀ (by positivity)).2
    have ep : ((k : ℝ)^2)^n = ((k : ℝ)^n)^2 := by
      rw [← pow_mul, Nat.mul_comm 2 n, pow_mul]
    calc
      _ ≤ _ := each n
      _ = _ := by rw [ep]; ring
  obtain ⟨n, hn⟩ := exists_nat_gt ((C * (2 * (V : ℝ))^2) / (q - 1))
  have hl := (div_lt_iff₀ (by linarith : 0 < q - 1)).1 hn
  have lower (j : ℕ) : 1 + (j : ℝ) * (q - 1) ≤ q^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ, pow_succ]
      have h := mul_le_mul_of_nonneg_right ih (show 0 ≤ q by linarith)
      have hnn : 0 ≤ (j : ℝ) * (q - 1)^2 := by positivity
      nlinarith only [h, hnn]
  linarith only [bounded n, lower n, hl]

/-- A seed can be specified by a table, integer prices, and a multiset of
accepting words. Only the occurrence count at each coordinate matters. -/
theorem square_load_seed_notP {I R : Type} [Fintype I] [Fintype R]
    (f : (I → Bool) → Bool) (p : I → ℕ) (k : ℕ) (hk : 0 < k)
    (v : Bool → ℕ) (hv : ∀ c, 1 ≤ v c)
    (hz : f (fun _ => false) = false)
    (budget : ∀ x, price f x (fun i => (p i : ℝ) * (v (x i) : ℝ))
      ≤ (k : ℝ) * (v (f x) : ℝ))
    (w : R → I → Bool) (hit : ∀ r, f (w r) = true)
    (load : ∀ i, Fintype.card {r : R // w r i = true} ≤ (p i)^2)
    (gain : k^2 < Fintype.card R) : ¬ P := by
  classical
  let idx (i : I) := Fintype.equivFin {r : R // w r i = true}
  let enc (i : I) (r : {r : R // w r i = true}) : Fin ((p i)^2) :=
    ⟨(idx i r).val, lt_of_lt_of_le (idx i r).isLt (load i)⟩
  let slots (i : I) : Fin ((p i)^2) ≃ Fin (p i) × Fin (p i) :=
    Fintype.equivOfCardEq (by simp [pow_two])
  let pack (i : I) (r : {r : R // w r i = true}) := slots i (enc i r)
  have pinj (i : I) : Function.Injective (pack i) := by
    intro a b h
    have e : enc i a = enc i b := (slots i).injective h
    apply (idx i).injective
    apply Fin.ext
    exact congrArg Fin.val e
  let route (i : I) (r : R) : Option (Fin (p i) × Fin (p i)) :=
    if h : w r i = true then some (pack i ⟨r,h⟩) else none
  apply square_port_seed_notP f (fun i => Fin (p i)) k hk v hv hz ?_ route ?_ ?_ gain
  · intro x
    simpa only [Fintype.card_fin] using budget x
  · intro i r t u hr ht
    by_cases h₁ : w r i = true
    · by_cases h₂ : w t i = true
      · have eq : some (pack i ⟨r,h₁⟩) = some (pack i ⟨t,h₂⟩) := by
          simpa only [route, dif_pos h₁, dif_pos h₂] using hr.trans ht.symm
        exact congrArg Subtype.val (pinj i (Option.some.inj eq))
      · rw [show route i t = none from dif_neg h₂] at ht
        cases ht
    · rw [show route i r = none from dif_neg h₁] at hr
      cases hr
  · intro r
    have e : (fun i => (route i r).isSome) = w r := by
      funext i
      by_cases h : w r i = true
      · rw [show route i r = some (pack i ⟨r,h⟩) from dif_pos h]
        exact h.symm
      · rw [show route i r = none from dif_neg h]
        cases hb : w r i with
        | false => rfl
        | true => exact (h hb).elim
    exact (congrArg f e).trans (hit r)

end PortCircuit



end Problem

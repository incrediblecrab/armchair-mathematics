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

namespace GuardedFacePacking

open scoped BigOperators

variable {I J : Type*} [DecidableEq I] [DecidableEq J]

private theorem extract_rows (S : Finset J) (c : J → J → ℕ) (K : ℕ)
    (diag : ∀ i ∈ S, 0 < c i i) (sym : ∀ i j, c i j = c j i)
    (budget : ∀ T ⊆ S, (∑ i ∈ T, ∑ j ∈ T, c i j) ≤ ∑ _i ∈ T, K) :
    ∃ A ⊆ S, S.card ≤ K * A.card ∧
      ∀ i ∈ A, ∀ j ∈ A, i ≠ j → c i j = 0 := by
  suffices aux : ∀ n : ℕ, ∀ T : Finset J, T ⊆ S → T.card = n →
      ∃ A ⊆ T, T.card ≤ K * A.card ∧
        ∀ i ∈ A, ∀ j ∈ A, i ≠ j → c i j = 0 from
    aux _ S Finset.Subset.rfl rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T hTS hsize
    by_cases he : T = ∅
    · subst T
      exact ⟨∅, Finset.Subset.rfl, by simp, by simp⟩
    obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr he
    obtain ⟨i, hi, low⟩ : ∃ i ∈ T, (∑ j ∈ T, c i j) ≤ K := by
      by_contra! h
      exact (budget T hTS).not_gt (Finset.sum_lt_sum
        (fun j hj => (h j hj).le) ⟨v, hv, h v hv⟩)
    let D := T.filter fun j => 0 < c i j
    have memD (j : J) : j ∈ D ↔ j ∈ T ∧ 0 < c i j := by simp [D]
    have hDT : D ⊆ T := fun j hj => ((memD j).mp hj).1
    have hiD : i ∈ D := (memD i).mpr ⟨hi, diag i (hTS hi)⟩
    have cost : D.card ≤ K := calc
      D.card = ∑ _j ∈ D, (1 : ℕ) := by simp
      _ ≤ ∑ j ∈ D, c i j := Finset.sum_le_sum fun j hj => ((memD j).mp hj).2
      _ ≤ ∑ j ∈ T, c i j :=
        Finset.sum_le_sum_of_subset_of_nonneg hDT (by intros; exact Nat.zero_le _)
      _ ≤ K := low
    have rem := Finset.card_sdiff_of_subset hDT
    have leT := Finset.card_le_card hDT
    have dp := Finset.card_pos.mpr (show D.Nonempty from ⟨i, hiD⟩)
    obtain ⟨A, hA, sz, good⟩ := ih (T \ D).card (by omega) (T \ D)
      (fun j hj => hTS (Finset.mem_sdiff.mp hj).1) rfl
    have hiA : i ∉ A := fun h => (Finset.mem_sdiff.mp (hA h)).2 hiD
    have untouched (j : J) (hj : j ∈ A) : c i j = 0 := by
      obtain ⟨ht, hd⟩ := Finset.mem_sdiff.mp (hA hj)
      by_contra ne
      exact hd ((memD j).mpr ⟨ht, Nat.pos_of_ne_zero ne⟩)
    refine ⟨insert i A, ?_, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hi
      · exact (Finset.mem_sdiff.mp (hA hj)).1
    · have eqn : (insert i A).card = A.card + 1 := by simp [hiA]
      rw [eqn, Nat.mul_add, Nat.mul_one]
      omega
    · intro j hj k hk ne
      by_cases ji : j = i
      · have ki : k ≠ i := fun e => ne (ji.trans e.symm)
        simpa only [ji] using untouched k ((Finset.mem_insert.mp hk).resolve_left ki)
      · have ja : j ∈ A := (Finset.mem_insert.mp hj).resolve_left ji
        by_cases ki : k = i
        · calc
            c j k = c i j := by simpa only [ki] using sym j i
            _ = 0 := untouched j ja
        · exact good j ja k ((Finset.mem_insert.mp hk).resolve_left ki) ne

private theorem load_sum (U : Finset I) (T : Finset J) (B : J → Finset I) (d : ℕ)
    (load : ∀ k, (T.filter fun j => k ∈ B j).card ≤ d) :
    (∑ j ∈ T, (U ∩ B j).card) ≤ U.card * d := by
  have hits (V : Finset I) :
      (U ∩ V).card = ∑ k ∈ U, if k ∈ V then (1 : ℕ) else 0 := by
    have e : U.filter (fun k => k ∈ V) = U ∩ V := by ext k; simp
    calc
      _ = ∑ _k ∈ U.filter (fun k => k ∈ V), (1 : ℕ) := by simp [e]
      _ = _ := by rw [Finset.sum_filter]
  calc
    _ = ∑ k ∈ U, ∑ j ∈ T, if k ∈ B j then (1 : ℕ) else 0 := by
      simp_rw [hits]
      exact Finset.sum_comm
    _ = ∑ k ∈ U, (T.filter fun j => k ∈ B j).card := by
      apply Finset.sum_congr rfl
      intro k _
      rw [← Finset.sum_filter]
      simp
    _ ≤ ∑ _k ∈ U, d := Finset.sum_le_sum fun k _ => load k
    _ = _ := by simp

theorem upper_face (F : Finset I → Bool) (B G Z : Finset I)
    (sub : B ⊆ Z) (free : Disjoint G Z) (hb : F B = true)
    (step : ∀ k, k ∉ B → k ∉ G → F (insert k B) = true)
    (square : ∀ X ⊆ Z, ∀ i ∈ Z, ∀ j ∈ Z, i ≠ j → i ∉ X → j ∉ X →
      F X = true → F (insert i X) = true → F (insert j X) = true →
      F (insert i (insert j X)) = true) : F Z = true := by
  have lift (E : Finset I) : E ⊆ Z → (∀ k ∈ E, k ∉ B ∧ k ∉ G) →
      F (B ∪ E) = true ∧
      ∀ k ∈ Z, k ∉ B ∪ E → k ∉ G → F (insert k (B ∪ E)) = true := by
    induction E using Finset.induction_on with
    | empty =>
      intro _ _
      simp only [Finset.union_empty]
      exact ⟨hb, fun k _ => step k⟩
    | @insert i E hi ih =>
      intro ez ok
      have ez' : E ⊆ Z := fun k hk => ez (Finset.mem_insert_of_mem hk)
      have iz : i ∈ Z := ez (Finset.mem_insert_self _ _)
      obtain ⟨old, extend⟩ := ih ez' fun k hk => ok k (Finset.mem_insert_of_mem hk)
      obtain ⟨ib, ig⟩ := ok i (Finset.mem_insert_self _ _)
      have iu : i ∉ B ∪ E := by simp [ib, hi]
      have e : B ∪ insert i E = insert i (B ∪ E) := by ext k; simp <;> tauto
      rw [e]
      refine ⟨extend i iz iu ig, ?_⟩
      intro k kz hk kg
      have ki : k ≠ i := fun h => hk (h ▸ Finset.mem_insert_self _ _)
      have ku : k ∉ B ∪ E := fun h => hk (Finset.mem_insert_of_mem h)
      have uz : B ∪ E ⊆ Z := by
        intro l hl
        exact (Finset.mem_union.mp hl).elim (fun h => sub h) (fun h => ez' h)
      exact square _ uz k kz i iz ki ku iu old (extend k kz ku kg) (extend i iz iu ig)
  have ex := (lift (Z \ B) (fun k hk => (Finset.mem_sdiff.mp hk).1) (fun k hk =>
    ⟨(Finset.mem_sdiff.mp hk).2,
     fun hg => Finset.disjoint_left.mp free hg (Finset.mem_sdiff.mp hk).1⟩)).1
  have e : B ∪ (Z \ B) = Z := by
    ext k
    by_cases h : k ∈ B
    · simp [h, sub h]
    · simp [h]
  simpa only [e] using ex

theorem guarded_packing [Fintype I] (F : Finset I → Bool) (S : Finset J)
    (B G : J → Finset I) (a K d : ℕ) (zero : F ∅ = false)
    (adds : ∀ Z, F Z = false →
      (Finset.univ.filter fun k => k ∉ Z ∧ F (insert k Z) = true).card ≤ a)
    (non : ∀ i ∈ S, (B i).Nonempty)
    (free : ∀ i ∈ S, Disjoint (G i) (B i))
    (cert : ∀ i ∈ S, ∀ Z ⊆ S.biUnion B, B i ⊆ Z → Disjoint (G i) Z → F Z = true)
    (price : ∀ i ∈ S, (B i).card + 2 * (G i).card ≤ K)
    (load : ∀ k, (S.filter fun i => k ∈ B i).card ≤ d) :
    S.card ≤ (K * d) * a := by
  classical
  let c (i j : J) := (B i ∩ B j).card + (G i ∩ B j).card + (G j ∩ B i).card
  have diag (i : J) (hi : i ∈ S) : 0 < c i i := by
    have p := Finset.card_pos.mpr (non i hi)
    simp only [c, Finset.inter_self]
    omega
  have sym (i j : J) : c i j = c j i := by
    dsimp [c]
    rw [Finset.inter_comm (B i) (B j)]
    omega
  have budget (T : Finset J) (ts : T ⊆ S) :
      (∑ i ∈ T, ∑ j ∈ T, c i j) ≤ ∑ _i ∈ T, K * d := by
    have ld (k : I) : (T.filter fun i => k ∈ B i).card ≤ d := by
      refine (Finset.card_le_card ?_).trans (load k)
      intro i hi
      exact Finset.mem_filter.mpr ⟨ts (Finset.mem_filter.mp hi).1,
        (Finset.mem_filter.mp hi).2⟩
    have swap : (∑ i ∈ T, ∑ j ∈ T, (G j ∩ B i).card) =
        ∑ i ∈ T, ∑ j ∈ T, (G i ∩ B j).card := Finset.sum_comm
    calc
      _ = ∑ i ∈ T, ((∑ j ∈ T, (B i ∩ B j).card) +
          (∑ j ∈ T, (G i ∩ B j).card) + (∑ j ∈ T, (G i ∩ B j).card)) := by
        simp only [c, Finset.sum_add_distrib, swap]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        have h₁ := load_sum (B i) T B d ld
        have h₂ := load_sum (G i) T B d ld
        have h₃ := Nat.mul_le_mul_right d (price i (ts hi))
        nlinarith only [h₁, h₂, h₃]
  obtain ⟨A, hAS, size, good⟩ := extract_rows S c (K*d) diag sym budget
  let U := A.biUnion B
  let Q := U.powerset.filter fun Z => F Z = false
  have memQ (Z : Finset I) : Z ∈ Q ↔ Z ⊆ U ∧ F Z = false := by simp [Q]
  have qne : Q.Nonempty := ⟨∅, (memQ _).mpr ⟨Finset.empty_subset _, zero⟩⟩
  obtain ⟨Z, hz, maximal⟩ := Finset.exists_max_image Q Finset.card qne
  obtain ⟨zu, reject⟩ := (memQ Z).mp hz
  have zS : Z ⊆ S.biUnion B := by
    intro k hk
    obtain ⟨j, hj, kb⟩ := Finset.mem_biUnion.mp (zu hk)
    exact Finset.mem_biUnion.mpr ⟨j, hAS hj, kb⟩
  have sensitive (k : I) (ku : k ∈ U) (kz : k ∉ Z) : F (insert k Z) = true := by
    cases h : F (insert k Z) with
    | true => rfl
    | false =>
      have incl : insert k Z ⊆ U := by
        intro l hl
        rcases Finset.mem_insert.mp hl with rfl | hl
        · exact ku
        · exact zu hl
      have bad := maximal _ ((memQ _).mpr ⟨incl, h⟩)
      simp [kz] at bad
  have missing (i : J) (hi : i ∈ A) : ∃ k ∈ B i, k ∉ Z := by
    have clean : Disjoint (G i) U := by
      apply Finset.disjoint_left.mpr
      intro k kg ku
      obtain ⟨j, hj, kb⟩ := Finset.mem_biUnion.mp ku
      by_cases eqn : i = j
      · subst j; exact Finset.disjoint_left.mp (free i (hAS hi)) kg kb
      · have z := good i hi j hj eqn
        have p := Finset.card_pos.mpr
          (show (G i ∩ B j).Nonempty from ⟨k, Finset.mem_inter.mpr ⟨kg, kb⟩⟩)
        dsimp [c] at z
        omega
    by_contra! h
    have accept := cert i (hAS hi) Z zS h (clean.mono_right zu)
    simp [reject] at accept
  choose pick bp outside using missing
  let V := Finset.univ.filter fun k => k ∉ Z ∧ F (insert k Z) = true
  let inj (i : ↥A) : ↥V :=
    ⟨pick i i.property, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      outside i i.property, sensitive _ (Finset.mem_biUnion.mpr
        ⟨i.val, i.property, bp i i.property⟩) (outside i i.property)⟩⟩
  have one : Function.Injective inj := by
    intro i j e
    apply Subtype.ext
    by_contra ne
    have same : pick i i.property = pick j j.property :=
      congrArg Subtype.val e
    have p := Finset.card_pos.mpr (show (B i ∩ B j).Nonempty from
      ⟨pick i i.property, Finset.mem_inter.mpr ⟨bp i i.property, same ▸ bp j j.property⟩⟩)
    have z := good i i.property j j.property ne
    dsimp [c] at z
    omega
  have count : A.card ≤ V.card := by
    simpa using Fintype.card_le_of_injective inj one
  exact size.trans (Nat.mul_le_mul_left _ (count.trans (adds Z reject)))

/-- Freeze `H` at the rejecting origin. If this eliminates every upward square
with three accepting lower corners and a rejecting top, then the packing mass
at congestion `d` is at most `d * (|H| + (2b-1)a)`. No bound on rejecting
repairs, row widths, or the number of failed squares before freezing is needed. -/
theorem defect_packing_bound [Fintype I] (F : Finset I → Bool) (S : Finset J)
    (R : J → Finset I) (H : Finset I) (a b d : ℕ) (zero : F ∅ = false)
    (rows : ∀ i ∈ S, F (R i) = true)
    (load : ∀ k, (S.filter fun i => k ∈ R i).card ≤ d)
    (adds : ∀ Z, F Z = false →
      (Finset.univ.filter fun k => k ∉ Z ∧ F (insert k Z) = true).card ≤ a)
    (exits : ∀ Z, F Z = true →
      (Z.filter fun k => F (Z.erase k) = false).card +
      (Finset.univ.filter fun k => k ∉ Z ∧ F (insert k Z) = false).card ≤ b)
    (square : ∀ (X : Finset I) (i j : I), Disjoint H (insert i (insert j X)) →
      i ≠ j → i ∉ X → j ∉ X → F X = true →
      F (insert i X) = true → F (insert j X) = true →
      F (insert i (insert j X)) = true) :
    S.card ≤ H.card * d + ((2*b-1)*d)*a := by
  classical
  have shrink (V : Finset I) : ∃ B ⊆ V, F V = true →
      F B = true ∧ ∀ k ∈ B, F (B.erase k) = false := by
    by_cases hv : F V = true
    · let Q := V.powerset.filter fun X => F X = true
      have memQ (X : Finset I) : X ∈ Q ↔ X ⊆ V ∧ F X = true := by simp [Q]
      obtain ⟨B, hb, small⟩ := Finset.exists_min_image Q Finset.card
        (show Q.Nonempty from ⟨V, (memQ _).mpr ⟨Finset.Subset.rfl, hv⟩⟩)
      obtain ⟨bv, acc⟩ := (memQ _).mp hb
      refine ⟨B, bv, fun _ => ⟨acc, ?_⟩⟩
      intro k hk
      cases h : F (B.erase k) with
      | false => rfl
      | true =>
        have bad := small _ ((memQ _).mpr ⟨(Finset.erase_subset _ _).trans bv, h⟩)
        have e := Finset.card_erase_of_mem hk
        have p := Finset.card_pos.mpr (show B.Nonempty from ⟨k, hk⟩)
        omega
    · exact ⟨V, Finset.Subset.rfl, fun h => (hv h).elim⟩
  choose B sub ok using fun i : J => shrink (R i)
  have live (i : J) (hi : i ∈ S) := ok i (rows i hi)
  have ld (D : Finset J) (ds : D ⊆ S) (k : I) :
      (D.filter fun i => k ∈ B i).card ≤ d := by
    refine (Finset.card_le_card ?_).trans (load k)
    intro i hi
    obtain ⟨hd, hk⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨ds hd, sub i hk⟩
  let T := S.filter fun i => Disjoint H (B i)
  have tm (i : J) : i ∈ T ↔ i ∈ S ∧ Disjoint H (B i) := by simp [T]
  have ts : T ⊆ S := fun i hi => ((tm i).mp hi).1
  have discarded : (S \ T).card ≤ H.card * d := calc
    _ = ∑ _i ∈ S \ T, (1 : ℕ) := by simp
    _ ≤ ∑ i ∈ S \ T, (H ∩ B i).card := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hs, ht⟩ := Finset.mem_sdiff.mp hi
      by_contra! h
      apply ht
      refine (tm i).mpr ⟨hs, Finset.disjoint_left.mpr ?_⟩
      intro k kh kb
      have p := Finset.card_pos.mpr
        (show (H ∩ B i).Nonempty from ⟨k, Finset.mem_inter.mpr ⟨kh, kb⟩⟩)
      omega
    _ ≤ _ := load_sum H (S \ T) B d (ld _ (by intro i hi; exact (Finset.mem_sdiff.mp hi).1))
  let G (i : J) := Finset.univ.filter fun k => k ∉ B i ∧ F (insert k (B i)) = false
  have gm (i : J) (k : I) : k ∈ G i ↔ k ∉ B i ∧ F (insert k (B i)) = false := by
    simp [G]
  have present (i : J) (hi : i ∈ T) : (B i).Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro e
    have acc := (live i (ts hi)).1
    simp [e, zero] at acc
  have kept : T.card ≤ ((2*b-1)*d)*a := by
    apply guarded_packing F T B G a (2*b-1) d zero adds present
    · intro i _
      exact Finset.disjoint_left.mpr fun k kg kb => ((gm i k).mp kg).1 kb
    · intro i hi Z zU bz free
      have clean : Disjoint H Z := by
        apply Finset.disjoint_left.mpr
        intro k kh kz
        obtain ⟨j, hj, kb⟩ := Finset.mem_biUnion.mp (zU kz)
        exact Finset.disjoint_left.mp ((tm j).mp hj).2 kh kb
      apply upper_face F (B i) (G i) Z bz free (live i (ts hi)).1
      · intro k kb kg
        cases h : F (insert k (B i)) with
        | true => rfl
        | false => exact (kg ((gm i k).mpr ⟨kb, h⟩)).elim
      · intro X xz k kz l lz ne kx lx
        have inz : insert k (insert l X) ⊆ Z := by
          intro t ht
          rcases Finset.mem_insert.mp ht with rfl | ht
          · exact kz
          · rcases Finset.mem_insert.mp ht with rfl | ht
            · exact lz
            · exact xz ht
        exact square X k l (clean.mono_right inz) ne kx lx
    · intro i hi
      obtain ⟨hb, del⟩ := live i (ts hi)
      have eqn : ((B i).filter fun k => F ((B i).erase k) = false) = B i := by
        ext k
        exact ⟨fun h => (Finset.mem_filter.mp h).1,
          fun h => Finset.mem_filter.mpr ⟨h, del k h⟩⟩
      have bd := exits (B i) hb
      change ((B i).filter fun k => F ((B i).erase k) = false).card + (G i).card ≤ b at bd
      rw [eqn] at bd
      have p := Finset.card_pos.mpr (present i hi)
      omega
    · exact ld T ts
  have rem := Finset.card_sdiff_of_subset ts
  have leS := Finset.card_le_card ts
  omega

end GuardedFacePacking



end Problem

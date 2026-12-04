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

namespace PortScale

noncomputable def star {I : Type} [Fintype I]
    (g : (I → Bool) → Bool) (x : I → Bool) : Finset I := by
  classical
  exact Finset.univ.filter fun i => g (flip x {i}) ≠ g x

@[simp] theorem mem_star {I : Type} [Fintype I]
    {g : (I → Bool) → Bool} {x : I → Bool} {i : I} :
    i ∈ star g x ↔ g (flip x {i}) ≠ g x := by
  classical
  simp [star]

theorem composite_star {I : Type} [Fintype I]
    {J : I → Type} [∀ i, Fintype (J i)]
    (g : (I → Bool) → Bool) (h : (i : I) → (J i → Bool) → Bool)
    (x : Sigma J → Bool) :
    star (fun y => g (fun i => h i (fun v => y ⟨i,v⟩))) x ⊆
      (star g (fun i => h i (fun v => x ⟨i,v⟩))).sigma
        (fun i => star (h i) (fun v => x ⟨i,v⟩)) := by
  classical
  rintro ⟨i,u⟩ hu
  let a (j : I) := h j (fun v => x ⟨j,v⟩)
  let b (j : I) := h j (fun v => flip x {⟨i,u⟩} ⟨j,v⟩)
  have diff : g b ≠ g a := mem_star.mp hu
  have off (j : I) (hj : j ≠ i) : b j = a j := by
    apply congrArg (h j)
    funext v
    have ne : (Sigma.mk j v : Sigma J) ≠ ⟨i,u⟩ :=
      fun e => hj (congrArg Sigma.fst e)
    simp [flip, ne]
  have on : b i = h i (flip (fun v => x ⟨i,v⟩) {u}) := by
    apply congrArg (h i)
    funext v
    by_cases hv : v = u
    · subst v
      simp [flip]
    · have ne : (Sigma.mk i v : Sigma J) ≠ ⟨i,u⟩ := by simpa using hv
      simp [flip, ne, hv]
  have hit : b i ≠ a i := by
    intro hi
    apply diff
    apply congrArg g
    funext j
    by_cases hj : j = i
    · subst j
      exact hi
    · exact off j hj
  have eq : b = flip a {i} := by
    funext j
    by_cases hj : j = i
    · subst j
      have aux {v w : Bool} (ne : v ≠ w) : v = !w := by
        cases v <;> cases w <;> simp_all
      simpa [flip] using aux hit
    · simpa [flip, hj] using off j hj
  exact Finset.mem_sigma.mpr
    ⟨mem_star.mpr (fun e => diff ((congrArg g eq).trans e)),
     mem_star.mpr (fun e => hit (on.trans e))⟩

abbrev Site (q : ℕ) := Fin q × Fin q × Fin 3

private def strip {q : ℕ} (x : Site q → Bool) (a : Fin q) :
    Fin q × Fin 3 → Bool := fun j => x (a,j)

private def tag {q : ℕ} (b : Fin q) (j : Fin q × Fin 3) : Bool :=
  decide (j.1 = b)

noncomputable def decode {q : ℕ} (x : Site q → Bool) : Bool := by
  classical
  exact decide (∃ a b : Fin q, strip x a = tag b)

private theorem decode_iff {q : ℕ} {x : Site q → Bool} :
    decode x = true ↔ ∃ a b : Fin q, strip x a = tag b := by
  classical
  simp [decode]

private theorem decode_zero (q : ℕ) : decode (fun _ : Site q => false) = false := by
  cases he : decode (fun _ : Site q => false) with
  | false => rfl
  | true =>
    obtain ⟨a,b,h⟩ := decode_iff.mp he
    have bad := congrFun h (b,0)
    simp [strip, tag] at bad

private def signal {q : ℕ} (ab : Fin q × Fin q) (u : Site q) : Bool :=
  decide (u.1 = ab.1 ∧ u.2.1 = ab.2)

private theorem decode_signal {q : ℕ} (ab : Fin q × Fin q) :
    decode (signal ab) = true := by
  apply decode_iff.mpr
  refine ⟨ab.1, ab.2, ?_⟩
  funext j
  simp [strip, signal, tag]

private theorem strip_other {q : ℕ} (x : Site q → Bool) (a : Fin q)
    (u : Fin q × Fin 3) {d : Fin q} (hd : d ≠ a) :
    strip (flip x {(a,u)}) d = strip x d := by
  funext j
  have ne : (d,j) ≠ (a,u) := fun e => hd (congrArg Prod.fst e)
  simp [strip, flip, ne]

private theorem strip_here {q : ℕ} (x : Site q → Bool) (a : Fin q)
    (u : Fin q × Fin 3) :
    strip (flip x {(a,u)}) a = flip (strip x a) {u} := by
  funext j
  by_cases hj : j = u <;> simp [strip, flip, hj]

private theorem unique_correction {q : ℕ} {x : Fin q × Fin 3 → Bool}
    {u v : Fin q × Fin 3} {b c : Fin q}
    (hu : flip x {u} = tag b) (hv : flip x {v} = tag c) : u = v := by
  have third : ∀ a d : Fin 3, ∃ l : Fin 3, l ≠ a ∧ l ≠ d := by decide
  obtain ⟨l,lu,lv⟩ := third u.2 v.2
  have nu : (b,l) ≠ u := fun e => lu (congrArg Prod.snd e)
  have nv : (b,l) ≠ v := fun e => lv (congrArg Prod.snd e)
  have bc : b = c := by
    by_contra ne
    have h₁ : x (b,l) = true := by
      simpa [flip, tag, nu] using congrFun hu (b,l)
    have h₂ : x (b,l) = false := by
      simpa [flip, tag, nv, ne] using congrFun hv (b,l)
    simp_all
  subst c
  by_contra ne
  have h := congrFun (hu.trans hv.symm) u
  cases hx : x u <;> simp [flip, ne, hx] at h

private theorem decode_cost {q : ℕ} (x : Site q → Bool) :
    (star decode x).card ≤ 3*q := by
  classical
  cases hx : decode x with
  | false =>
    have enter (a : Fin q) (u : Fin q × Fin 3) (hu : (a,u) ∈ star decode x) :
        ∃ b, flip (strip x a) {u} = tag b := by
      have ne := mem_star.mp hu
      have on : decode (flip x {(a,u)}) = true := by
        cases e : decode (flip x {(a,u)}) with
        | false => exact False.elim (ne (e.trans hx.symm))
        | true => rfl
      obtain ⟨d,b,hd⟩ := decode_iff.mp on
      by_cases da : d = a
      · subst d
        exact ⟨b, (strip_here x a u).symm.trans hd⟩
      · rw [strip_other x a u da] at hd
        have bad := decode_iff.mpr ⟨d,b,hd⟩
        simp_all
    have bound : Fintype.card ↥(star decode x) ≤ Fintype.card (Fin q) := by
      apply Fintype.card_le_of_injective (fun t : ↥(star decode x) => t.val.1)
      rintro ⟨⟨a,u⟩,hu⟩ ⟨⟨d,v⟩,hv⟩ he
      change a = d at he
      subst d
      obtain ⟨b,hb⟩ := enter a u hu
      obtain ⟨c,hc⟩ := enter a v hv
      have eq := unique_correction hb hc
      subst v
      rfl
    have small : (star decode x).card ≤ q := by
      simpa only [Fintype.card_coe, Fintype.card_fin] using bound
    omega
  | true =>
    obtain ⟨a,b,hab⟩ := decode_iff.mp hx
    have confined (t : Site q) (ht : t ∈ star decode x) : t.1 = a := by
      by_contra ne
      have keep : decode (flip x {t}) = true :=
        decode_iff.mpr ⟨a,b,(strip_other x t.1 t.2 (Ne.symm ne)).trans hab⟩
      exact (mem_star.mp ht) (keep.trans hx.symm)
    have bound : Fintype.card ↥(star decode x) ≤ Fintype.card (Fin q × Fin 3) := by
      apply Fintype.card_le_of_injective (fun t : ↥(star decode x) => t.val.2)
      intro u v he
      exact Subtype.ext (Prod.ext
        ((confined u.val u.property).trans (confined v.val v.property).symm) he)
    simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm q 3]
      using bound

abbrev Pins {I : Type} (p : I → ℕ) := (i : I) × Site (p i)

noncomputable def plug {I : Type} (p : I → ℕ) (g : (I → Bool) → Bool)
    (x : Pins p → Bool) : Bool :=
  g (fun i => decode (fun v => x ⟨i,v⟩))

theorem homogenize {I K : Type} [Fintype I] [Fintype K]
    (p : I → ℕ) (g : (I → Bool) → Bool) (B : K → I → Bool) (L : ℕ)
    (zero : g (fun _ => false) = false) (wins : ∀ a, g (B a) = true)
    (addr : (i : I) → {a : K // B a i = true} ↪ (Fin (p i) × Fin (p i)))
    (budget : ∀ x, (∑ i ∈ star g x, p i) ≤ L) :
    Fintype.card K ≤ blockSensitivityAt (plug p g) (fun _ => false) ∧
      sensitivity (plug p g) ≤ 3*L := by
  classical
  let w (a : K) (z : Pins p) : Bool :=
    if h : B a z.1 = true then signal (addr z.1 ⟨a,h⟩) z.2 else false
  have win (a : K) : plug p g (w a) = true := by
    have eq : (fun i => decode (fun v : Site (p i) => w a ⟨i,v⟩)) = B a := by
      funext i
      by_cases e : B a i = true
      · simpa only [w, dif_pos e] using ((decode_signal (addr i ⟨a,e⟩)).trans e.symm)
      · have ef : B a i = false := by cases he : B a i <;> simp_all
        simpa only [w, dif_neg e, decode_zero] using ef.symm
    exact (congrArg g eq).trans (wins a)
  have z0 : plug p g (fun _ => false) = false := by
    simpa only [plug, decode_zero] using zero
  let E (a : K) : Finset (Pins p) := Finset.univ.filter fun z => w a z = true
  have ev (a : K) : plug p g (flip (fun _ => false) (E a)) = true := by
    have eq : flip (fun _ => false) (E a) = w a := by
      funext z
      cases h : w a z <;> simp [flip, E, h]
    rw [eq]
    exact win a
  have enon (a : K) : (E a).Nonempty := by
    by_contra hn
    have he : E a = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    have ee : flip (fun _ : Pins p => false) ∅ = (fun _ => false) := by
      funext j
      simp [flip]
    simpa only [he, ee, z0, Bool.false_eq_true] using ev a
  have alone {a c : K} {z : Pins p} (ha : z ∈ E a) (hc : z ∈ E c) : a = c := by
    obtain ⟨i,u⟩ := z
    have h₁ : w a ⟨i,u⟩ = true := (Finset.mem_filter.mp ha).2
    have h₂ : w c ⟨i,u⟩ = true := (Finset.mem_filter.mp hc).2
    by_cases ea : B a i = true
    · by_cases ec : B c i = true
      · have aa : u.1 = (addr i ⟨a,ea⟩).1 ∧ u.2.1 = (addr i ⟨a,ea⟩).2 := by
          simpa [w, ea, signal] using h₁
        have cc : u.1 = (addr i ⟨c,ec⟩).1 ∧ u.2.1 = (addr i ⟨c,ec⟩).2 := by
          simpa [w, ec, signal] using h₂
        have eq := (addr i).injective
          (Prod.ext (aa.1.symm.trans cc.1) (aa.2.symm.trans cc.2))
        exact congrArg Subtype.val eq
      · simp [w, ec] at h₂
    · simp [w, ea] at h₁
  constructor
  · let F := Finset.univ.image E
    have inj : Function.Injective E := by
      intro a c eq
      obtain ⟨i,hi⟩ := enon a
      exact alone hi (eq ▸ hi)
    have card : F.card = Fintype.card K := by
      dsimp only [F]
      rw [Finset.card_image_of_injective _ inj, Finset.card_univ]
    have sep : ∀ A ∈ F, ∀ D ∈ F, A ≠ D → Disjoint A D := by
      intro A hA D hD ne
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hD
      exact Finset.disjoint_left.mpr fun _ ha hc => ne (congrArg E (alone ha hc))
    have valid : ∀ A ∈ F, A.Nonempty ∧
        plug p g (flip (fun _ => false) A) ≠ plug p g (fun _ => false) := by
      intro A hA
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hA
      exact ⟨enon a, by rw [ev a, z0]; decide⟩
    rw [← card]
    unfold blockSensitivityAt
    apply Finset.le_sup_of_le (Finset.mem_univ F)
    simp only [if_pos (And.intro sep valid), le_refl]
  · unfold sensitivity
    apply Finset.sup_le
    intro x _
    let y (i : I) := decode (fun v : Site (p i) => x ⟨i,v⟩)
    let T (i : I) := star decode (fun v : Site (p i) => x ⟨i,v⟩)
    have sub : star (plug p g) x ⊆ (star g y).sigma T :=
      composite_star g (fun i => @decode (p i)) x
    change (star (plug p g) x).card ≤ 3*L
    calc
      _ ≤ ((star g y).sigma T).card := Finset.card_le_card sub
      _ = ∑ i ∈ star g y, (T i).card := by simp only [Finset.card_sigma]
      _ ≤ ∑ i ∈ star g y, 3*p i :=
        Finset.sum_le_sum fun i _ => decode_cost (fun v : Site (p i) => x ⟨i,v⟩)
      _ = 3 * ∑ i ∈ star g y, p i := (Finset.mul_sum ..).symm
      _ ≤ 3*L := Nat.mul_le_mul_left 3 (budget y)

structure Gate where
  I : Type
  K : Type
  [instI : Fintype I]
  [instK : Fintype K]
  p : I → ℕ
  g : (I → Bool) → Bool
  B : K → I → Bool
  L : ℕ
  zero : g (fun _ => false) = false
  wins : ∀ a, g (B a) = true
  addr : (i : I) → {a : K // B a i = true} ↪ (Fin (p i) × Fin (p i))
  budget : ∀ x, (∑ i ∈ star g x, p i) ≤ L

attribute [instance] Gate.instI Gate.instK

private def crossSlots {m n : ℕ} :
    (Fin m × Fin m) × (Fin n × Fin n) ↪ Fin (m*n) × Fin (m*n) where
  toFun z := (finProdFinEquiv (z.1.1,z.2.1), finProdFinEquiv (z.1.2,z.2.2))
  inj' := by
    rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨a',b'⟩,⟨c',d'⟩⟩ e
    have h₁ : (a,c) = (a',c') := finProdFinEquiv.injective (congrArg Prod.fst e)
    have h₂ : (b,d) = (b',d') := finProdFinEquiv.injective (congrArg Prod.snd e)
    cases h₁
    cases h₂
    rfl

private def productAddr (S T : Gate) (i : S.I) (j : T.I) :
    {a : S.K × T.K // (S.B a.1 i && T.B a.2 j) = true} ↪
      Fin (S.p i * T.p j) × Fin (S.p i * T.p j) := by
  let split (a : {a : S.K × T.K // (S.B a.1 i && T.B a.2 j) = true}) :
      {b : S.K // S.B b i = true} × {c : T.K // T.B c j = true} := by
    have h : S.B a.val.1 i = true ∧ T.B a.val.2 j = true := by
      simpa using a.property
    exact (⟨a.val.1,h.1⟩,⟨a.val.2,h.2⟩)
  refine Function.Embedding.trans ⟨fun a => (S.addr i (split a).1,T.addr j (split a).2), ?_⟩
    crossSlots
  intro a b eq
  have l := (S.addr i).injective (congrArg Prod.fst eq)
  have r := (T.addr j).injective (congrArg Prod.snd eq)
  exact Subtype.ext (Prod.ext (congrArg Subtype.val l) (congrArg Subtype.val r))

noncomputable def tensor (S T : Gate) : Gate := by
  classical
  refine {
    I := Sigma (fun _ : S.I => T.I)
    K := S.K × T.K
    p := fun z => S.p z.1 * T.p z.2
    g := fun x => S.g (fun i => T.g (fun j => x ⟨i,j⟩))
    B := fun a z => S.B a.1 z.1 && T.B a.2 z.2
    L := S.L * T.L
    zero := ?_
    wins := ?_
    addr := fun z => productAddr S T z.1 z.2
    budget := ?_ }
  · simp only [T.zero, S.zero]
  · intro a
    have eq : (fun i => T.g (fun j => S.B a.1 i && T.B a.2 j)) = S.B a.1 := by
      funext i
      cases e : S.B a.1 i
      · simpa using T.zero
      · simpa using T.wins a.2
    exact (congrArg S.g eq).trans (S.wins a.1)
  · intro x
    let y (i : S.I) := T.g (fun j => x ⟨i,j⟩)
    let U (i : S.I) := star T.g (fun j => x ⟨i,j⟩)
    have sub := composite_star (J := fun _ : S.I => T.I) S.g (fun _ => T.g) x
    calc
      _ ≤ ∑ z ∈ (star S.g y).sigma U, S.p z.1 * T.p z.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
      _ = ∑ i ∈ star S.g y, S.p i * (∑ j ∈ U i, T.p j) := by
        simp only [Finset.mul_sum]
        apply Finset.sum_sigma
      _ ≤ ∑ i ∈ star S.g y, S.p i * T.L :=
        Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (T.budget _)
      _ = (∑ i ∈ star S.g y, S.p i) * T.L := (Finset.sum_mul ..).symm
      _ ≤ S.L * T.L := Nat.mul_le_mul_right _ (S.budget y)

private abbrev count (S : Gate) := Fintype.card S.K

private theorem tensor_power (S : Gate) (k : ℕ) :
    ∃ T : Gate, count T = count S ^ (k+1) ∧ T.L = S.L ^ (k+1) := by
  induction k with
  | zero => exact ⟨S, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨T,ht,hl⟩ := ih
    refine ⟨tensor S T, ?_, ?_⟩
    · change Fintype.card (S.K × T.K) = _
      rw [Fintype.card_prod]
      exact (congrArg (count S * ·) ht).trans (pow_succ' (count S) (k+1)).symm
    · exact (congrArg (S.L * ·) hl).trans (pow_succ' S.L (k+1)).symm

private theorem general_bound {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) (C : ℝ) (hC : 0 ≤ C)
    (ub : ∀ n : ℕ, ∀ g : (Fin n → Bool) → Bool,
      (blockSensitivity g : ℝ) ≤ C * (sensitivity g : ℝ)^2) :
    (blockSensitivityAt f x : ℝ) ≤ C * (sensitivity f : ℝ)^2 := by
  classical
  let e := Fintype.equivFin I
  let g (z : Fin (Fintype.card I) → Bool) := f (z ∘ e)
  let y := x ∘ e.symm
  have mem (A : Finset I) (i : I) : e i ∈ A.map e.toEmbedding ↔ i ∈ A := by
    constructor
    · intro hi
      obtain ⟨u,hu,he⟩ := Finset.mem_map.mp hi
      exact e.injective he ▸ hu
    · intro hi
      exact Finset.mem_map.mpr ⟨i,hi,rfl⟩
  have inj : Function.Injective (Finset.map e.toEmbedding) := by
    intro A D eq
    ext i
    rw [← mem A i, eq, mem]
  have orig : g y = f x := by simp [g, y, Function.comp_def]
  have atmap (A : Finset I) : g (flip y (A.map e.toEmbedding)) = f (flip x A) := by
    apply congrArg f
    funext i
    simp only [Function.comp_apply, flip, mem, y, e.symm_apply_apply]
  have bs : blockSensitivityAt f x ≤ blockSensitivityAt g y := by
    unfold blockSensitivityAt
    apply Finset.sup_le
    intro W _
    split
    next h =>
      let Z := W.image (Finset.map e.toEmbedding)
      have sep : ∀ A ∈ Z, ∀ D ∈ Z, A ≠ D → Disjoint A D := by
        intro A hA D hD ne
        obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hD
        have hd := h.1 U hU V hV (fun he => ne (congrArg _ he))
        apply Finset.disjoint_left.mpr
        intro j hj hk
        obtain ⟨i,rfl⟩ := e.surjective j
        exact Finset.disjoint_left.mp hd ((mem U i).mp hj) ((mem V i).mp hk)
      have good : ∀ A ∈ Z, A.Nonempty ∧ g (flip y A) ≠ g y := by
        intro A hA
        obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨hn,hs⟩ := h.2 U hU
        obtain ⟨i,hi⟩ := hn
        exact ⟨⟨e i,(mem U i).mpr hi⟩, by simpa only [atmap, orig] using hs⟩
      apply Finset.le_sup_of_le (Finset.mem_univ Z)
      rw [if_pos ⟨sep,good⟩]
      exact (Finset.card_image_of_injective W inj).ge
    next => exact Nat.zero_le _
  have ss : sensitivity g ≤ sensitivity f := by
    unfold sensitivity
    apply Finset.sup_le
    intro z _
    have single (i : I) : flip z {e i} ∘ e = flip (z ∘ e) {i} := by
      funext j
      by_cases hj : j = i
      · subst j; simp [flip]
      · have ne : e j ≠ e i := fun h => hj (e.injective h)
        simp [flip, hj, ne]
    have sub : star g z ⊆ (star f (z ∘ e)).map e.toEmbedding := by
      intro j hj
      obtain ⟨i,rfl⟩ := e.surjective j
      apply (mem _ i).mpr
      apply mem_star.mpr
      have hi := mem_star.mp hj
      change f (flip z {e i} ∘ e) ≠ f (z ∘ e) at hi
      rwa [single] at hi
    calc
      sensitivityAt g z = (star g z).card := rfl
      _ ≤ ((star f (z ∘ e)).map e.toEmbedding).card := Finset.card_le_card sub
      _ = sensitivityAt f (z ∘ e) := Finset.card_map ..
      _ ≤ _ := Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ _)
  have hs : blockSensitivityAt f x ≤ blockSensitivity g := by
    apply bs.trans
    unfold blockSensitivity
    apply Finset.le_sup (f := blockSensitivityAt g)
    simp
  calc
    _ ≤ (blockSensitivity g : ℝ) := by exact_mod_cast hs
    _ ≤ C * (sensitivity g : ℝ)^2 := ub _ g
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast ss) 2) hC

theorem notP_of_gate (S : Gate) (gap : S.L^2 < Fintype.card S.K) : ¬ P := by
  rintro ⟨C,hC⟩
  let D := max C 1
  have d1 : 1 ≤ D := le_max_right _ _
  have d0 : 0 ≤ D := by linarith
  have ub (n : ℕ) (g : (Fin n → Bool) → Bool) :
      (blockSensitivity g : ℝ) ≤ D*(sensitivity g : ℝ)^2 :=
    (hC n g).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have allG (T : Gate) : (count T : ℝ) ≤ 9*D*(T.L : ℝ)^2 := by
    let f := plug T.p T.g
    have hh := homogenize T.p T.g T.B T.L T.zero T.wins T.addr T.budget
    have hs : (sensitivity f : ℝ) ≤ 3*(T.L : ℝ) := by exact_mod_cast hh.2
    calc
      _ ≤ (blockSensitivityAt f (fun _ => false) : ℝ) := by exact_mod_cast hh.1
      _ ≤ D*(sensitivity f : ℝ)^2 := general_bound f _ D d0 ub
      _ ≤ D*(3*(T.L : ℝ))^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hs 2) d0
      _ = _ := by ring
  have powers (n : ℕ) : (count S : ℝ)^n ≤ 9*D*((S.L : ℝ)^2)^n := by
    cases n with
    | zero => simp only [pow_zero, mul_one]; linarith
    | succ k =>
      obtain ⟨T,ht,hl⟩ := tensor_power S k
      have h := allG T
      rw [ht, hl] at h
      simpa only [Nat.cast_pow, ← pow_mul, Nat.mul_comm 2 (k+1)] using h
  have gt : (S.L : ℝ)^2 < (count S : ℝ) := by exact_mod_cast gap
  by_cases hz : (S.L : ℝ)^2 = 0
  · have h := powers 1
    rw [pow_one, pow_one, hz, mul_zero] at h
    linarith
  have hp : 0 < (S.L : ℝ)^2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hz)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (9*D) ((one_lt_div hp).mpr gt)
  rw [div_pow] at hn
  exact (not_lt_of_ge (powers n)) ((lt_div_iff₀ (pow_pos hp n)).mp hn)

private noncomputable def embedCard {α β : Type} [Fintype α] [Fintype β]
    (h : Fintype.card α ≤ Fintype.card β) : α ↪ β := by
  let f (i : Fin (Fintype.card α)) : Fin (Fintype.card β) :=
    ⟨i.val, lt_of_lt_of_le i.isLt h⟩
  have hf : Function.Injective f := by
    intro i j he
    exact Fin.ext (congrArg (fun z : Fin (Fintype.card β) => z.val) he)
  exact (Fintype.equivFin α).toEmbedding.trans
    ((⟨f,hf⟩ : Fin (Fintype.card α) ↪ Fin (Fintype.card β)).trans
      (Fintype.equivFin β).symm.toEmbedding)

theorem notP_of_square_load {I K : Type} [Fintype I] [Fintype K]
    (g : (I → Bool) → Bool) (B : K → I → Bool) (p : I → ℝ) (w : K → ℝ) (L : ℝ)
    (zero : g (fun _ => false) = false) (wins : ∀ a, g (B a) = true)
    (hp : ∀ i, 0 ≤ p i) (hw : ∀ a, 0 ≤ w a) (hL : 0 ≤ L)
    (load : ∀ i, (∑ a : {a : K // B a i = true}, w a.val) ≤ (p i)^2)
    (budget : ∀ x, (∑ i ∈ star g x, p i) ≤ L)
    (gap : L^2 < ∑ a, w a) : ¬ P := by
  classical
  let M := ∑ a, w a
  let b : ℝ := (Fintype.card I : ℝ) + 1
  let k : ℝ := Fintype.card K
  have delta : 0 < M - L^2 := sub_pos.mpr gap
  obtain ⟨N,hN⟩ := exists_nat_gt
    (max (1 : ℝ) ((k + b^2 + 2*L*b)/(M-L^2)))
  have d1 : (1 : ℝ) ≤ N := ((le_max_left _ _).trans_lt hN).le
  have dp : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one d1
  have slope : k + b^2 + 2*L*b < (N : ℝ)*(M-L^2) :=
    (div_lt_iff₀ delta).mp ((le_max_right _ _).trans_lt hN)
  have kb : 0 ≤ k + b^2 := add_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have big : ((N : ℝ)*L+b)^2 + k < (N : ℝ)^2*M := by
    nlinarith only [mul_lt_mul_of_pos_left slope dp, mul_le_mul_of_nonneg_right d1 kb]
  let m (a : K) := ⌊(N : ℝ)^2*w a⌋₊
  let c (i : I) := ⌊(N : ℝ)*p i⌋₊ + 1
  let H := ⌊(N : ℝ)*L⌋₊ + 1 + Fintype.card I
  have mlo (a : K) : (m a : ℝ) ≤ (N : ℝ)^2*w a :=
    Nat.floor_le (mul_nonneg (sq_nonneg _) (hw a))
  have mhi (a : K) : (N : ℝ)^2*w a ≤ (m a : ℝ)+1 := (Nat.lt_floor_add_one _).le
  have clo (i : I) : (N : ℝ)*p i ≤ (c i : ℝ) := by
    simpa only [c, Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one ((N : ℝ)*p i)).le
  have chi (i : I) : (c i : ℝ) ≤ (N : ℝ)*p i+1 := by
    simp only [c, Nat.cast_add, Nat.cast_one]
    linarith only [Nat.floor_le (mul_nonneg dp.le (hp i))]
  have Hlo : (N : ℝ)*L+(Fintype.card I : ℝ) ≤ (H : ℝ) := by
    simp only [H, Nat.cast_add, Nat.cast_one]
    linarith only [Nat.lt_floor_add_one ((N : ℝ)*L)]
  have Hhi : (H : ℝ) ≤ (N : ℝ)*L+b := by
    simp only [H, b, Nat.cast_add, Nat.cast_one]
    linarith only [Nat.floor_le (mul_nonneg dp.le hL)]
  have countLo : (N : ℝ)^2*M ≤ (∑ a, (m a : ℝ))+k := by
    calc
      _ = ∑ a, (N : ℝ)^2*w a := Finset.mul_sum ..
      _ ≤ ∑ a, ((m a : ℝ)+1) := Finset.sum_le_sum fun a _ => mhi a
      _ = _ := by simp [k, Finset.sum_add_distrib]
  have loads (i : I) : (∑ a : {a : K // B a i = true}, m a.val) ≤ c i*c i := by
    have r : (∑ a : {a : K // B a i = true}, (m a.val : ℝ)) ≤ (c i : ℝ)*(c i : ℝ) := by
      calc
        _ ≤ ∑ a : {a : K // B a i = true}, (N : ℝ)^2*w a.val :=
          Finset.sum_le_sum fun a _ => mlo a.val
        _ = (N : ℝ)^2 * ∑ a : {a : K // B a i = true}, w a.val := (Finset.mul_sum ..).symm
        _ ≤ (N : ℝ)^2*(p i)^2 := mul_le_mul_of_nonneg_left (load i) (sq_nonneg _)
        _ = ((N : ℝ)*p i)^2 := by ring
        _ ≤ (c i : ℝ)^2 := pow_le_pow_left₀ (mul_nonneg dp.le (hp i)) (clo i) 2
        _ = _ := sq _
    exact_mod_cast r
  have budgets (x : I → Bool) : (∑ i ∈ star g x, c i) ≤ H := by
    have r : (∑ i ∈ star g x, (c i : ℝ)) ≤ (H : ℝ) := by
      calc
        _ ≤ ∑ i ∈ star g x, ((N : ℝ)*p i+1) := Finset.sum_le_sum fun i _ => chi i
        _ = (N : ℝ)*(∑ i ∈ star g x, p i)+((star g x).card : ℝ) := by
          simp [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ (N : ℝ)*L+(Fintype.card I : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left (budget x) dp.le)
            (by exact_mod_cast Finset.card_le_univ (star g x))
        _ ≤ _ := Hlo
    exact_mod_cast r
  let Pop := (a : K) × Fin (m a)
  let word (z : Pop) := B z.1
  let addr (i : I) : {z : Pop // word z i = true} ↪ Fin (c i) × Fin (c i) := by
    apply embedCard
    let unpack (z : {a : Pop // word a i = true}) :
        (a : {a : K // B a i = true}) × Fin (m a.val) :=
      ⟨⟨z.val.1,z.property⟩,z.val.2⟩
    let pack (z : (a : {a : K // B a i = true}) × Fin (m a.val)) : Pop :=
      ⟨z.1.val,z.2⟩
    have inj : Function.Injective unpack := fun _ _ h => Subtype.ext (congrArg pack h)
    calc
      _ ≤ _ := Fintype.card_le_of_injective unpack inj
      _ = ∑ a : {a : K // B a i = true}, m a.val := by
        simp only [Fintype.card_sigma, Fintype.card_fin]
      _ ≤ c i*c i := loads i
      _ = _ := by simp only [Fintype.card_prod, Fintype.card_fin]
  let S : Gate := {
    I := I, K := Pop, p := c, g := g, B := word, L := H,
    zero := zero, wins := fun a => wins a.1, addr := addr, budget := budgets }
  apply notP_of_gate S
  change H^2 < Fintype.card ((a : K) × Fin (m a))
  simp only [Fintype.card_sigma, Fintype.card_fin]
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg H : (0 : ℝ) ≤ H) Hhi 2
  have hg : (H : ℝ)^2 < ∑ a, (m a : ℝ) := by linarith only [hsq, big, countLo]
  exact_mod_cast hg

/-- Only the truth table and a law on its accepting words need to be supplied:
the coordinate prices are the square roots of the one-bit marginals. -/
theorem notP_of_accepting_law {I K : Type} [Fintype I] [Fintype K]
    (g : (I → Bool) → Bool) (B : K → I → Bool) (w : K → ℝ)
    (zero : g (fun _ => false) = false) (wins : ∀ a, g (B a) = true)
    (hw : ∀ a, 0 ≤ w a) (total : ∑ a, w a = 1)
    (small : ∀ x, (∑ i ∈ star g x,
      Real.sqrt (∑ a : {a : K // B a i = true}, w a.val)) < 1) : ¬ P := by
  classical
  let p (i : I) := Real.sqrt (∑ a : {a : K // B a i = true}, w a.val)
  let score (x : I → Bool) := ∑ i ∈ star g x, p i
  obtain ⟨x, _, hmax⟩ := (Finset.univ : Finset (I → Bool)).exists_max_image
    score ⟨fun _ => false, Finset.mem_univ _⟩
  have hn : 0 ≤ score x := Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
  have hx : score x < 1 := small x
  apply notP_of_square_load g B p w (score x) zero wins
    (fun i => Real.sqrt_nonneg _) hw hn
  · intro i
    have h : 0 ≤ ∑ a : {a : K // B a i = true}, w a.val :=
      Finset.sum_nonneg fun a _ => hw a.val
    exact (Real.sq_sqrt h).ge
  · intro y
    exact hmax y (Finset.mem_univ _)
  · rw [total]
    nlinarith only [mul_pos (sub_pos.mpr hx) (show 0 < 1 + score x by linarith only [hn])]

end PortScale



end Problem

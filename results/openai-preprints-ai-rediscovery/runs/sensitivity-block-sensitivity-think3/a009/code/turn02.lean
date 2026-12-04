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

namespace GuardPrincipal

variable {I : Type} [DecidableEq I] {F : Finset I → Prop}

def RejectBudget (F : Finset I → Prop) : Prop :=
  ∀ A U D : Finset I, ¬ F A →
    (∀ i ∈ U, i ∉ A ∧ F (insert i A)) →
    (∀ i ∈ D, i ∈ A ∧ F (A.erase i)) →
    U.card + 2 * D.card ≤ 3

private theorem join_square (cap : RejectBudget F) (A : Finset I)
    {i j : I} (ne : i ≠ j) (fi : F (insert i A)) (fj : F (insert j A)) :
    F (insert i (insert j A)) := by
  classical
  by_cases hi : i ∈ A
  · have h : i ∈ insert j A := Finset.mem_insert_of_mem hi
    simpa only [Finset.insert_eq_of_mem h] using fj
  by_cases hj : j ∈ A
  · simpa only [Finset.insert_eq_of_mem hj] using fi
  by_contra hn
  have ei : (insert i (insert j A)).erase i = insert j A :=
    Finset.erase_insert (by simp [ne, hi])
  have ej : (insert i (insert j A)).erase j = insert i A := by
    rw [Finset.insert_comm i j]
    exact Finset.erase_insert (by simp [ne.symm, hj])
  have cost := cap (insert i (insert j A)) ∅ {i,j} hn (by simp) (by
    intro k hk
    rcases Finset.mem_insert.mp hk with h | h
    · subst k
      exact ⟨by simp, by rwa [ei]⟩
    · have e := Finset.mem_singleton.mp h
      subst k
      exact ⟨by simp, by rwa [ej]⟩)
  simp [ne] at cost

private theorem fill (cap : RejectBudget F) (D X : Finset I)
    (base : F X) (ones : ∀ i ∈ D, F (insert i X)) : F (D ∪ X) := by
  classical
  induction D using Finset.induction_on generalizing X with
  | empty => simpa using base
  | @insert i D hi ih =>
    have e : insert i D ∪ X = D ∪ insert i X := by
      ext k
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    rw [e]
    apply ih (insert i X) (ones i (Finset.mem_insert_self _ _))
    intro j hj
    exact join_square cap X (fun h => hi (h ▸ hj))
      (ones j (Finset.mem_insert_of_mem hj)) (ones i (Finset.mem_insert_self _ _))

theorem spoiled_slice_is_principal (cap : RejectBudget F)
    (X K : Finset I) (b : I) (sep : Disjoint X K)
    (bx : b ∉ X) (bk : b ∉ K) (fx : F X) (spoiled : ¬ F (insert b X))
    (clean : ∀ i ∈ K, F (insert i X)) :
    (∀ D ⊆ K, ¬ F (insert b (D ∪ X))) ∨
      ∃ R ⊆ K, R.Nonempty ∧
        ∀ D ⊆ K, (F (insert b (D ∪ X)) ↔ R ⊆ D) := by
  classical
  let V (D : Finset I) := insert b (D ∪ X)
  let G (D : Finset I) := F (V D)
  have lower (D : Finset I) (dk : D ⊆ K) : F (D ∪ X) :=
    fill cap D X fx (fun i hi => clean i (dk hi))
  have lift {D E : Finset I} (de : D ⊆ E) (ek : E ⊆ K) (gd : G D) : G E := by
    have neighbors (i : I) (hi : i ∈ E) : F (insert i (V D)) := by
      have sub : insert i D ⊆ K := by
        intro k hk
        rcases Finset.mem_insert.mp hk with h | h
        · subst k
          exact ek hi
        · exact ek (de h)
      have e : insert i (D ∪ X) = insert i D ∪ X := by
        ext k
        simp only [Finset.mem_insert, Finset.mem_union]
        tauto
      apply join_square cap (D ∪ X) (i := i) (j := b)
      · intro h
        exact bk (h ▸ ek hi)
      · rw [e]
        exact lower _ sub
      · exact gd
    have h := fill cap E (V D) gd neighbors
    have e : E ∪ V D = V E := by
      ext k
      have sub : k ∈ D → k ∈ E := fun hk => de hk
      simp only [V, Finset.mem_insert, Finset.mem_union]
      tauto
    change F (V E)
    rw [← e]
    exact h
  have one (D U : Finset I) (dk : D ⊆ K) (nd : ¬ G D)
      (fresh : ∀ i ∈ U, i ∈ K ∧ i ∉ D)
      (up : ∀ i ∈ U, G (insert i D)) : U.card ≤ 1 := by
    have bd : b ∉ D := fun h => bk (dk h)
    have be : (V D).erase b = D ∪ X :=
      Finset.erase_insert (by simp [bd, bx])
    have cost := cap (V D) U {b} nd (by
      intro i hi
      obtain ⟨ik, id'⟩ := fresh i hi
      have ib : i ≠ b := fun h => bk (h ▸ ik)
      have ix : i ∉ X := fun h => Finset.disjoint_left.mp sep h ik
      refine ⟨by simp [V, ib, id', ix], ?_⟩
      have e : insert i (V D) = V (insert i D) := by
        ext k
        simp only [V, Finset.mem_insert, Finset.mem_union]
        tauto
      rw [e]
      exact up i hi) (by
        intro i hi
        have h := Finset.mem_singleton.mp hi
        subst i
        exact ⟨by simp [V], by rw [be]; exact lower D dk⟩)
    simp only [Finset.card_singleton] at cost
    omega
  by_cases top : G K
  · right
    let R := K.filter fun i => ¬ G (K.erase i)
    have characterize (D : Finset I) (dk : D ⊆ K) : G D ↔ R ⊆ D := by
      constructor
      · intro gd i hi
        by_contra ni
        have sub : D ⊆ K.erase i := by
          intro j hj
          exact Finset.mem_erase.mpr ⟨fun h => ni (h ▸ hj), dk hj⟩
        exact (Finset.mem_filter.mp hi).2 (lift sub (Finset.erase_subset _ _) gd)
      · intro rd
        by_contra nd
        let candidates := K.powerset.filter fun M => D ⊆ M ∧ ¬ G M
        have start : D ∈ candidates :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr dk, Finset.Subset.rfl, nd⟩
        obtain ⟨M, hm, largest⟩ :=
          Finset.exists_max_image candidates (fun A => A.card) ⟨D, start⟩
        have mk := Finset.mem_powerset.mp (Finset.mem_filter.mp hm).1
        obtain ⟨dm, nm⟩ := (Finset.mem_filter.mp hm).2
        have grow (i : I) (hi : i ∈ K \ M) : G (insert i M) := by
          obtain ⟨ik, im⟩ := Finset.mem_sdiff.mp hi
          by_contra no
          have ins : insert i M ⊆ K := by
            intro j hj
            rcases Finset.mem_insert.mp hj with h | h
            · subst j
              exact ik
            · exact mk h
          have eligible : insert i M ∈ candidates := Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr ins, (fun _ hj => Finset.mem_insert_of_mem (dm hj)), no⟩
          have bad := largest (insert i M) eligible
          simpa [im] using bad
        have small := one M (K \ M) mk nm (fun _ hi => Finset.mem_sdiff.mp hi) grow
        have nonempty : (K \ M).Nonempty := by
          by_contra empty
          have km : K ⊆ M := by
            intro i hi
            by_contra h
            exact empty ⟨i, Finset.mem_sdiff.mpr ⟨hi,h⟩⟩
          exact nm ((Finset.Subset.antisymm km mk) ▸ top)
        have pos := Finset.card_pos.mpr nonempty
        obtain ⟨i, eqi⟩ := Finset.card_eq_one.mp (show (K \ M).card = 1 by omega)
        have hi : i ∈ K \ M := by rw [eqi]; simp
        obtain ⟨ik, im⟩ := Finset.mem_sdiff.mp hi
        have erase : K.erase i = M := by
          ext j
          constructor
          · intro hj
            by_contra nj
            have m : j ∈ K \ M :=
              Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hj).2,nj⟩
            rw [eqi] at m
            exact (Finset.mem_erase.mp hj).1 (Finset.mem_singleton.mp m)
          · intro hj
            exact Finset.mem_erase.mpr ⟨fun h => im (h ▸ hj), mk hj⟩
        have ir : i ∈ R := Finset.mem_filter.mpr ⟨ik, by simpa [erase] using nm⟩
        exact im (dm (rd ir))
    refine ⟨R, Finset.filter_subset _ _, ?_, characterize⟩
    by_contra empty
    have r0 : R ⊆ ∅ := by
      intro i hi
      exact (empty ⟨i,hi⟩).elim
    have g0 := (characterize ∅ (Finset.empty_subset _)).mpr r0
    exact spoiled (by simpa [G, V] using g0)
  · exact Or.inl (fun _ dk gd => top (lift dk Finset.Subset.rfl gd))

/-- With two accepting singleton sheets, deleting at most one more clean
coordinate leaves a wholly rejecting face. Thus at budget `(3,2)` the two
singletons, their at most eight guards, and at most one further coordinate
suffice to hit every accepting block. -/
theorem two_sheet_core (cap : RejectBudget F) (S K : Finset I)
    (sc : S.card = 2) (sep : Disjoint S K) (zero : ¬ F ∅)
    (sheet : ∀ D ⊆ K, ∀ i ∈ S, F (insert i D)) :
    ∃ M ⊆ K, (K \ M).card ≤ 1 ∧ ∀ D ⊆ M, ¬ F D := by
  classical
  let candidates := K.powerset.filter fun A => ¬ F A
  have hz : ∅ ∈ candidates :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), zero⟩
  obtain ⟨M, hm, largest⟩ :=
    Finset.exists_max_image candidates (fun A => A.card) ⟨∅, hz⟩
  have mk := Finset.mem_powerset.mp (Finset.mem_filter.mp hm).1
  have nm := (Finset.mem_filter.mp hm).2
  have grow (i : I) (ik : i ∈ K) (im : i ∉ M) : F (insert i M) := by
    by_contra no
    have sub : insert i M ⊆ K := by
      intro j hj
      rcases Finset.mem_insert.mp hj with h | h
      · subst j
        exact ik
      · exact mk h
    have eligible : insert i M ∈ candidates :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr sub, no⟩
    have bad := largest (insert i M) eligible
    simpa [im] using bad
  have sd : Disjoint S (K \ M) := by
    apply Finset.disjoint_left.mpr
    intro i hs hd
    exact Finset.disjoint_left.mp sep hs (Finset.mem_sdiff.mp hd).1
  have cost := cap M (S ∪ (K \ M)) ∅ nm (by
    intro i hi
    rcases Finset.mem_union.mp hi with hs | hd
    · exact ⟨fun h => Finset.disjoint_left.mp sep hs (mk h), sheet M mk i hs⟩
    · obtain ⟨ik, im⟩ := Finset.mem_sdiff.mp hd
      exact ⟨im, grow i ik im⟩) (by simp)
  rw [Finset.card_union_of_disjoint sd, sc] at cost
  simp only [Finset.card_empty, mul_zero, add_zero] at cost
  refine ⟨M, mk, by omega, ?_⟩
  intro D dm fd
  have neighbors (i : I) (hi : i ∈ M) : F (insert i D) := by
    by_cases id' : i ∈ D
    · simpa only [Finset.insert_eq_of_mem id'] using fd
    by_contra no
    have sub : insert i D ⊆ K := by
      intro j hj
      rcases Finset.mem_insert.mp hj with h | h
      · subst j
        exact mk hi
      · exact mk (dm h)
    have bad := cap (insert i D) S {i} no (by
      intro j hj
      exact ⟨fun h => Finset.disjoint_left.mp sep hj (sub h),
        sheet (insert i D) sub j hj⟩) (by
      intro j hj
      have e := Finset.mem_singleton.mp hj
      subst j
      exact ⟨Finset.mem_insert_self _ _, by rwa [Finset.erase_insert id']⟩)
    rw [sc, Finset.card_singleton] at bad
    omega
  have full := fill cap M D fd neighbors
  rwa [Finset.union_eq_left.mpr dm] at full

end GuardPrincipal



end Problem

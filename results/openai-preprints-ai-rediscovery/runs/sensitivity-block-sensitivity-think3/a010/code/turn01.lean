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

namespace PeakSheets

variable {I : Type} [Fintype I] [DecidableEq I]

def up (f : Finset I → Bool) (x : Finset I) (c : Bool) : Finset I :=
  Finset.univ.filter fun i => i ∉ x ∧ f (insert i x) = c

def down (f : Finset I → Bool) (x : Finset I) (c : Bool) : Finset I :=
  x.filter fun i => f (x.erase i) = c

private theorem mem_up {f : Finset I → Bool} {x : Finset I} {c : Bool} {i : I} :
    i ∈ up f x c ↔ i ∉ x ∧ f (insert i x) = c := by
  simp [up]

private def Stable (f : Finset I → Bool) : Prop :=
  ∀ (x : Finset I) (i : I), f x = true → f (insert i x) = true →
    up f (insert i x) false = up f x false

variable {f : Finset I → Bool} {L : ℕ}

private theorem rigid (pos : 0 < L)
    (rej : ∀ x, f x = false → (up f x true).card + L * (down f x true).card ≤ L)
    {x : Finset I} (hx : f x = false) {i : I} (hi : i ∈ down f x true) :
    (∀ j ∈ down f x true, j = i) ∧ up f x true = ∅ := by
  have b := rej x hx
  have hp := Finset.card_pos.mpr ⟨i, hi⟩
  have one : (down f x true).card = 1 := by
    by_contra hn
    have h₂ : 2 ≤ (down f x true).card := by omega
    have hmul := Nat.mul_le_mul_left L h₂
    rw [Nat.mul_two] at hmul
    omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp one
  refine ⟨?_, Finset.card_eq_zero.mp ?_⟩
  · intro j hj
    have ej : j = a := by simpa only [ha, Finset.mem_singleton] using hj
    have ei : i = a := by simpa only [ha, Finset.mem_singleton] using hi
    exact ej.trans ei.symm
  · rw [one, Nat.mul_one] at b
    omega

private theorem stable_of_budget (pos : 0 < L)
    (rej : ∀ x, f x = false → (up f x true).card + L * (down f x true).card ≤ L) :
    Stable f := by
  intro x i hx hxi
  by_cases hi : i ∈ x
  · rw [Finset.insert_eq_of_mem hi]
  ext j
  by_cases hj : j ∈ x
  · have hj' : j ∈ insert i x := Finset.mem_insert_of_mem hj
    simp only [mem_up, hj, hj', not_true_eq_false, false_and]
  by_cases eji : j = i
  · subst j
    simp [up, hi, hxi]
  have hi' : i ∉ insert j x := by simp [Ne.symm eji, hi]
  have hj' : j ∉ insert i x := by simp [eji, hj]
  let z := insert i (insert j x)
  have ez : z = insert j (insert i x) := Finset.insert_comm _ _ _
  have ei : z.erase i = insert j x := by simp [z, hi']
  have ej : z.erase j = insert i x := by rw [ez]; simp [hj']
  have ce : f z = f (insert j x) := by
    cases hy : f (insert j x) <;> cases hz : f z
    · rfl
    · exfalso
      have dj : j ∈ down f (insert j x) true := by simp [down, hj, hx]
      have ai : i ∈ up f (insert j x) true := mem_up.mpr ⟨hi', hz⟩
      rw [(rigid pos rej hy dj).2] at ai
      simpa using ai
    · exfalso
      have di : i ∈ down f z true :=
        Finset.mem_filter.mpr ⟨by simp [z], by simpa only [ei] using hy⟩
      have dj : j ∈ down f z true :=
        Finset.mem_filter.mpr ⟨by simp [z], by simpa only [ej] using hxi⟩
      exact eji ((rigid pos rej hz di).1 j dj)
    · rfl
  rw [ez] at ce
  simp only [mem_up, hj, hj', ce]

private theorem fill (st : Stable f) (x : Finset I) (hx : f x = true)
    (t : Finset I) (ht : ∀ i ∈ t, i ∉ up f x false) :
    f (x ∪ t) = true ∧ up f (x ∪ t) false = up f x false := by
  induction t using Finset.induction_on with
  | empty => simpa using And.intro hx (rfl : up f x false = up f x false)
  | @insert i t _ ih =>
    obtain ⟨hy, hg⟩ := ih (fun j hj => ht j (Finset.mem_insert_of_mem hj))
    have hz : f (insert i (x ∪ t)) = true := by
      by_cases hm : i ∈ x ∪ t
      · simpa only [Finset.insert_eq_of_mem hm] using hy
      · cases h : f (insert i (x ∪ t)) with
        | true => rfl
        | false =>
          exfalso
          apply ht i (Finset.mem_insert_self _ _)
          rw [← hg]
          exact mem_up.mpr ⟨hm, h⟩
    have e : x ∪ insert i t = insert i (x ∪ t) := by
      ext k
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    rw [e]
    exact ⟨hz, (st _ _ hy hz).trans hg⟩

private theorem equal_of_sparse (st : Stable f) (x y : Finset I)
    (hx : f x = true) (hy : f y = true)
    (h₀ : (y ∩ up f x false).card = 0) (h₁ : (x ∩ up f y false).card ≤ 1) :
    up f x false = up f y false := by
  obtain ⟨hu, gu⟩ := fill st x hx y (by
    intro i hi hg
    have hm : i ∈ y ∩ up f x false := Finset.mem_inter.mpr ⟨hi, hg⟩
    rw [Finset.card_eq_zero.mp h₀] at hm
    simpa using hm)
  let t := x \ up f y false
  obtain ⟨hv, gv⟩ := fill st y hy t (fun _ hi => (Finset.mem_sdiff.mp hi).2)
  have e : x ∪ y = (y ∪ t) ∪ (x ∩ up f y false) := by
    ext i
    simp only [t, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  by_cases h : x ∩ up f y false = ∅
  · rw [e, h, Finset.union_empty] at gu
    exact gu.symm.trans gv
  · have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h)
    obtain ⟨i, he⟩ := Finset.card_eq_one.mp (show (x ∩ up f y false).card = 1 by omega)
    have es : x ∪ y = insert i (y ∪ t) := by
      rw [e, he]
      ext k
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [es] at hu gu
    exact gu.symm.trans ((st _ _ hv hu).trans gv)

private theorem guard_budget (st : Stable f) (root : f ∅ = false)
    (acc : ∀ x, f x = true → (up f x false).card + L * (down f x false).card ≤ L ^ 2)
    (x : Finset I) : f x = true → (up f x false).card + L ≤ L ^ 2 := by
  induction x using Finset.induction_on with
  | empty => simp [root]
  | @insert i x hi ih =>
    intro h
    cases hx : f x with
    | true =>
      rw [st _ _ hx h]
      exact ih hx
    | false =>
      have hd : i ∈ down f (insert i x) false := by simp [down, hi, hx]
      have low := Nat.mul_le_mul_left L
        (show 1 ≤ (down f (insert i x) false).card from Finset.card_pos.mpr ⟨i, hd⟩)
      rw [Nat.mul_one] at low
      exact (Nat.add_le_add_left low _).trans (acc _ h)

private theorem class_cover (st : Stable f) (root : f ∅ = false)
    (rej : ∀ x, f x = false → (up f x true).card + L * (down f x true).card ≤ L)
    (g : Finset I) :
    ∃ c : Finset I, c.card ≤ L ∧
      ∀ y, f y = true → up f y false = g → (y ∩ c).Nonempty := by
  classical
  let m := Finset.univ \ g
  let candidates := m.powerset.filter fun x => f x = false
  have h₀ : ∅ ∈ candidates := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), root⟩
  obtain ⟨x, hmem, hmax⟩ := candidates.exists_max_image Finset.card ⟨∅, h₀⟩
  have hx : f x = false := (Finset.mem_filter.mp hmem).2
  have hxm : x ⊆ m := Finset.mem_powerset.mp (Finset.mem_filter.mp hmem).1
  refine ⟨m \ x, ?_, ?_⟩
  · have sub : m \ x ⊆ up f x true := by
      intro i hi
      obtain ⟨him, hix⟩ := Finset.mem_sdiff.mp hi
      refine mem_up.mpr ⟨hix, ?_⟩
      cases hz : f (insert i x) with
      | true => rfl
      | false =>
        exfalso
        have hm : insert i x ∈ candidates := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hz⟩
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact him
          · exact hxm hj
        have bad := hmax (insert i x) hm
        rw [Finset.card_insert_of_notMem hix] at bad
        omega
    have a := Finset.card_le_card sub
    have b := rej x hx
    omega
  · intro y hy hg
    by_contra miss
    have sub : y ⊆ x := by
      intro i hi
      by_contra hix
      apply miss
      refine ⟨i, Finset.mem_inter.mpr ⟨hi, Finset.mem_sdiff.mpr ⟨?_, hix⟩⟩⟩
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← hg]
      exact fun h => (mem_up.mp h).1 hi
    have hit := (fill st y hy x (by
      intro i hi
      rw [hg]
      exact (Finset.mem_sdiff.mp (hxm hi)).2)).1
    rw [Finset.union_eq_right.mpr sub, hx] at hit
    contradiction

private theorem overlap {K : Type} [Fintype K] (b : K → Finset I) (w : K → ℝ)
    (load : ∀ i, (∑ k, if i ∈ b k then w k else 0) ≤ 1) (t : Finset I) :
    (∑ k, w k * ((b k ∩ t).card : ℝ)) ≤ (t.card : ℝ) := by
  classical
  have each (k : K) : w k * ((b k ∩ t).card : ℝ) =
      ∑ i ∈ t, if i ∈ b k then w k else 0 := by
    rw [← Finset.sum_filter]
    have e : t.filter (fun i => i ∈ b k) = b k ∩ t := by ext i; simp [and_comm]
    rw [e]
    simp [nsmul_eq_mul, mul_comm]
  simp_rw [each]
  rw [Finset.sum_comm]
  exact (Finset.sum_le_sum fun i (_ : i ∈ t) => load i).trans_eq (by simp)

/-- At every endpoint price ratio `q = L`, the unit-load fractional packing
at a rejecting origin satisfies the square bound, in arbitrary dimension. -/
theorem equal_price_ratio_square {K : Type} [Fintype K] (f : Finset I → Bool)
    (L : ℕ) (pos : 0 < L) (root : f ∅ = false)
    (rej : ∀ x, f x = false → (up f x true).card + L * (down f x true).card ≤ L)
    (acc : ∀ x, f x = true → (up f x false).card + L * (down f x false).card ≤ L ^ 2)
    (b : K → Finset I) (hb : ∀ k, f (b k) = true)
    (w : K → ℝ) (hw : ∀ k, 0 ≤ w k)
    (load : ∀ i, (∑ k, if i ∈ b k then w k else 0) ≤ 1) :
    (∑ k, w k) ≤ (L : ℝ) ^ 2 := by
  classical
  have st := stable_of_budget pos rej
  let g (j : K) := up f (b j) false
  choose c hc cover using fun j : K => class_cover st root rej (g j)
  let E (j k : K) := (b k ∩ c j).card + (b k ∩ g j).card
  have two (j k : K) : 2 ≤ E j k + E k j := by
    by_cases h : g j = g k
    · have a := Finset.card_pos.mpr (cover j (b k) (hb k) h.symm)
      have d := Finset.card_pos.mpr (cover k (b j) (hb j) h)
      dsimp only [E]
      omega
    · by_contra! small
      dsimp only [E] at small
      by_cases z : (b k ∩ g j).card = 0
      · exact h (equal_of_sparse st _ _ (hb j) (hb k) z
          (show (b j ∩ g k).card ≤ 1 by omega))
      · exact h (equal_of_sparse st _ _ (hb k) (hb j)
          (show (b j ∩ g k).card = 0 by omega)
          (show (b k ∩ g j).card ≤ 1 by omega)).symm
  have row (j : K) : (∑ k, w k * (E j k : ℝ)) ≤ (L : ℝ) ^ 2 := by
    have budget : (c j).card + (g j).card ≤ L ^ 2 := by
      have a := hc j
      have d : (g j).card + L ≤ L ^ 2 := guard_budget st root acc _ (hb j)
      omega
    calc
      _ = (∑ k, w k * ((b k ∩ c j).card : ℝ)) +
          ∑ k, w k * ((b k ∩ g j).card : ℝ) := by
            simp only [E, Nat.cast_add, mul_add, Finset.sum_add_distrib]
      _ ≤ ((c j).card : ℝ) + ((g j).card : ℝ) :=
        add_le_add (overlap b w load _) (overlap b w load _)
      _ ≤ _ := by exact_mod_cast budget
  let H (j k : K) := w j * (w k * (E j k : ℝ))
  have pair (j k : K) : 2 * (w j * w k) ≤ H j k + H k j := by
    have h : (2 : ℝ) ≤ (E j k : ℝ) + (E k j : ℝ) := by exact_mod_cast two j k
    calc
      _ ≤ ((E j k : ℝ) + (E k j : ℝ)) * (w j * w k) :=
        mul_le_mul_of_nonneg_right h (mul_nonneg (hw j) (hw k))
      _ = _ := by dsimp only [H]; ring
  let W := ∑ k, w k
  have total : (∑ j, ∑ k, H j k) ≤ W * (L : ℝ) ^ 2 := by
    rw [show W * (L : ℝ) ^ 2 = ∑ j, w j * (L : ℝ) ^ 2 from Finset.sum_mul ..]
    apply Finset.sum_le_sum
    intro j _
    simpa only [H, Finset.mul_sum] using mul_le_mul_of_nonneg_left (row j) (hw j)
  have lower : (∑ j, ∑ k, 2 * (w j * w k)) = 2 * (W * W) := by
    calc
      _ = ∑ j, (2 * w j) * W := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [W, Finset.mul_sum, mul_assoc]
      _ = (∑ j, 2 * w j) * W := (Finset.sum_mul ..).symm
      _ = _ := by rw [← Finset.mul_sum]; dsimp only [W]; ring
  have allpairs : (∑ j, ∑ k, 2 * (w j * w k)) ≤ ∑ j, ∑ k, (H j k + H k j) :=
    Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => pair j k
  have transpose : (∑ j, ∑ k, H k j) = ∑ j, ∑ k, H j k := Finset.sum_comm
  simp only [lower, Finset.sum_add_distrib] at allpairs
  rw [transpose] at allpairs
  change W ≤ (L : ℝ) ^ 2
  by_contra! large
  have hW : 0 < W := lt_of_le_of_lt (sq_nonneg _) large
  nlinarith only [allpairs, total, mul_pos hW (sub_pos.mpr large)]

end PeakSheets



end Problem

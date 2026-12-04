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

namespace PairDrift

private noncomputable def E {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : Finset I :=
  Finset.univ.filter fun i => f (flip x {i}) ≠ f x

private theorem memE {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) (i : I) : i ∈ E f x ↔ f (flip x {i}) ≠ f x := by
  simp [E]

private theorem stay {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) {i : I} (h : i ∉ E f x) : f (flip x {i}) = f x :=
  not_ne_iff.mp fun hn => h ((memE f x i).mpr hn)

private theorem comm {I : Type} (x : I → Bool) (A B : Finset I) :
    flip (flip x A) B = flip (flip x B) A := by
  classical
  funext t
  by_cases ha : t ∈ A <;> by_cases hb : t ∈ B <;> simp [flip, ha, hb]

private theorem keep {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (y : I → Bool) (A : Finset I) (i : I)
    (hit : f (flip y A) ≠ f y) (hr : i ∉ E f y) (he : i ∉ E f (flip y A)) :
    f (flip (flip y {i}) A) ≠ f (flip y {i}) := by
  rw [comm, stay f _ he, stay f _ hr]
  exact hit

private def hasOne {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (y : I → Bool) (B : Finset I) : Prop := ∃ j ∈ B, j ∈ E f y

private noncomputable def price {I : Type} [Fintype I] (b : ℝ)
    (f : (I → Bool) → Bool) (y : I → Bool) (B : Finset I) : ℝ :=
  if hasOne f y B then b else if f (flip y B) ≠ f y then 1 else 0

private noncomputable def drift {I : Type} [Fintype I] (b : ℝ)
    (f : (I → Bool) → Bool) (y : I → Bool) (B : Finset I) (i : I) : ℝ :=
  if i ∈ E f y then 0 else price b f (flip y {i}) B - price b f y B

private theorem price_nonneg {I : Type} [Fintype I] {b : ℝ} (hb : 0 ≤ b)
    (f : (I → Bool) → Bool) (y : I → Bool) (B : Finset I) :
    0 ≤ price b f y B := by
  unfold price
  split_ifs <;> linarith

private theorem price_hit {I : Type} [Fintype I] {b : ℝ} (hb : 1 ≤ b)
    (f : (I → Bool) → Bool) (y : I → Bool) (B : Finset I)
    (h : f (flip y B) ≠ f y) : 1 ≤ price b f y B := by
  unfold price
  split_ifs <;> simp_all

private theorem mask {I : Type} [Fintype I] (T : Finset I) (a : ℝ) :
    (∑ i : I, if i ∈ T then a else 0) = a * (T.card : ℝ) := by
  classical
  have he : Finset.univ.filter (fun i : I => i ∈ T) = T := by ext i; simp
  calc
    _ = ∑ _i ∈ Finset.univ.filter (fun i : I => i ∈ T), a := by
      rw [Finset.sum_filter]
    _ = _ := by simp [he, nsmul_eq_mul, mul_comm]

private theorem room {I : Type} (A T : Finset I) (hs : A ⊆ T) :
    (A.card : ℝ) + ((T \ A).card : ℝ) ≤ (T.card : ℝ) := by
  classical
  have hd : Disjoint A (T \ A) := Finset.disjoint_left.mpr fun i hi hm =>
    (Finset.mem_sdiff.mp hm).2 hi
  have hc : A.card + (T \ A).card ≤ T.card := by
    rw [← Finset.card_union_of_disjoint hd]
    apply Finset.card_le_card
    intro i hi
    rcases Finset.mem_union.mp hi with h | h
    · exact hs h
    · exact (Finset.mem_sdiff.mp h).1
  exact_mod_cast hc

set_option maxHeartbeats 1000000 in
private theorem row_cut {I : Type} [Fintype I] (b : ℝ) (hb : 1 ≤ b)
    (f : (I → Bool) → Bool) (y : I → Bool) (B : Finset I) (width : B.card ≤ 2)
    (cap : ∀ z, f z ≠ f y → ((E f z).card : ℝ) ≤ b) :
    b * price b f y B ≤ (if hasOne f y B then b * (2*b-1) else 0) +
      ∑ i, drift b f y B i := by
  classical
  have hb0 : 0 ≤ b := by linarith
  by_cases sg : hasOne f y B
  · obtain ⟨j, hj, hjy⟩ := sg
    have old : price b f y B = b := by
      simp [price, show hasOne f y B from ⟨j,hj,hjy⟩]
    have hit := (memE f y j).mp hjy
    have back : flip (flip y {j}) {j} = y := by
      funext t
      by_cases h : t = j <;> simp [flip, h]
    have internal : {j} ⊆ E f (flip y {j}) := by
      apply Finset.singleton_subset_iff.mpr
      exact (memE f _ j).mpr (by rw [back]; exact hit.symm)
    let D := E f (flip y {j}) \ {j}
    have hd : (1 : ℝ) + (D.card : ℝ) ≤ b := by
      simpa [D] using (room {j} _ internal).trans (cap _ hit)
    have point (i : I) : (if i ∈ D then -b else 0) ≤ drift b f y B i := by
      by_cases hr : i ∈ E f y
      · rw [drift, if_pos hr]
        split_ifs <;> linarith
      · rw [drift, if_neg hr, old]
        by_cases hm : i ∈ D
        · rw [if_pos hm]
          linarith only [price_nonneg hb0 f (flip y {i}) B]
        · have ne : i ≠ j := fun e => hr (e ▸ hjy)
          have he : i ∉ E f (flip y {j}) := fun h =>
            hm (Finset.mem_sdiff.mpr ⟨h, by simpa using ne⟩)
          have alive := keep f y {j} i hit hr he
          have sg' : hasOne f (flip y {i}) B := ⟨j,hj,(memE f _ j).mpr alive⟩
          simp [hm, price, sg']
    have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => point i)
    rw [mask] at total
    rw [old, if_pos (show hasOne f y B from ⟨j,hj,hjy⟩)]
    nlinarith only [total, mul_le_mul_of_nonneg_left hd hb0]
  · by_cases hit : f (flip y B) ≠ f y
    · have old : price b f y B = 1 := by simp [price, sg, hit]
      have neutral (i : I) (hi : i ∈ B) : i ∉ E f y := fun h => sg ⟨i,hi,h⟩
      have h2 : B.card = 2 := by
        have h0 : B.card ≠ 0 := by
          intro h
          have he := Finset.card_eq_zero.mp h
          have ef : flip y (∅ : Finset I) = y := by funext t; simp [flip]
          exact hit (by rw [he, ef])
        have h1 : B.card ≠ 1 := by
          intro h
          obtain ⟨j, he⟩ := Finset.card_eq_one.mp h
          apply sg
          refine ⟨j, by simp [he], (memE f _ _).mpr ?_⟩
          simpa only [he] using hit
        omega
      have mate (i : I) (hi : i ∈ B) : ∃ j ∈ B, B.erase i = {j} := by
        have hc : (B.erase i).card = 1 := by rw [Finset.card_erase_of_mem hi, h2]
        obtain ⟨j, he⟩ := Finset.card_eq_one.mp hc
        exact ⟨j, Finset.mem_of_mem_erase (by rw [he]; simp), he⟩
      have internal : B ⊆ E f (flip y B) := by
        intro i hi
        obtain ⟨j, hj, he⟩ := mate i hi
        have cancel : flip (flip y B) {i} = flip y (B.erase i) := by
          funext t
          by_cases ht : t = i
          · subst t; simp [flip, hi]
          · simp [flip, ht]
        apply (memE f _ _).mpr
        rw [cancel, he, stay f y (neutral j hj)]
        exact hit.symm
      let D := E f (flip y B) \ B
      have hd : (2 : ℝ) + (D.card : ℝ) ≤ b := by
        simpa [D, h2] using (room B _ internal).trans (cap _ hit)
      have point (i : I) :
          (if i ∈ B then b-1 else 0) + (if i ∈ D then (-1 : ℝ) else 0) ≤
            drift b f y B i := by
        by_cases hi : i ∈ B
        · obtain ⟨j, hj, he⟩ := mate i hi
          have cancel : flip (flip y {i}) (B.erase i) = flip y B := by
            funext t
            by_cases ht : t = i
            · subst t; simp [flip, hi]
            · simp [flip, ht]
          rw [he] at cancel
          have sg' : hasOne f (flip y {i}) B := by
            refine ⟨j, hj, (memE f _ _).mpr ?_⟩
            rw [cancel, stay f y (neutral i hi)]
            exact hit
          have hm : i ∉ D := fun h => (Finset.mem_sdiff.mp h).2 hi
          simp only [if_pos hi, if_neg hm, add_zero, drift, if_neg (neutral i hi), old]
          simp [price, sg']
        · rw [if_neg hi, zero_add]
          by_cases hr : i ∈ E f y
          · rw [drift, if_pos hr]
            split_ifs <;> norm_num
          · rw [drift, if_neg hr, old]
            by_cases hm : i ∈ D
            · rw [if_pos hm]
              linarith only [price_nonneg hb0 f (flip y {i}) B]
            · have he : i ∉ E f (flip y B) := fun h =>
                hm (Finset.mem_sdiff.mpr ⟨h,hi⟩)
              rw [if_neg hm]
              linarith only [price_hit hb f _ B (keep f y B i hit hr he)]
      have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => point i)
      rw [Finset.sum_add_distrib, mask, mask, h2] at total
      norm_num at total
      rw [old, if_neg sg]
      linarith only [total, hd]
    · have old : price b f y B = 0 := by simp [price, sg, hit]
      rw [old, mul_zero, if_neg sg, zero_add]
      apply Finset.sum_nonneg
      intro i _
      unfold drift
      split
      · exact le_rfl
      · rw [old, sub_zero]
        exact price_nonneg hb0 _ _ _

/-- A unit-load fractional packing supported on singletons and pairs has mass
at most `a * (2*b-1)`, with separate sensitivity caps for the two colors. -/
set_option maxHeartbeats 1000000 in
theorem rank_two_product {I K : Type} [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool) (x : I → Bool) (a b : ℝ) (hb : 1 ≤ b)
    (baseCap : ∀ z, f z = f x → (sensitivityAt f z : ℝ) ≤ a)
    (oppCap : ∀ z, f z ≠ f x → (sensitivityAt f z : ℝ) ≤ b)
    (W : K → Finset I) (w : K → ℝ) (hw : ∀ k, 0 ≤ w k)
    (width : ∀ k, (W k).card ≤ 2) (hit : ∀ k, f (flip x (W k)) ≠ f x)
    (load : ∀ i : I, (∑ k, if i ∈ W k then w k else 0) ≤ 1) :
    (∑ k, w k) ≤ (2*b-1)*a := by
  classical
  let score (z : I → Bool) := ∑ k, w k * price b f z (W k)
  let Y : Finset (I → Bool) := Finset.univ.filter fun z => f z = f x
  have hx : x ∈ Y := by simp [Y]
  obtain ⟨y, hy, opt⟩ := Y.exists_max_image score ⟨x,hx⟩
  have color : f y = f x := (Finset.mem_filter.mp hy).2
  have cap (z : I → Bool) (h : f z ≠ f y) : ((E f z).card : ℝ) ≤ b :=
    oppCap z (fun e => h (e.trans color.symm))
  have mass : (∑ k, w k) ≤ score y := by
    apply le_trans _ (opt x hx)
    apply Finset.sum_le_sum
    intro k _
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (price_hit hb f x (W k) (hit k)) (hw k)
  have noGain (i : I) : (∑ k, w k * drift b f y (W k) i) ≤ 0 := by
    by_cases hi : i ∈ E f y
    · simp [drift, hi]
    · simp only [drift, if_neg hi, mul_sub, Finset.sum_sub_distrib, sub_nonpos]
      exact opt _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (stay f y hi).trans color⟩)
  have flow : (∑ k, ∑ i, w k * drift b f y (W k) i) ≤ 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_nonpos fun i _ => noGain i
  let charge (k : K) (i : I) := if i ∈ E f y ∧ i ∈ W k then w k else 0
  have charge0 (k : K) (i : I) : 0 ≤ charge k i := by
    dsimp [charge]
    split <;> simp [hw]
  have cover : (∑ k, if hasOne f y (W k) then w k else 0) ≤ a := by
    calc
      _ ≤ ∑ k, ∑ i, charge k i := by
        apply Finset.sum_le_sum
        intro k _
        by_cases h : hasOne f y (W k)
        · rw [if_pos h]
          obtain ⟨i, hi, he⟩ := h
          have hu := Finset.single_le_sum (s := Finset.univ)
            (fun j _ => charge0 k j) (Finset.mem_univ i)
          simpa only [charge, if_pos (And.intro he hi)] using hu
        · rw [if_neg h]
          exact Finset.sum_nonneg fun i _ => charge0 k i
      _ = ∑ i, ∑ k, charge k i := Finset.sum_comm
      _ ≤ ∑ i : I, if i ∈ E f y then (1 : ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : i ∈ E f y
        · simpa [charge, hi] using load i
        · simp [charge, hi]
      _ ≤ a := by
        rw [mask, one_mul]
        exact baseCap y color
  let c := b*(2*b-1)
  have hc : 0 ≤ c := by dsimp [c]; apply mul_nonneg <;> linarith
  have paid : (∑ k, w k * (if hasOne f y (W k) then c else 0)) ≤ a*c := by
    calc
      _ = ∑ k, (if hasOne f y (W k) then w k else 0)*c := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases h : hasOne f y (W k) <;> simp [h]
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right cover hc
  have bound : b * score y ≤ a*c := by
    calc
      _ = ∑ k, w k * (b * price b f y (W k)) := by
        dsimp only [score]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ ≤ ∑ k, w k * ((if hasOne f y (W k) then c else 0) +
          ∑ i, drift b f y (W k) i) := by
        apply Finset.sum_le_sum
        intro k _
        exact mul_le_mul_of_nonneg_left (row_cut b hb f y (W k) (width k) cap) (hw k)
      _ ≤ a*c := by
        simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
        linarith only [paid, flow]
  apply mass.trans
  by_contra! bad
  have strict := mul_lt_mul_of_pos_left bad (show 0 < b by linarith)
  dsimp only [c] at bound
  nlinarith only [strict, bound]

end PairDrift



end Problem

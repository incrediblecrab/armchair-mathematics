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

namespace UnlockOrder

variable {I : Type} [DecidableEq I]

inductive Up (f : Finset I → Bool) (A : Finset I) : Finset I → Prop where
  | start (h : f A = true) : Up f A A
  | step {X : Finset I} (i : I) (p : Up f A X) (hi : i ∉ X)
      (h : f (insert i X) = true) : Up f A (insert i X)

def additions [Fintype I] (f : Finset I → Bool) (X : Finset I) : Finset I :=
  Finset.univ.filter fun i => i ∉ X ∧ f (insert i X) = true

def deletions [Fintype I] (f : Finset I → Bool) (X : Finset I) : Finset I :=
  Finset.univ.filter fun i => i ∈ X ∧ f (X.erase i) = true

private def Square (f : Finset I → Bool) : Prop :=
  ∀ (X : Finset I) (i j : I), f (insert i X) = true → f (insert j X) = true →
    f (insert j (insert i X)) = true

private def OneExit (f : Finset I → Bool) : Prop :=
  ∀ (Z : Finset I) (j k t : I), f Z = false → j ∈ Z → f (Z.erase j) = true →
    k ∉ Z → t ∉ Z → k ≠ t → f (insert k Z) = true → f (insert t Z) = false

private theorem two_mem {S : Finset I} {a b : I} (ha : a ∈ S) (hb : b ∈ S)
    (ne : a ≠ b) : 2 ≤ S.card := by
  have sub : ({a,b} : Finset I) ⊆ S := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  simpa [ne] using Finset.card_le_card sub

private theorem local_rules [Fintype I] (f : Finset I → Bool) (s : ℕ) (hs : 3 ≤ s)
    (budget : ∀ Z, f Z = false →
      (additions f Z).card + (s-1) * (deletions f Z).card ≤ s) :
    Square f ∧ OneExit f := by
  constructor
  · intro X i j hi hj
    by_cases hij : i = j
    · subst j
      simpa using hi
    by_cases im : i ∈ X
    · simpa only [Finset.insert_eq_of_mem im] using hj
    by_cases jm : j ∈ X
    · have jm' : j ∈ insert i X := Finset.mem_insert_of_mem jm
      simpa only [Finset.insert_eq_of_mem jm'] using hi
    let Z := insert j (insert i X)
    change f Z = true
    by_contra h
    have hz : f Z = false := by simpa using h
    have ej : Z.erase j = insert i X := by simp [Z, Ne.symm hij, jm]
    have ei : Z.erase i = insert j X := by
      dsimp [Z]
      rw [Finset.insert_comm j i X]
      simp [hij, im]
    have vi : i ∈ deletions f Z := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simp [Z], by simpa only [ei] using hj⟩
    have vj : j ∈ deletions f Z := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simp [Z], by simpa only [ej] using hi⟩
    have cost := Nat.mul_le_mul_left (s-1) (two_mem vi vj hij)
    have cap := budget Z hz
    omega
  · intro Z j k t hz jm hj km tm hkt hk
    by_cases ht : f (insert t Z) = true
    · have vk : k ∈ additions f Z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, km, hk⟩
      have vt : t ∈ additions f Z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, tm, ht⟩
      have vj : j ∈ deletions f Z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, jm, hj⟩
      have hu := two_mem vk vt hkt
      have hd : 1 ≤ (deletions f Z).card := Finset.card_pos.mpr ⟨j, vj⟩
      have cost := Nat.mul_le_mul_left (s-1) hd
      have cap := budget Z hz
      exfalso
      omega
    · simpa using ht

variable {f : Finset I → Bool}

private theorem endpoint {A X : Finset I} (p : Up f A X) : f X = true := by
  cases p with
  | start h => exact h
  | step i p hi h => exact h

private theorem source {A X : Finset I} (p : Up f A X) : f A = true := by
  induction p with
  | start h => exact h
  | step i p hi h ih => exact ih

private theorem grows {A X : Finset I} (p : Up f A X) : A ⊆ X := by
  induction p with
  | start => exact Finset.Subset.rfl
  | step i p hi h ih =>
    intro z hz
    exact Finset.mem_insert_of_mem (ih hz)

private theorem append_path {A X Y : Finset I}
    (p : Up f A X) (q : Up f X Y) : Up f A Y := by
  induction q with
  | start => exact p
  | step i q hi h ih => exact .step i ih hi h

private theorem lift_one (sq : Square f) {A X : Finset I} (p : Up f A X)
    (k : I) (h : f (insert k A) = true) : Up f (insert k A) (insert k X) := by
  induction p with
  | start => exact .start h
  | @step X i p hi hx ih =>
    by_cases e : i = k
    · subst i
      simpa using ih
    · have ni : i ∉ insert k X := by simp [e, hi]
      have g := sq X k i (endpoint ih) hx
      simpa only [Finset.insert_comm i k X] using (Up.step i ih ni g)

private theorem join_path (sq : Square f) {A X Y : Finset I}
    (p : Up f A X) (q : Up f A Y) : Up f X (X ∪ Y) := by
  induction p with
  | start => simpa only [Finset.union_eq_right.mpr (grows q)] using q
  | @step X i p hi hx ih =>
    have e : insert i (X ∪ Y) = insert i X ∪ Y := by
      ext z
      simp
    rw [← e]
    exact lift_one sq ih i hx

private theorem rebase (sq : Square f) {A X Y : Finset I}
    (p : Up f A X) (q : Up f A Y) (sub : X ⊆ Y) : Up f X Y := by
  simpa only [Finset.union_eq_right.mpr sub] using join_path sq p q

private theorem locked (sq : Square f) (one : OneExit f) {A Y : Finset I}
    (p : Up f A Y) {k j : I} (kj : k ≠ j) (ja : j ∉ A) (ky : k ∉ Y)
    (okK : f (insert k A) = true) (badJ : f (insert j A) = false)
    (okKJ : f (insert k (insert j A)) = true) :
    j ∉ Y ∧ f (insert k Y) = true ∧ f (insert j Y) = false ∧
      f (insert k (insert j Y)) = true := by
  induction p with
  | start => exact ⟨ja, okK, badJ, okKJ⟩
  | @step X t p ht htGood ih =>
    have kx : k ∉ X := fun hm => ky (Finset.mem_insert_of_mem hm)
    obtain ⟨jx, kGood, jBad, kjGood⟩ := ih kx
    have tj : t ≠ j := by
      rintro rfl
      rw [htGood] at jBad
      cases jBad
    have kt : k ≠ t := fun e => ky (Finset.mem_insert.mpr (Or.inl e))
    have kNew := sq X t k htGood kGood
    have jtBad := one (insert j X) j k t jBad (Finset.mem_insert_self _ _)
      (by simpa [jx] using endpoint p) (by simp [kj, kx]) (by simp [tj, ht]) kt kjGood
    have kjtGood := sq (insert k X) t j
      (by simpa only [Finset.insert_comm] using kNew)
      (by simpa only [Finset.insert_comm] using kjGood)
    exact ⟨by simp [Ne.symm tj, jx], kNew,
      by simpa only [Finset.insert_comm] using jtBad,
      by simpa only [Finset.insert_comm] using kjtGood⟩

private theorem pull (sq : Square f) (one : OneExit f) {D X Y : Finset I}
    (p : Up f D X) (q : Up f D Y) {j : I} (jy : j ∈ Y) (jx : j ∉ X)
    (sep : ∀ i ∈ X, i ∈ Y → i ∈ D) (ok : f (insert j X) = true) :
    f (insert j D) = true := by
  induction p with
  | start => exact ok
  | @step X k p hk hx ih =>
    have jx' : j ∉ X := fun h => jx (Finset.mem_insert_of_mem h)
    apply ih jx' (fun i hi hy => sep i (Finset.mem_insert_of_mem hi) hy)
    by_contra hb
    have bad : f (insert j X) = false := by simpa using hb
    have ky : k ∉ Y := fun h => hk (grows p (sep k (Finset.mem_insert_self _ _) h))
    have kj : k ≠ j := by
      rintro rfl
      exact ky jy
    have h := locked sq one (join_path sq p q) kj jx'
      (by simp [hk, ky]) hx bad (by simpa only [Finset.insert_comm] using ok)
    exact h.1 (Finset.mem_union.mpr (Or.inr jy))

theorem reachable_inter_of_price_pred [Fintype I] (f : Finset I → Bool) (s : ℕ)
    (hs : 3 ≤ s) (budget : ∀ Z, f Z = false →
      (additions f Z).card + (s-1) * (deletions f Z).card ≤ s)
    {A X Y : Finset I} (p : Up f A X) (q : Up f A Y) : Up f A (X ∩ Y) := by
  obtain ⟨sq, one⟩ := local_rules f s hs budget
  induction p with
  | start ha =>
    simpa only [Finset.inter_eq_left.mpr (grows q)] using (Up.start (f := f) ha)
  | @step X k p hk hx ih =>
    by_cases ky : k ∈ Y
    · have px : Up f (X ∩ Y) X := rebase sq ih p (by
        intro i hi
        exact (Finset.mem_inter.mp hi).1)
      have py : Up f (X ∩ Y) Y := rebase sq ih q (by
        intro i hi
        exact (Finset.mem_inter.mp hi).2)
      have h := pull sq one px py ky hk (fun i hi hy => Finset.mem_inter.mpr ⟨hi, hy⟩) hx
      have n : k ∉ X ∩ Y := fun hm => hk (Finset.mem_inter.mp hm).1
      have e : insert k X ∩ Y = insert k (X ∩ Y) := by
        ext z
        by_cases ez : z = k <;> simp [ez, ky]
      rw [e]
      exact .step k ih n h
    · have e : insert k X ∩ Y = X ∩ Y := by
        ext z
        by_cases ez : z = k <;> simp [ez, ky]
      rwa [e]

/-- Inside a reachable interval, every inaccessible set violates a binary prerequisite:
it contains some `j` but omits an `i` present on every reachable set containing `j`. -/
theorem reachable_iff_pair_separation [Fintype I] (f : Finset I → Bool) (s : ℕ)
    (hs : 3 ≤ s) (budget : ∀ Z, f Z = false →
      (additions f Z).card + (s-1) * (deletions f Z).card ≤ s)
    {A X T : Finset I} (p : Up f A T) (hAX : A ⊆ X) (hXT : X ⊆ T) :
    Up f A X ↔ ∀ i ∈ T, i ∉ X → ∀ j ∈ X,
      ∃ Y, Up f A Y ∧ j ∈ Y ∧ i ∉ Y := by
  constructor
  · intro h i _ hi j hj
    exact ⟨X, h, hj, hi⟩
  intro test
  have sq := (local_rules f s hs budget).1
  have avoid (i : I) (hit : i ∈ T) (hi : i ∉ X) :
      ∀ U : Finset I, U ⊆ X → ∃ Y, Up f A Y ∧ U ⊆ Y ∧ i ∉ Y := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨A, .start (source p), Finset.empty_subset _, fun hm => hi (hAX hm)⟩
    | @insert j U _ ih =>
      intro h
      obtain ⟨Y, py, hUY, hiY⟩ := ih (by
        intro z hz
        exact h (Finset.mem_insert_of_mem hz))
      obtain ⟨Z, pz, hjZ, hiZ⟩ := test i hit hi j (h (Finset.mem_insert_self _ _))
      refine ⟨Y ∪ Z, append_path py (join_path sq py pz), ?_, ?_⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hu
        · exact Finset.mem_union.mpr (Or.inr hjZ)
        · exact Finset.mem_union.mpr (Or.inl (hUY hu))
      · intro hm
        exact (Finset.mem_union.mp hm).elim hiY hiZ
  have cut : ∀ U : Finset I, U ⊆ T \ X → ∃ Y, Up f A Y ∧
      X ⊆ Y ∧ Y ⊆ T ∧ ∀ i ∈ U, i ∉ Y := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨T, p, hXT, Finset.Subset.rfl, by simp⟩
    | @insert i U _ ih =>
      intro h
      obtain ⟨Y, py, hXY, hYT, hy⟩ := ih (by
        intro z hz
        exact h (Finset.mem_insert_of_mem hz))
      obtain ⟨hit, hi⟩ := Finset.mem_sdiff.mp (h (Finset.mem_insert_self _ _))
      obtain ⟨Z, pz, hXZ, hiZ⟩ := avoid i hit hi X Finset.Subset.rfl
      refine ⟨Y ∩ Z, reachable_inter_of_price_pred f s hs budget py pz, ?_, ?_, ?_⟩
      · intro z hz
        exact Finset.mem_inter.mpr ⟨hXY hz, hXZ hz⟩
      · intro z hz
        exact hYT (Finset.mem_inter.mp hz).1
      · intro z hz hm
        rcases Finset.mem_insert.mp hz with rfl | hu
        · exact hiZ (Finset.mem_inter.mp hm).2
        · exact hy z hu (Finset.mem_inter.mp hm).1
  obtain ⟨Y, py, hXY, hYT, hy⟩ := cut (T \ X) Finset.Subset.rfl
  have e : Y = X := Finset.Subset.antisymm (by
    intro z hz
    by_contra hn
    exact hy z (Finset.mem_sdiff.mpr ⟨hYT hz, hn⟩) hz) hXY
  exact e ▸ py

end UnlockOrder



end Problem

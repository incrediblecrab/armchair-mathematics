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

namespace DeletionShadow

variable {I : Type} [DecidableEq I]

def goodAdd [Fintype I] (f : Finset I → Bool) (Z : Finset I) :=
  Finset.univ.filter fun i => i ∉ Z ∧ f (insert i Z) = true

def badAdd [Fintype I] (f : Finset I → Bool) (Z : Finset I) :=
  Finset.univ.filter fun i => i ∉ Z ∧ f (insert i Z) = false

def goodDel (f : Finset I → Bool) (Z : Finset I) :=
  Z.filter fun i => f (Z.erase i) = true

def badDel (f : Finset I → Bool) (Z : Finset I) :=
  Z.filter fun i => f (Z.erase i) = false

private def Square (f : Finset I → Bool) : Prop :=
  ∀ X i j, f (insert i X) = true → f (insert j X) = true →
    f (insert j (insert i X)) = true

private def Exit (f : Finset I → Bool) : Prop :=
  ∀ Z j k t, f Z = false → j ∈ Z → f (Z.erase j) = true →
    k ∉ Z → t ∉ Z → k ≠ t → f (insert k Z) = true → f (insert t Z) = false

private theorem two {S : Finset I} {i j : I} (hi : i ∈ S) (hj : j ∈ S)
    (ne : i ≠ j) : 2 ≤ S.card := by
  have sub : ({i,j} : Finset I) ⊆ S := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hi
    · simpa only [Finset.mem_singleton.mp hz] using hj
  simpa [ne] using Finset.card_le_card sub

private theorem rules [Fintype I] (f : Finset I → Bool) (s : ℕ) (hs : 3 ≤ s)
    (budget : ∀ Z, f Z = false →
      (goodAdd f Z).card + (s-1) * (goodDel f Z).card ≤ s) :
    Square f ∧ Exit f := by
  constructor
  · intro X i j hi hj
    by_cases ij : i = j
    · subst j; simpa using hi
    by_cases im : i ∈ X
    · simpa only [Finset.insert_eq_of_mem im] using hj
    by_cases jm : j ∈ X
    · have h : j ∈ insert i X := Finset.mem_insert_of_mem jm
      simpa only [Finset.insert_eq_of_mem h] using hi
    let Z := insert j (insert i X)
    change f Z = true
    by_contra hn
    have hz : f Z = false := by simpa using hn
    have ej : Z.erase j = insert i X := by simp [Z, Ne.symm ij, jm]
    have ei : Z.erase i = insert j X := by
      dsimp [Z]
      rw [Finset.insert_comm j i X]
      simp [ij, im]
    have vi : i ∈ goodDel f Z := Finset.mem_filter.mpr
      ⟨by simp [Z], by simpa only [ei] using hj⟩
    have vj : j ∈ goodDel f Z := Finset.mem_filter.mpr
      ⟨by simp [Z], by simpa only [ej] using hi⟩
    have h := Nat.mul_le_mul_left (s-1) (two vi vj ij)
    have cap := budget Z hz
    omega
  · intro Z j k t hz jm hj km tm kt hk
    by_cases ht : f (insert t Z) = true
    · have vk : k ∈ goodAdd f Z :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, km, hk⟩
      have vt : t ∈ goodAdd f Z :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, tm, ht⟩
      have vj : j ∈ goodDel f Z := Finset.mem_filter.mpr ⟨jm, hj⟩
      have hd : 1 ≤ (goodDel f Z).card := Finset.card_pos.mpr ⟨j,vj⟩
      have h := Nat.mul_le_mul_left (s-1) hd
      have a := two vk vt kt
      have cap := budget Z hz
      exfalso
      omega
    · simpa using ht

private theorem slide (X V : Finset I) (j : I) :
    X ∪ insert j V = insert j (X ∪ V) := by
  ext z
  simp only [Finset.mem_union, Finset.mem_insert]
  tauto

private theorem fill {f : Finset I → Bool} (sq : Square f) (X V : Finset I)
    (hx : f X = true) (h : ∀ k ∈ V, f (insert k X) = true) : f (X ∪ V) = true := by
  induction V using Finset.induction_on generalizing X with
  | empty => simpa using hx
  | @insert j V hj ih =>
    have base := h j (Finset.mem_insert_self _ _)
    have go := ih (insert j X) base (fun t ht =>
      sq X j t base (h t (Finset.mem_insert_of_mem ht)))
    have eq : insert j X ∪ V = insert j (X ∪ V) := by
      ext z
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    simpa only [slide, eq] using go

private theorem unique_exposed {f : Finset I → Bool} (sq : Square f) (exit : Exit f)
    (S U : Finset I) (dis : Disjoint S U)
    (top : ∀ V ⊆ U, f (S ∪ V) = true) (i j : I) (hi : i ∈ S) (hj : j ∈ U)
    (base : f (S.erase i) = true) (bad : f (insert j (S.erase i)) = false)
    (other : ∀ t ∈ U, t ≠ j → f (insert t (S.erase i)) = true) :
    f ((S ∪ U).erase i) = false := by
  let X := S.erase i
  have restore : insert i X = S := Finset.insert_erase hi
  have iU : i ∉ U := fun h => Finset.disjoint_left.mp dis hi h
  have jS : j ∉ S := fun h => Finset.disjoint_left.mp dis h hj
  have ij : i ≠ j := by rintro rfl; exact jS hi
  have jX : j ∉ X := fun h => jS (Finset.mem_erase.mp h).2
  have iX : i ∉ X := Finset.notMem_erase _ _
  have stripe : ∀ V : Finset I, V ⊆ U → j ∉ V → f (insert j (X ∪ V)) = false := by
    intro V
    induction V using Finset.induction_on with
    | empty => intro _ _; simpa [X] using bad
    | @insert t V ht ih =>
      intro sub notJ
      have tu := sub (Finset.mem_insert_self _ _)
      have tv : V ⊆ U := by intro z hz; exact sub (Finset.mem_insert_of_mem hz)
      have jv : j ∉ V := fun h => notJ (Finset.mem_insert_of_mem h)
      have tj : t ≠ j := by rintro rfl; exact notJ (Finset.mem_insert_self _ _)
      have tS : t ∉ S := fun h => Finset.disjoint_left.mp dis h tu
      have tX : t ∉ X := fun h => tS (Finset.mem_erase.mp h).2
      have it : i ≠ t := by rintro rfl; exact tS hi
      have iv : i ∉ V := fun h => iU (tv h)
      let Z := insert j (X ∪ V)
      have jabs : j ∉ X ∪ V := by simp [jX, jv]
      have ez : Z.erase j = X ∪ V := by simp [Z, jabs]
      have ei : insert i Z = S ∪ insert j V := by
        calc
          insert i Z = insert i X ∪ insert j V := by
            ext z
            simp only [Z, Finset.mem_union, Finset.mem_insert]
            tauto
          _ = _ := by rw [restore]
      have low := fill sq X V base (fun k hk => other k (tv hk) (by
        rintro rfl; exact jv hk))
      have high := top (insert j V) (by
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | h
        · exact hj
        · exact tv h)
      have go := exit Z j i t (ih tv jv) (Finset.mem_insert_self _ _)
        (by simpa only [ez] using low) (by simp [Z, ij, iX, iv])
        (by simp [Z, tj, tX, ht]) it (by simpa only [ei] using high)
      rw [slide, Finset.insert_comm j t]
      exact go
  have eq : (S ∪ U).erase i = insert j (X ∪ U.erase j) := by
    ext k
    by_cases ki : k = i
    · subst k; simp [X, ij, iU]
    by_cases kj : k = j
    · subst k; simp [hj, Ne.symm ij]
    · simp [X, ki, kj]
  rw [eq]
  exact stripe (U.erase j) (Finset.erase_subset _ _) (Finset.notMem_erase _ _)

def allowance (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => allowance b n + b / (n+1)

private def leaf (K : I → Finset I) (V : Finset I) (j : I) :=
  K j \ (V.erase j).biUnion K

private theorem erosion (K : I → Finset I) (b : ℕ) (U : Finset I)
    (cap : ∀ V ⊆ U, (∑ j ∈ V, (leaf K V j).card) ≤ b) :
    (U.biUnion K).card ≤ allowance b U.card := by
  suffices main : ∀ n : ℕ, ∀ V : Finset I, V.card = n →
      (∀ T ⊆ V, (∑ j ∈ T, (leaf K T j).card) ≤ b) →
      (V.biUnion K).card ≤ allowance b n from main _ U rfl cap
  intro n
  induction n with
  | zero =>
    intro V hc _
    have hv := Finset.card_eq_zero.mp hc
    subst V
    simp [allowance]
  | succ n ih =>
    intro V hc bound
    have small : ∃ j ∈ V, (leaf K V j).card ≤ b / (n+1) := by
      by_contra! hn
      have prod : V.card * (b / (n+1) + 1) ≤ b := by
        calc
          V.card * (b / (n+1) + 1) = ∑ _j ∈ V, (b / (n+1) + 1) := by simp
          _ ≤ ∑ j ∈ V, (leaf K V j).card := Finset.sum_le_sum fun j hj => hn j hj
          _ ≤ b := bound V Finset.Subset.rfl
      have impossible : b / (n+1) + 1 ≤ b / (n+1) :=
        (Nat.le_div_iff_mul_le (show 0 < n+1 by omega)).mpr
          (by simpa only [hc, Nat.mul_comm] using prod)
      omega
    obtain ⟨j,hj,hsmall⟩ := small
    let T := V.erase j
    have sub : T ⊆ V := Finset.erase_subset _ _
    have ct : T.card = n := by simp [T, Finset.card_erase_of_mem hj, hc]
    have old := ih T ct (fun Z hz => bound Z (fun ⦃k⦄ hk => sub (hz hk)))
    have eq : V.biUnion K = T.biUnion K ∪ leaf K V j := by
      ext i
      constructor
      · intro hi
        by_cases hit : i ∈ T.biUnion K
        · exact Finset.mem_union_left _ hit
        obtain ⟨k,hk,hik⟩ := Finset.mem_biUnion.mp hi
        have kj : k = j := by
          by_contra ne
          exact hit (Finset.mem_biUnion.mpr ⟨k, Finset.mem_erase.mpr ⟨ne,hk⟩, hik⟩)
        subst k
        exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hik,hit⟩)
      · intro hi
        rcases Finset.mem_union.mp hi with h | h
        · obtain ⟨k,hk,hik⟩ := Finset.mem_biUnion.mp h
          exact Finset.mem_biUnion.mpr ⟨k,sub hk,hik⟩
        · exact Finset.mem_biUnion.mpr ⟨j,hj,(Finset.mem_sdiff.mp h).1⟩
    calc
      (V.biUnion K).card ≤ (T.biUnion K).card + (leaf K V j).card := by
        rw [eq]
        exact Finset.card_union_le _ _
      _ ≤ allowance b (n+1) := Nat.add_le_add old hsmall

theorem deletion_shadow_charge [Fintype I] (f : Finset I → Bool) (s b : ℕ)
    (hs : 3 ≤ s)
    (reject : ∀ Z, f Z = false →
      (goodAdd f Z).card + (s-1) * (goodDel f Z).card ≤ s)
    (accept : ∀ Z, f Z = true → (badDel f Z).card ≤ b)
    (S U : Finset I) (dis : Disjoint S U) (hS : f S = true)
    (free : ∀ j ∈ U, f (insert j S) = true) :
    (S.filter fun i => ∃ V : Finset I, V ⊆ U ∧ f ((S ∪ V).erase i) = false).card ≤
      (badDel f S).card + allowance b U.card := by
  classical
  obtain ⟨sq,ex⟩ := rules f s hs reject
  let K (j : I) := S.filter fun i =>
    f (S.erase i) = true ∧ f (insert j (S.erase i)) = false
  have top (V : Finset I) (hv : V ⊆ U) : f (S ∪ V) = true :=
    fill sq S V hS (fun k hk => free k (hv hk))
  have cap (V : Finset I) (sub : V ⊆ U) : (∑ j ∈ V, (leaf K V j).card) ≤ b := by
    have pd : (V : Set I).PairwiseDisjoint (leaf K V) := by
      intro j hj k hk jk
      apply Finset.disjoint_left.mpr
      intro i hij hik
      exact (Finset.mem_sdiff.mp hij).2 (Finset.mem_biUnion.mpr
        ⟨k, Finset.mem_erase.mpr ⟨Ne.symm jk,hk⟩, (Finset.mem_sdiff.mp hik).1⟩)
    calc
      (∑ j ∈ V, (leaf K V j).card) = (V.biUnion (leaf K V)).card :=
        (Finset.card_biUnion pd).symm
      _ ≤ (badDel f (S ∪ V)).card := by
        apply Finset.card_le_card
        intro i hit
        obtain ⟨j,hj,hpriv⟩ := Finset.mem_biUnion.mp hit
        obtain ⟨hk,unique⟩ := Finset.mem_sdiff.mp hpriv
        obtain ⟨hi,base,bad⟩ := Finset.mem_filter.mp hk
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_union_left _ hi, ?_⟩
        apply unique_exposed sq ex S V (dis.mono_right sub)
          (fun T hT => top T (fun ⦃k⦄ hz => sub (hT hz))) i j hi hj base bad
        intro t ht tj
        by_contra hn
        have hfalse : f (insert t (S.erase i)) = false := by simpa using hn
        exact unique (Finset.mem_biUnion.mpr
          ⟨t, Finset.mem_erase.mpr ⟨tj,ht⟩, Finset.mem_filter.mpr ⟨hi,base,hfalse⟩⟩)
      _ ≤ b := accept _ (top V sub)
  have cover : (S.filter fun i => ∃ V : Finset I, V ⊆ U ∧ f ((S ∪ V).erase i) = false)
      ⊆ badDel f S ∪ U.biUnion K := by
    intro i hit
    obtain ⟨hi,V,sub,hbad⟩ := Finset.mem_filter.mp hit
    by_cases h : f (S.erase i) = false
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,h⟩)
    apply Finset.mem_union_right
    by_contra hn
    have base : f (S.erase i) = true := by simpa using h
    have low := fill sq (S.erase i) V base (by
      intro t ht
      by_contra hn'
      have hfalse : f (insert t (S.erase i)) = false := by simpa using hn'
      exact hn (Finset.mem_biUnion.mpr ⟨t,sub ht,Finset.mem_filter.mpr ⟨hi,base,hfalse⟩⟩))
    have iv : i ∉ V := fun hm => Finset.disjoint_left.mp dis hi (sub hm)
    have eq : (S ∪ V).erase i = S.erase i ∪ V := by
      ext k
      by_cases ki : k = i
      · subst k; simp [iv]
      · simp [ki]
    rw [eq,low] at hbad
    cases hbad
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add le_rfl (erosion K b U cap)))

theorem deletion_shadow_bound [Fintype I] (f : Finset I → Bool) (s b : ℕ)
    (hs : 3 ≤ s)
    (reject : ∀ Z, f Z = false →
      (goodAdd f Z).card + (s-1) * (goodDel f Z).card ≤ s)
    (accept : ∀ Z, f Z = true → (badDel f Z).card ≤ b)
    (S U : Finset I) (dis : Disjoint S U) (hS : f S = true)
    (free : ∀ j ∈ U, f (insert j S) = true) :
    (S.filter fun i => ∃ V : Finset I, V ⊆ U ∧ f ((S ∪ V).erase i) = false).card ≤
      b + allowance b U.card :=
  (deletion_shadow_charge f s b hs reject accept S U dis hS free).trans
    (Nat.add_le_add (accept S hS) le_rfl)

private theorem allowance_ceiling (b n : ℕ) : allowance b n ≤ allowance b b := by
  have mono : Monotone (allowance b) := monotone_nat_of_le_succ (by
    intro k
    change allowance b k ≤ allowance b k + b / (k+1)
    omega)
  induction n with
  | zero => exact mono (Nat.zero_le _)
  | succ n ih =>
    by_cases h : n+1 ≤ b
    · exact mono h
    · change allowance b n + b / (n+1) ≤ allowance b b
      simpa only [Nat.div_eq_of_lt (show b < n+1 by omega), Nat.add_zero] using ih

/-- At side ratio `s-1`, every accepting input has a certificate whose weighted
width is at most the pointwise accepting budget plus a dimension-free harmonic
surcharge. `B` consists of required ones and `G` of required zeros. -/
theorem priced_accepting_certificate [Fintype I] (f : Finset I → Bool) (s : ℕ)
    (hs : 3 ≤ s)
    (reject : ∀ Z, f Z = false →
      (goodAdd f Z).card + (s-1) * (goodDel f Z).card ≤ s)
    (accept : ∀ Z, f Z = true →
      (badAdd f Z).card + (s-1) * (badDel f Z).card ≤ (s-1)*s)
    (X : Finset I) (hx : f X = true) :
    ∃ B G : Finset I, B ⊆ X ∧ Disjoint X G ∧
      (∀ Y : Finset I, B ⊆ Y → Disjoint Y G → f Y = true) ∧
      G.card + (s-1)*B.card ≤ (s-1)*(s + allowance s s) := by
  classical
  let Box (B : Finset I) := ∀ Y : Finset I, B ⊆ Y → Y ⊆ X → f Y = true
  have shrink : ∀ n : ℕ, ∀ S : Finset I, S.card = n → S ⊆ X → Box S →
      ∃ B : Finset I, B ⊆ X ∧ Box B ∧ ∀ i ∈ B, ¬ Box (B.erase i) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S hc sub ok
      by_cases done_ : ∀ i ∈ S, ¬ Box (S.erase i)
      · exact ⟨S,sub,ok,done_⟩
      · obtain ⟨i,hi,go⟩ : ∃ i ∈ S, Box (S.erase i) := by
          by_contra! h
          exact done_ h
        have pos : 0 < S.card := Finset.card_pos.mpr ⟨i,hi⟩
        have lt : (S.erase i).card < n := by rw [Finset.card_erase_of_mem hi]; omega
        exact ih _ lt _ rfl (by intro k hk; exact sub (Finset.mem_erase.mp hk).2) go
  obtain ⟨B,hBX,boxB,essential⟩ := shrink X.card X rfl Finset.Subset.rfl (by
    intro Y hXY hYX
    rwa [Finset.Subset.antisymm hYX hXY])
  let U := X \ B
  have dis : Disjoint B U := by
    apply Finset.disjoint_left.mpr
    intro k hk hu
    exact (Finset.mem_sdiff.mp hu).2 hk
  have hB : f B = true := boxB B Finset.Subset.rfl hBX
  have free (j : I) (hj : j ∈ U) : f (insert j B) = true := by
    apply boxB
    · intro k hk; exact Finset.mem_insert_of_mem hk
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact (Finset.mem_sdiff.mp hj).1
      · exact hBX hk
  have exposed (i : I) (hi : i ∈ B) :
      ∃ V : Finset I, V ⊆ U ∧ f ((B ∪ V).erase i) = false := by
    have fail := essential i hi
    change ¬ (∀ Y : Finset I, B.erase i ⊆ Y → Y ⊆ X → f Y = true) at fail
    push_neg at fail
    obtain ⟨Y,hBY,hYX,hn⟩ := fail
    have bad : f Y = false := by simpa using hn
    have absent : i ∉ Y := by
      intro im
      have ok := boxB Y (by
        intro k hk
        by_cases e : k = i
        · simpa only [e] using im
        · exact hBY (Finset.mem_erase.mpr ⟨e,hk⟩)) hYX
      rw [ok] at bad
      cases bad
    refine ⟨Y \ B, ?_, ?_⟩
    · intro k hk
      obtain ⟨hy,hb⟩ := Finset.mem_sdiff.mp hk
      exact Finset.mem_sdiff.mpr ⟨hYX hy,hb⟩
    · have e : (B ∪ (Y \ B)).erase i = Y := by
        ext k
        constructor
        · intro hk
          obtain ⟨ne,hu⟩ := Finset.mem_erase.mp hk
          rcases Finset.mem_union.mp hu with hb | hy
          · exact hBY (Finset.mem_erase.mpr ⟨ne,hb⟩)
          · exact (Finset.mem_sdiff.mp hy).1
        · intro hk
          have ne : k ≠ i := by rintro rfl; exact absent hk
          apply Finset.mem_erase.mpr
          refine ⟨ne, ?_⟩
          by_cases hb : k ∈ B
          · exact Finset.mem_union_left _ hb
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hk,hb⟩)
      rwa [e]
  have bcap (Z : Finset I) (hz : f Z = true) : (badDel f Z).card ≤ s := by
    by_contra! lt
    have h := Nat.mul_lt_mul_of_pos_left lt (show 0 < s-1 by omega)
    have c := accept Z hz
    omega
  have shadow := deletion_shadow_charge f s s hs reject bcap B U dis hB free
  have small : B.card ≤ (badDel f B).card + allowance s s := by
    refine (Finset.card_le_card ?_).trans (shadow.trans (Nat.add_le_add le_rfl
      (allowance_ceiling s U.card)))
    intro i hi
    exact Finset.mem_filter.mpr ⟨hi,exposed i hi⟩
  refine ⟨B,badAdd f B,hBX,?_,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro j hj hg
    obtain ⟨_,out,hbad⟩ := Finset.mem_filter.mp hg
    have ok := free j (Finset.mem_sdiff.mpr ⟨hj,out⟩)
    rw [ok] at hbad
    cases hbad
  · intro Y sub hd
    have ok := fill (rules f s hs reject).1 B Y hB (by
      intro j hj
      by_cases mem : j ∈ B
      · simpa only [Finset.insert_eq_of_mem mem] using hB
      · by_contra hn
        exact Finset.disjoint_left.mp hd hj (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,mem,by simpa using hn⟩))
    simpa only [Finset.union_eq_right.mpr sub] using ok
  · have cost := Nat.mul_le_mul_left (s-1) small
    have cap := accept B hB
    rw [Nat.mul_add] at cost ⊢
    omega

end DeletionShadow



end Problem

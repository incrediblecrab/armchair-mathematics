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

namespace GateNetwork

noncomputable def cost {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (w : I → ℕ) (x : I → Bool) : ℕ :=
  ∑ i, if f (flip x {i}) ≠ f x then w i else 0

def rows {I K : Type} (g : I → (K → Bool) → Bool)
    (x : I × K → Bool) (i : I) : Bool := g i (fun k => x (i,k))

private theorem count_edges {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) :
    sensitivityAt f x = ∑ i, if f (flip x {i}) ≠ f x then 1 else 0 := by
  classical
  simp only [sensitivityAt, Finset.card_eq_sum_ones, Finset.sum_filter]

private theorem chain {I K : Type} [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool) (g : I → (K → Bool) → Bool) (x : I × K → Bool) :
    sensitivityAt (fun z => f (rows g z)) x =
      cost f (fun i => sensitivityAt (g i) (fun k => x (i,k))) (rows g x) := by
  classical
  let v := rows g x
  let r (i : I) (k : K) := x (i,k)
  have opp {a b : Bool} (h : a ≠ b) : a = !b := by
    cases a <;> cases b <;> simp_all
  have edge (i : I) (k : K) :
      f (rows g (flip x {(i,k)})) ≠ f v ↔
      f (flip v {i}) ≠ f v ∧ g i (flip (r i) {k}) ≠ g i (r i) := by
    have here : rows g (flip x {(i,k)}) i = g i (flip (r i) {k}) := by
      apply congrArg (g i)
      funext l
      simp [flip, r]
    have away (j : I) (hj : j ≠ i) : rows g (flip x {(i,k)}) j = v j := by
      apply congrArg (g j)
      funext l
      simp [flip, hj]
    by_cases h : g i (flip (r i) {k}) = g i (r i)
    · have e : rows g (flip x {(i,k)}) = v := by
        funext j
        by_cases hj : j = i
        · subst j
          exact here.trans h
        · exact away j hj
      simp [e, h]
    · have e : rows g (flip x {(i,k)}) = flip v {i} := by
        funext j
        by_cases hj : j = i
        · subst j
          have t : g i (flip (r i) {k}) = !(v i) := opp h
          simpa [flip] using here.trans t
        · simpa [flip, hj] using away j hj
      simp [e, h]
  rw [count_edges, Fintype.sum_prod_type]
  change (∑ i, ∑ k, if f (rows g (flip x {(i,k)})) ≠ f v then 1 else 0) =
    ∑ i, if f (flip v {i}) ≠ f v then sensitivityAt (g i) (r i) else 0
  apply Finset.sum_congr rfl
  intro i _
  simp only [edge]
  by_cases h : f (flip v {i}) ≠ f v <;> simp [h, count_edges]

structure Plan (T I : Type) [Fintype I] (p q : T → ℕ) (s b : ℕ) where
  gate : T → (I → Bool) → Bool
  kind : T → I → T
  zero : ∀ a, gate a (fun _ => false) = false
  budget : ∀ a x, cost (gate a) (fun i => p (kind a i)) x ≤ s * p a
  useRow : (a : T) → Fin b × Fin (q a) → Finset I
  hit : ∀ a j, gate a (flip (fun _ => false) (useRow a j)) ≠ gate a (fun _ => false)
  tag : (a : T) → (i : I) → Fin b × Fin (q a) → Fin (q (kind a i))
  uniqueTag : ∀ a i j l, i ∈ useRow a j → i ∈ useRow a l →
    tag a i j = tag a i l → j = l

structure Layer (T K U : Type) [Fintype K] (p q : T → ℕ) (D : ℕ) where
  fn : T → (K → Bool) → Bool
  zero : ∀ a, fn a (fun _ => false) = false
  budget : ∀ a, sensitivity (fn a) ≤ D * p a
  block : (a : T) → U × Fin (q a) → Finset K
  hit : ∀ a j, fn a (flip (fun _ => false) (block a j)) ≠ fn a (fun _ => false)
  sep : ∀ a, Pairwise fun j l => Disjoint (block a j) (block a l)

private noncomputable def advance {T I K U : Type} [Fintype I] [Fintype K]
    {p q : T → ℕ} {s b D : ℕ} (P : Plan T I p q s b) (R : Layer T K U p q D) :
    Layer T (I × K) (Fin b × U) p q (D*s) := by
  classical
  let g (a : T) (i : I) := R.fn (P.kind a i)
  let root (a : T) (x : I × K → Bool) := P.gate a (rows (g a) x)
  let occ (a : T) (j : (Fin b × U) × Fin (q a)) : Fin b × Fin (q a) := (j.1.1,j.2)
  let key (a : T) (i : I) (j : (Fin b × U) × Fin (q a)) :
      U × Fin (q (P.kind a i)) := (j.1.2, P.tag a i (occ a j))
  let B (a : T) (j : (Fin b × U) × Fin (q a)) : Finset (I × K) :=
    Finset.univ.filter fun v =>
      v.1 ∈ P.useRow a (occ a j) ∧ v.2 ∈ R.block (P.kind a v.1) (key a v.1 j)
  have rz (a : T) : rows (g a) (fun _ => false) = fun _ => false := by
    funext i
    exact R.zero _
  refine ⟨root, fun a => ?_, fun a => ?_, B, fun a j => ?_, fun a => ?_⟩
  · change P.gate a (rows (g a) (fun _ => false)) = false
    rw [rz, P.zero]
  · unfold sensitivity
    apply Finset.sup_le
    intro x _
    let v := rows (g a) x
    calc
      sensitivityAt (root a) x =
          cost (P.gate a) (fun i => sensitivityAt (g a i) (fun k => x (i,k))) v :=
        chain _ _ _
      _ ≤ D * cost (P.gate a) (fun i => p (P.kind a i)) v := by
        unfold cost
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        by_cases h : P.gate a (flip v {i}) ≠ P.gate a v
        · simp only [if_pos h]
          exact le_trans (Finset.le_sup (f := sensitivityAt (g a i)) (Finset.mem_univ _))
            (R.budget (P.kind a i))
        · simp [h]
      _ ≤ D * (s * p a) := Nat.mul_le_mul_left D (P.budget a v)
      _ = _ := (Nat.mul_assoc _ _ _).symm
  · have eff : rows (g a) (flip (fun _ => false) (B a j)) =
        flip (fun _ => false) (P.useRow a (occ a j)) := by
      funext i
      by_cases hi : i ∈ P.useRow a (occ a j)
      · have rowEq : (fun k => flip (fun _ => false) (B a j) (i,k)) =
            flip (fun _ => false) (R.block (P.kind a i) (key a i j)) := by
          funext k
          simp [flip, B, hi]
        change R.fn (P.kind a i) _ = _
        rw [rowEq]
        have hn := R.hit (P.kind a i) (key a i j)
        rw [R.zero] at hn
        have bt (t : Bool) (h : t ≠ false) : t = true := by cases t <;> simp_all
        simpa [flip, hi] using bt _ hn
      · have rowEq : (fun k => flip (fun _ => false) (B a j) (i,k)) =
            fun _ => false := by
          funext k
          simp [flip, B, hi]
        change R.fn (P.kind a i) _ = _
        rw [rowEq, R.zero]
        simp [flip, hi]
    change P.gate a (rows (g a) _) ≠ P.gate a (rows (g a) _)
    rw [eff, rz]
    exact P.hit a _
  · intro j l hn
    apply Finset.disjoint_left.mpr
    rintro ⟨i,k⟩ hj hl
    have hj' : i ∈ P.useRow a (occ a j) ∧ k ∈ R.block (P.kind a i) (key a i j) := by
      simpa [B] using hj
    have hl' : i ∈ P.useRow a (occ a l) ∧ k ∈ R.block (P.kind a i) (key a i l) := by
      simpa [B] using hl
    have diff : key a i j ≠ key a i l := by
      intro he
      have tg := congrArg (fun z : U × Fin (q (P.kind a i)) => z.2) he
      have t := P.uniqueTag a i (occ a j) (occ a l) hj'.1 hl'.1 tg
      have h₁ := congrArg (fun z : Fin b × Fin (q a) => z.1) t
      have h₂ := congrArg (fun z : U × Fin (q (P.kind a i)) => z.1) he
      have h₃ := congrArg (fun z : Fin b × Fin (q a) => z.2) t
      exact hn (Prod.ext (Prod.ext h₁ h₂) h₃)
    exact Finset.disjoint_left.mp (R.sep _ diff) hj'.2 hl'.2

private noncomputable def initial {T : Type} (p q : T → ℕ) (Q : ℕ)
    (hp : ∀ a, 1 ≤ p a) (hq : ∀ a, q a ≤ Q) : Layer T (Fin Q) Unit p q Q := by
  classical
  let pos (a : T) (j : Fin (q a)) : Fin Q := ⟨j.val, lt_of_lt_of_le j.isLt (hq a)⟩
  let f (_ : T) (x : Fin Q → Bool) := decide (∃ i, x i = true)
  refine ⟨f, ?_, ?_, fun a j => {pos a j.2}, ?_, ?_⟩
  · intro a
    simp [f]
  · intro a
    unfold sensitivity
    apply Finset.sup_le
    intro x _
    have h : sensitivityAt (f a) x ≤ Q := by
      unfold sensitivityAt
      exact (Finset.card_le_univ _).trans (by simp)
    exact h.trans (by simpa using Nat.mul_le_mul_left Q (hp a))
  · intro a j
    have he : ∃ i, flip (fun _ : Fin Q => false) {pos a j.2} i = true :=
      ⟨pos a j.2, by simp [flip]⟩
    simp [f, he]
  · intro a j l hn
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have e := (Finset.mem_singleton.mp hi).symm.trans (Finset.mem_singleton.mp hj)
    have hval := congrArg (fun z : Fin Q => z.val) e
    exact hn (Prod.ext (Subsingleton.elim _ _) (Fin.ext hval))

theorem network_growth {T I : Type} [Fintype I] {p q : T → ℕ} {s b : ℕ}
    (H : Plan T I p q s b) (Q : ℕ) (hp : ∀ a, 1 ≤ p a) (hq : ∀ a, q a ≤ Q)
    (n : ℕ) :
    ∃ (K U : Type) (fk : Fintype K) (fu : Fintype U),
      @Fintype.card U fu = b^n ∧ Nonempty (@Layer T K U fk p q (Q*s^n)) := by
  induction n with
  | zero =>
    refine ⟨Fin Q, Unit, inferInstance, inferInstance, by simp, ?_⟩
    simpa using (show Nonempty (Layer T (Fin Q) Unit p q Q) from
      ⟨initial p q Q hp hq⟩)
  | succ n ih =>
    obtain ⟨K,U,fk,fu,hU,⟨r⟩⟩ := ih
    letI : Fintype K := fk
    letI : Fintype U := fu
    refine ⟨I × K, Fin b × U, inferInstance, inferInstance, ?_, ?_⟩
    · simp [Fintype.card_prod, hU, pow_succ, Nat.mul_comm]
    · simpa only [pow_succ, Nat.mul_assoc] using
        (show Nonempty (Layer T (I × K) (Fin b × U) p q ((Q*s^n)*s)) from
          ⟨advance H r⟩)

private theorem indexed_le {J K : Type} [Fintype J] [Fintype K]
    (f : (K → Bool) → Bool) (x : K → Bool) (B : J → Finset K)
    (hit : ∀ j, f (flip x (B j)) ≠ f x)
    (sep : Pairwise fun j l => Disjoint (B j) (B l)) :
    Fintype.card J ≤ blockSensitivity f := by
  classical
  have ne (j : J) : (B j).Nonempty := by
    by_contra hn
    apply hit j
    apply congrArg f
    funext k
    exact if_neg (fun hk => hn ⟨k,hk⟩)
  have inj : Function.Injective B := by
    intro j l he
    by_contra h
    obtain ⟨i,hi⟩ := ne j
    have hl : i ∈ B l := he ▸ hi
    exact Finset.disjoint_left.mp (sep h) hi hl
  let C := Finset.univ.image B
  have good :
      (∀ A ∈ C, ∀ D ∈ C, A ≠ D → Disjoint A D) ∧
        (∀ A ∈ C, A.Nonempty ∧ f (flip x A) ≠ f x) := by
    constructor
    · intro A hA D hD h
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hD
      exact sep (fun he => h (congrArg B he))
    · intro A hA
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hA
      exact ⟨ne j, hit j⟩
  have size : C.card = Fintype.card J := by
    simp [C, Finset.card_image_of_injective _ inj]
  refine le_trans ?_ (Finset.le_sup (f := blockSensitivityAt f) (Finset.mem_univ x))
  rw [← size]
  unfold blockSensitivityAt
  refine le_trans ?_ (Finset.le_sup (Finset.mem_univ C))
  split_ifs with h
  · exact le_rfl
  · exact False.elim (h good)

private theorem fin_realize {J K : Type} [Fintype J] [Fintype K]
    (f : (K → Bool) → Bool) (B : J → Finset K)
    (hit : ∀ j, f (flip (fun _ => false) (B j)) ≠ f (fun _ => false))
    (sep : Pairwise fun j l => Disjoint (B j) (B l)) :
    ∃ g : (Fin (Fintype.card K) → Bool) → Bool,
      sensitivity g ≤ sensitivity f ∧ Fintype.card J ≤ blockSensitivity g := by
  classical
  let e := Fintype.equivFin K
  let g (x : Fin (Fintype.card K) → Bool) := f (fun i => x (e i))
  refine ⟨g, ?_, ?_⟩
  · unfold sensitivity
    apply Finset.sup_le
    intro x _
    refine le_trans ?_ (Finset.le_sup (f := sensitivityAt f)
      (Finset.mem_univ (fun i => x (e i))))
    rw [count_edges g x, count_edges f]
    let d (u : Fin (Fintype.card K)) : ℕ := if g (flip x {u}) ≠ g x then 1 else 0
    calc
      (∑ u, d u) = ∑ i : K, d (e i) := (e.sum_comp d).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        have tr : (fun l => flip x {e i} (e l)) = flip (fun l => x (e l)) {i} := by
          funext l
          by_cases h : l = i
          · subst l
            simp [flip]
          · have hn : e l ≠ e i := fun he => h (e.injective he)
            simp [flip, h, hn]
        simp only [d, g, tr]
  · let D (j : J) := (B j).map e.toEmbedding
    have memD (i : K) (j : J) : e i ∈ D j ↔ i ∈ B j := by
      constructor
      · intro h
        obtain ⟨k,hk,he⟩ := Finset.mem_map.mp h
        have hki : k = i := e.injective he
        exact hki ▸ hk
      · intro hi
        exact Finset.mem_map.mpr ⟨i,hi,rfl⟩
    apply indexed_le g (fun _ => false) D
    · intro j
      have tr : (fun k => flip (fun _ => false) (D j) (e k)) =
          flip (fun _ => false) (B j) := by
        funext k
        simp only [flip, memD]
      change f (fun k => flip (fun _ => false) (D j) (e k)) ≠ f (fun _ => false)
      rw [tr]
      exact hit j
    · intro j l h
      apply Finset.disjoint_left.mpr
      intro u hj hl
      obtain ⟨i,rfl⟩ := e.surjective u
      exact Finset.disjoint_left.mp (sep h) ((memD i j).mp hj) ((memD i l).mp hl)

private theorem escape {t b : ℕ} (ht : t < b) (A : ℕ) :
    ∃ n : ℕ, A * t^n < b^n := by
  by_cases hz : t = 0
  · subst t
    exact ⟨1, by simpa using ht⟩
  have gain (n : ℕ) : (t+n) * t^n ≤ t * b^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h : (t+(n+1))*t ≤ (t+n)*b := calc
        (t+(n+1))*t ≤ (t+n)*(t+1) := by nlinarith only [Nat.zero_le n]
        _ ≤ (t+n)*b := Nat.mul_le_mul_left _ ht
      have h₁ := Nat.mul_le_mul_right (t^n) h
      have h₂ := Nat.mul_le_mul_right b ih
      simp only [pow_succ]
      nlinarith only [h₁,h₂]
  let n := t*A
  refine ⟨n, ?_⟩
  by_contra! h
  have h₁ := gain n
  have h₂ := Nat.mul_le_mul_left t h
  have gap : t*A < t+n := by dsimp [n]; omega
  have h₃ := mul_lt_mul_of_pos_right gap (pow_pos (Nat.pos_of_ne_zero hz) n)
  nlinarith only [h₁,h₂,h₃]

/-- A plan whose packing grows faster than the square of its sensitivity
refutes the uniform real bound, even if its gates have different types. -/
theorem notP_of_plan {T I : Type} [Fintype I] {p q : T → ℕ} {s b : ℕ}
    (H : Plan T I p q s b) (Q : ℕ) (hp : ∀ a, 1 ≤ p a) (hq : ∀ a, q a ≤ Q)
    (a : T) (ha : 0 < q a) (growth : s^2 < b) : ¬ P := by
  classical
  rintro ⟨C,hC⟩
  obtain ⟨M,hM⟩ := exists_nat_gt C
  have bound (n : ℕ) : b^n ≤ (M*(Q*p a)^2)*(s^2)^n := by
    obtain ⟨K,U,fk,fu,hU,⟨r⟩⟩ := network_growth H Q hp hq n
    letI : Fintype K := fk
    letI : Fintype U := fu
    obtain ⟨g,gs,gb⟩ := fin_realize (r.fn a) (r.block a) (r.hit a) (r.sep a)
    have low : b^n * q a ≤ blockSensitivity g := by
      simpa [Fintype.card_prod, hU] using gb
    have hs : sensitivity g ≤ Q*s^n*p a := gs.trans (r.budget a)
    have hm : (blockSensitivity g : ℝ) ≤ (M : ℝ) * (sensitivity g : ℝ)^2 :=
      (hC _ g).trans (mul_le_mul_of_nonneg_right hM.le (sq_nonneg _))
    have ht : blockSensitivity g ≤ M*(sensitivity g)^2 := by exact_mod_cast hm
    have he : (s^2)^n = (s^n)^2 := calc
      (s^2)^n = s^(2*n) := (pow_mul _ _ _).symm
      _ = s^(n*2) := by rw [Nat.mul_comm 2 n]
      _ = (s^n)^2 := pow_mul _ _ _
    calc
      b^n = b^n * 1 := (Nat.mul_one _).symm
      _ ≤ b^n * q a := Nat.mul_le_mul_left _ ha
      _ ≤ blockSensitivity g := low
      _ ≤ M*(sensitivity g)^2 := ht
      _ ≤ M*(Q*s^n*p a)^2 := by gcongr
      _ = _ := by rw [he]; ring
  obtain ⟨n,hn⟩ := escape growth (M*(Q*p a)^2)
  exact (not_lt_of_ge (bound n)) hn

end GateNetwork



end Problem

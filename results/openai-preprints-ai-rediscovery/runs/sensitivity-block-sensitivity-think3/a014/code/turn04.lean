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

namespace GuardSeparatorCount

variable {R : Type} [DecidableEq R]

def Rigid (G : R → R → ℕ) (a : ℕ) (S : Finset R) : Prop :=
  ∃ H ⊆ S, H.card ≤ a ∧
    ∀ j ∈ S, j ∉ H → ∀ i ∈ S, i ≠ j → 1 ≤ G i j

def Splits (G : R → R → ℕ) (S : Finset R) : Prop :=
  ∃ A B C : Finset R, A ∪ B ∪ C = S ∧
    A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
    C.card ≤ 1 ∧ ∀ i ∈ A, ∀ j ∈ B, 2 ≤ G i j + G j i

private def debt (G : R → R → ℕ) (i j : R) : ℤ :=
  if i = j then 0 else 1 - (G i j : ℤ)

private def rect (G : R → R → ℕ) (S T : Finset R) : ℤ :=
  ∑ i ∈ S, ∑ j ∈ T, debt G i j

private theorem line_formula (S : Finset R) {p : R} (hp : p ∈ S) (w : R → ℕ) :
    (∑ i ∈ S, if i = p then (0 : ℤ) else 1 - (w i : ℤ)) =
      (S.card : ℤ) - 1 - ∑ i ∈ S.erase p, (w i : ℤ) := by
  have hn : 0 < S.card := Finset.card_pos.mpr ⟨p, hp⟩
  have he := Finset.card_erase_of_mem hp
  have hc : ((S.erase p).card : ℤ) = (S.card : ℤ) - 1 := by omega
  calc
    _ = (∑ i ∈ S.erase p, if i = p then (0 : ℤ) else 1 - (w i : ℤ)) +
          (if p = p then (0 : ℤ) else 1 - (w p : ℤ)) :=
      (Finset.sum_erase_add S _ hp).symm
    _ = ∑ i ∈ S.erase p, ((1 : ℤ) - (w i : ℤ)) := by
      rw [if_pos rfl, add_zero]
      exact Finset.sum_congr rfl fun i hi => if_neg (Finset.mem_erase.mp hi).1
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hc]

private theorem rigid_debt (G : R → R → ℕ) (a : ℕ) (S : Finset R)
    (hn : S.Nonempty) (hr : Rigid G a S) :
    rect G S S ≤ (a : ℤ) * ((S.card : ℤ) - 1) := by
  obtain ⟨H, hHS, hsize, hall⟩ := hr
  have hp := Finset.card_pos.mpr hn
  have col (j : R) (hj : j ∈ S) :
      (∑ i ∈ S, debt G i j) ≤ if j ∈ H then (S.card : ℤ) - 1 else 0 := by
    by_cases h : j ∈ H
    · rw [if_pos h]
      unfold debt
      rw [line_formula S hj (fun i => G i j)]
      exact sub_le_self _ (Finset.sum_nonneg fun _ _ => by positivity)
    · rw [if_neg h]
      apply Finset.sum_nonpos
      intro i hi
      by_cases e : i = j
      · simp [debt, e]
      · have hb := hall j hj h i hi e
        simp only [debt, if_neg e]
        omega
  have hfilter : (S.filter fun j => j ∈ H) = H := by
    ext j
    exact Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨hHS h, h⟩⟩
  unfold rect
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ j ∈ S, (if j ∈ H then (S.card : ℤ) - 1 else 0) :=
      Finset.sum_le_sum col
    _ = (H.card : ℤ) * ((S.card : ℤ) - 1) := by
      rw [← Finset.sum_filter, hfilter]
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hsize) (by omega)

private theorem left_add (G : R → R → ℕ) {A B : Finset R}
    (h : Disjoint A B) (T : Finset R) :
    rect G (A ∪ B) T = rect G A T + rect G B T := by
  simp only [rect, Finset.sum_union h]

private theorem right_add (G : R → R → ℕ) {A B : Finset R}
    (h : Disjoint A B) (T : Finset R) :
    rect G T (A ∪ B) = rect G T A + rect G T B := by
  simp only [rect, Finset.sum_union h, Finset.sum_add_distrib]

private theorem split_debt (G : R → R → ℕ) (A B C : Finset R)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (hc : C.card ≤ 1) (cross : ∀ i ∈ A, ∀ j ∈ B, 2 ≤ G i j + G j i) :
    rect G (A ∪ B ∪ C) (A ∪ B ∪ C) ≤
      rect G (A ∪ C) (A ∪ C) + rect G (B ∪ C) (B ∪ C) := by
  have habc : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hac, hbc⟩
  have zero : rect G C C = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    have e : i = j := Finset.card_le_one.mp hc i hi j hj
    simp [debt, e]
  have hx : rect G A B + rect G B A ≤ 0 := by
    unfold rect
    have swap : (∑ j ∈ B, ∑ i ∈ A, debt G j i) =
        ∑ i ∈ A, ∑ j ∈ B, debt G j i := by rw [Finset.sum_comm]
    rw [swap, ← Finset.sum_add_distrib]
    apply Finset.sum_nonpos
    intro i hi
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_nonpos
    intro j hj
    have ne : i ≠ j := by
      rintro rfl
      exact Finset.disjoint_left.mp hab hi hj
    have h := cross i hi j hj
    simp only [debt, if_neg ne, if_neg ne.symm]
    omega
  simp only [left_add G habc, left_add G hab, left_add G hac, left_add G hbc,
    right_add G habc, right_add G hab, right_add G hac, right_add G hbc, zero]
  linarith only [hx]

private theorem hereditary_debt (G : R → R → ℕ) (a : ℕ) (F : Finset R)
    (hn : F.Nonempty)
    (resolve : ∀ S ⊆ F, S.Nonempty → Rigid G a S ∨ Splits G S) :
    rect G F F ≤ (a : ℤ) * ((F.card : ℤ) - 1) := by
  have aux : ∀ k : ℕ, ∀ S : Finset R, S.card = k → S ⊆ F → S.Nonempty →
      rect G S S ≤ (a : ℤ) * ((S.card : ℤ) - 1) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro S hk hSF hS
      rcases resolve S hSF hS with hr | hs
      · exact rigid_debt G a S hS hr
      obtain ⟨A, B, C, e, na, nb, hab, hac, hbc, hc, cross⟩ := hs
      subst S
      have habc : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hac, hbc⟩
      have cA := Finset.card_union_of_disjoint hac
      have cB := Finset.card_union_of_disjoint hbc
      have cAB := Finset.card_union_of_disjoint hab
      have cAll := Finset.card_union_of_disjoint habc
      have pa := Finset.card_pos.mpr na
      have pb := Finset.card_pos.mpr nb
      have subA : A ∪ C ⊆ A ∪ B ∪ C := by
        intro i hi
        simp only [Finset.mem_union] at hi ⊢
        tauto
      have subB : B ∪ C ⊆ A ∪ B ∪ C := by
        intro i hi
        simp only [Finset.mem_union] at hi ⊢
        tauto
      have bA := ih (A ∪ C).card (by omega) (A ∪ C) rfl
        (subA.trans hSF) (Finset.card_pos.mp (by omega))
      have bB := ih (B ∪ C).card (by omega) (B ∪ C) rfl
        (subB.trans hSF) (Finset.card_pos.mp (by omega))
      have sizes :
          (((A ∪ C).card : ℤ) - 1) + (((B ∪ C).card : ℤ) - 1) ≤
            ((A ∪ B ∪ C).card : ℤ) - 1 := by omega
      calc
        _ ≤ _ := split_debt G A B C hab hac hbc hc cross
        _ ≤ _ := add_le_add bA bB
        _ ≤ _ := by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left sizes (by positivity)
  exact aux _ F rfl Finset.Subset.rfl hn

theorem separator_guard_bound (G : R → R → ℕ) (F : Finset R) (a g : ℕ)
    (ha : 0 < a) (capacity : ∀ i ∈ F, ∑ j ∈ F.erase i, G i j ≤ g)
    (resolve : ∀ S ⊆ F, S.Nonempty → Rigid G a S ∨ Splits G S) :
    F.card ≤ a + g := by
  by_contra! bad
  have hp : 0 < F.card := by omega
  have upper := hereditary_debt G a F (Finset.card_pos.mp hp) resolve
  have row (i : R) (hi : i ∈ F) :
      (F.card : ℤ) - 1 - g ≤ ∑ j ∈ F, debt G i j := by
    have cap : (∑ j ∈ F.erase i, (G i j : ℤ)) ≤ (g : ℤ) := by
      exact_mod_cast capacity i hi
    calc
      _ ≤ (F.card : ℤ) - 1 - ∑ j ∈ F.erase i, (G i j : ℤ) := by omega
      _ = ∑ j ∈ F, if j = i then (0 : ℤ) else 1 - (G i j : ℤ) :=
        (line_formula F hi (G i)).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases e : i = j
        · subst j; simp [debt]
        · simp only [debt, if_neg e, if_neg (Ne.symm e)]
  have lower : (F.card : ℤ) * ((F.card : ℤ) - 1 - g) ≤ rect G F F := by
    calc
      _ = ∑ _i ∈ F, ((F.card : ℤ) - 1 - g) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum row
  have hm := mul_le_mul_of_nonneg_right
    (show (g : ℤ) + 1 ≤ (F.card : ℤ) - a by omega)
    (show (0 : ℤ) ≤ (F.card : ℤ) - 1 by omega)
  have hg : (g : ℤ) + 1 ≤ (F.card : ℤ) - 1 := by omega
  nlinarith only [lower, upper, hm, hg]

end GuardSeparatorCount

namespace GuardPacking

open GuardSeparatorCount

variable {I R : Type} [DecidableEq I] [DecidableEq R]

def Square (ok : Finset I → Prop) :=
  ∀ X i j, ok X → ok (insert i X) → ok (insert j X) → ok (insert j (insert i X))

def UniqueRepair (ok : Finset I → Prop) :=
  ∀ X k, ok X → ¬ ok (insert k X) → ∀ i j,
    ok (insert i (insert k X)) → ok (insert j (insert k X)) → i = j

inductive Path (ok : Finset I → Prop) (X : Finset I) : Finset I → Prop where
  | start (h : ok X) : Path ok X X
  | step {Y : Finset I} (p : Path ok X Y) (i : I) (h : ok (insert i Y)) :
      Path ok X (insert i Y)

variable {ok : Finset I → Prop} {X Y Z : Finset I}

private theorem good (p : Path ok X Y) : ok Y := by
  cases p with
  | start h => exact h
  | step _ _ h => exact h

private theorem sub (p : Path ok X Y) : X ⊆ Y := by
  induction p with
  | start => exact Finset.Subset.rfl
  | step _ i _ ih => exact ih.trans (Finset.subset_insert i _)

private theorem trans (p : Path ok X Y) (q : Path ok Y Z) : Path ok X Z := by
  induction q with
  | start => exact p
  | step _ i hi ih => exact .step ih i hi

private theorem liftP (sq : Square ok) (p : Path ok X Y) (i : I) (hi : ok (insert i X)) :
    Path ok (insert i X) (insert i Y) := by
  induction p with
  | start => exact .start hi
  | @step T p j hj ih =>
    rw [Finset.insert_comm i j]
    exact .step ih j (sq T i j (good p) (good ih) hj)

private theorem merge (sq : Square ok) (p : Path ok X Y) (q : Path ok X Z) :
    Path ok Y (Y ∪ Z) ∧ Path ok Z (Y ∪ Z) := by
  induction q with
  | start =>
    rw [Finset.union_eq_left.mpr (sub p)]
    exact ⟨.start (good p), p⟩
  | @step T q i hi ih =>
    have v := liftP sq ih.2 i hi
    have e : Y ∪ insert i T = insert i (Y ∪ T) := by
      ext k
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    rw [e]
    exact ⟨.step ih.1 i (good v), v⟩

private theorem ins_sub {T D : Finset I} {i : I} (hi : i ∈ D) (h : T ⊆ D) :
    insert i T ⊆ D := by
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl | hj
  · exact hi
  · exact h hj

private theorem mandatory (sq : Square ok) (ur : UniqueRepair ok)
    (X E : Finset I) (k : I) (hXE : X ⊆ E) (hX : ok X)
    (locked : ¬ ok (insert k X))
    (accessible : ∃ Z ⊆ E, k ∈ Z ∧ Path ok X Z) :
    ∃ t ∈ E, t ∉ X ∧ t ≠ k ∧
      ∀ Z ⊆ E, k ∈ Z → Path ok X Z → t ∈ Z := by
  classical
  let pool := E.powerset.filter fun D => Path ok X D ∧ ¬ ok (insert k D)
  have mem_pool (D : Finset I) :
      D ∈ pool ↔ D ⊆ E ∧ Path ok X D ∧ ¬ ok (insert k D) := by
    simp only [pool, Finset.mem_filter, Finset.mem_powerset]
  have hxpool : X ∈ pool := (mem_pool X).mpr ⟨hXE, .start hX, locked⟩
  obtain ⟨D, hmD, hmax⟩ :=
    Finset.exists_max_image pool (fun D : Finset I => D.card) ⟨X, hxpool⟩
  obtain ⟨hDE, pD, blocked⟩ := (mem_pool D).mp hmD
  have nk : k ∉ D := by
    intro h
    exact blocked (by simpa only [Finset.insert_eq_of_mem h] using good pD)
  have repair (t : I) (ht : t ∈ E) (nt : t ∉ D) (htD : ok (insert t D)) :
      ok (insert t (insert k D)) := by
    rw [Finset.insert_comm t k]
    by_contra hl
    have hm : insert t D ∈ pool :=
      (mem_pool _).mpr ⟨ins_sub ht hDE, .step pD t htD, hl⟩
    have hh : (insert t D).card ≤ D.card := hmax _ hm
    rw [Finset.card_insert_of_notMem nt] at hh
    omega
  have leave {Z : Finset I} (p : Path ok X Z) :
      ¬ Z ⊆ D → ∃ t ∈ Z, t ∉ D ∧ ok (insert t D) := by
    induction p with
    | start => exact fun hn => False.elim (hn (sub pD))
    | @step Y p t ht ih =>
      intro hn
      by_cases hYD : Y ⊆ D
      · have tail : Path ok Y D := by
          simpa only [Finset.union_eq_right.mpr hYD] using (merge sq p pD).1
        exact ⟨t, Finset.mem_insert_self _ _, fun h => hn (ins_sub h hYD),
          good (liftP sq tail t ht)⟩
      · obtain ⟨u, hu, nu, ou⟩ := ih hYD
        exact ⟨u, Finset.mem_insert_of_mem hu, nu, ou⟩
  obtain ⟨Z, hZE, hkZ, pZ⟩ := accessible
  obtain ⟨t, ht, nt, ot⟩ := leave pZ (fun h => nk (h hkZ))
  refine ⟨t, hZE ht, fun hx => nt (sub pD hx), ?_, ?_⟩
  · rintro rfl
    exact blocked ot
  · intro Y hY hkY q
    obtain ⟨u, hu, nu, ou⟩ := leave q (fun h => nk (h hkY))
    have same := ur D k (good pD) blocked t u
      (repair t (hZE ht) nt ot) (repair u (hY hu) nu ou)
    simpa only [same] using hu

private theorem reachCuts (sq : Square ok) (W : R → Finset I) (T : Finset R)
    (alive : ∀ i ∈ T, ok (W i))
    (cut : ∀ A B : Finset R, A ∪ B = T → A.Nonempty → B.Nonempty → Disjoint A B →
      ∃ i ∈ A, ∃ j ∈ B,
        Path ok (W i) (W i ∪ W j) ∧ Path ok (W j) (W i ∪ W j)) :
    ∀ i ∈ T, Path ok (W i) (T.biUnion W) := by
  classical
  intro i hi
  let nice (A : Finset R) := ∀ u ∈ A, Path ok (W u) (A.biUnion W)
  let pool := T.powerset.filter nice
  have mem_pool (A : Finset R) : A ∈ pool ↔ A ⊆ T ∧ nice A := by
    simp only [pool, Finset.mem_filter, Finset.mem_powerset]
  have one : ({i} : Finset R) ∈ pool := by
    apply (mem_pool _).mpr
    refine ⟨Finset.singleton_subset_iff.mpr hi, ?_⟩
    intro u hu
    have e := Finset.mem_singleton.mp hu
    subst u
    simpa using (Path.start (ok := ok) (X := W i) (alive i hi))
  obtain ⟨A, hmA, hmax⟩ :=
    Finset.exists_max_image pool (fun A : Finset R => A.card) ⟨_, one⟩
  obtain ⟨hAT, goodA⟩ := (mem_pool A).mp hmA
  have eq : A = T := by
    by_contra ne
    have extra : ∃ v ∈ T, v ∉ A := by
      by_contra! hall
      exact ne (Finset.Subset.antisymm hAT hall)
    obtain ⟨d, hd, nd⟩ := extra
    have h1 : ({i} : Finset R).card ≤ A.card := hmax _ one
    have na : A.Nonempty := Finset.card_pos.mp (by simpa using h1)
    have nb : (T \ A).Nonempty := ⟨d, Finset.mem_sdiff.mpr ⟨hd, nd⟩⟩
    have ab : A ∪ (T \ A) = T := by
      ext t
      simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro (ht | ht)
        · exact hAT ht
        · exact ht.1
      · intro ht
        by_cases hh : t ∈ A
        · exact Or.inl hh
        · exact Or.inr ⟨ht, hh⟩
    have dis : Disjoint A (T \ A) :=
      Finset.disjoint_left.mpr fun _ h h' => (Finset.mem_sdiff.mp h').2 h
    obtain ⟨u, hu, v, hv, pu, pv⟩ := cut A (T \ A) ab na nb dis
    have m := merge sq (goodA u hu) pu
    have eu : A.biUnion W ∪ (W u ∪ W v) = (insert v A).biUnion W := by
      ext z
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_insert]
      constructor
      · rintro (⟨t, ht, hz⟩ | hz | hz)
        · exact ⟨t, Or.inr ht, hz⟩
        · exact ⟨u, Or.inr hu, hz⟩
        · exact ⟨v, Or.inl rfl, hz⟩
      · rintro ⟨t, ht, hz⟩
        rcases ht with rfl | ht
        · exact Or.inr (Or.inr hz)
        · exact Or.inl ⟨t, ht, hz⟩
    rw [eu] at m
    have hm : insert v A ∈ pool := by
      apply (mem_pool _).mpr
      refine ⟨ins_sub (Finset.mem_sdiff.mp hv).1 hAT, ?_⟩
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact trans pv m.2
      · exact trans (goodA t ht) m.1
    have hh : (insert v A).card ≤ A.card := hmax _ hm
    rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hv).2] at hh
    omega
  subst A
  exact goodA i hi

private theorem boxPath (sq : Square ok) (hx : ok X) (T : Finset I)
    (free : ∀ i ∈ T, ok (insert i X)) : Path ok X (X ∪ T) := by
  induction T using Finset.induction_on with
  | empty => simpa using (Path.start (ok := ok) hx)
  | @insert i T hn ih =>
    have p := ih (fun k hk => free k (Finset.mem_insert_of_mem hk))
    have v := liftP sq p i (free i (Finset.mem_insert_self _ _))
    have e : X ∪ insert i T = insert i (X ∪ T) := by
      ext z
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    rw [e]
    exact .step p i (good v)

noncomputable def guards (ok : Finset I → Prop) (X Y : Finset I) : Finset I := by
  classical
  exact Y.filter fun k => ¬ ok (insert k X)

private theorem memG {k : I} : k ∈ guards ok X Y ↔ k ∈ Y ∧ ¬ ok (insert k X) := by
  classical
  simp only [guards, Finset.mem_filter]

private theorem meetPath (sq : Square ok) (hx : ok X) (hy : ok Y)
    (h : (guards ok X Y).card + (guards ok Y X).card < 2) :
    Path ok X (X ∪ Y) ∧ Path ok Y (X ∪ Y) := by
  classical
  have zero {U V : Finset I} (hu : ok U) (hz : (guards ok U V).card = 0) :
      Path ok U (U ∪ V) := by
    apply boxPath sq hu
    intro k hk
    by_contra hn
    have hp := Finset.card_pos.mpr
      (show (guards ok U V).Nonempty from ⟨k, memG.mpr ⟨hk, hn⟩⟩)
    omega
  have endok : ok (X ∪ Y) := by
    by_cases hz : (guards ok X Y).card = 0
    · exact good (zero hx hz)
    · rw [Finset.union_comm]
      exact good (zero hy (by omega))
  have one {U V : Finset I} (hu : ok U) (hv : ok (U ∪ V))
      (hs : (guards ok U V).card ≤ 1) : Path ok U (U ∪ V) := by
    by_cases hn : (guards ok U V).Nonempty
    · obtain ⟨k, hk⟩ := hn
      have pk : k ∈ V := (memG.mp hk).1
      have p : Path ok U (U ∪ V.erase k) := by
        apply boxPath sq hu
        intro j hj
        by_contra hj'
        have hmem : j ∈ guards ok U V := memG.mpr ⟨(Finset.mem_erase.mp hj).2, hj'⟩
        exact (Finset.mem_erase.mp hj).1 (Finset.card_le_one.mp hs j hmem k hk)
      have eq : insert k (U ∪ V.erase k) = U ∪ V := by
        ext t
        by_cases e : t = k
        · subst t; simp [pk]
        · simp [e]
      rw [← eq] at hv ⊢
      exact .step p k hv
    · exact zero hu (by simp only [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty])
  refine ⟨one hx endok (by omega), ?_⟩
  rw [Finset.union_comm] at endok ⊢
  exact one hy endok (by omega)

def AddCap (ok : Finset I → Prop) (a : ℕ) : Prop :=
  ∀ D U : Finset I, ¬ ok D → (∀ k ∈ U, k ∉ D ∧ ok (insert k D)) → U.card ≤ a

private theorem resolve (sq : Square ok) (ur : UniqueRepair ok) (empty : ¬ ok ∅)
    (W : R → Finset I) (S : Finset R) (a : ℕ) (cap : AddCap ok a)
    (alive : ∀ i ∈ S, ok (W i))
    (apart : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (W i) (W j)) :
    let G := fun i j => (guards ok (W i) (W j)).card
    Rigid G a S ∨ Splits G S := by
  classical
  let G := fun i j => (guards ok (W i) (W j)).card
  change Rigid G a S ∨ Splits G S
  by_cases hs : Splits G S
  · exact Or.inr hs
  left
  have join (C T : Finset R) (e : T ∪ C = S) (d : Disjoint T C) (hc : C.card ≤ 1) :
      ∀ i ∈ T, Path ok (W i) (T.biUnion W) := by
    have incl : T ⊆ S := fun i hi => e ▸ Finset.mem_union_left C hi
    apply reachCuts sq W T (fun i hi => alive i (incl hi))
    intro A B ab na nb dab
    have da : Disjoint A C := d.mono_left (fun i hi => ab ▸ Finset.mem_union_left B hi)
    have db : Disjoint B C := d.mono_left (fun i hi => ab ▸ Finset.mem_union_right A hi)
    have weak : ∃ i ∈ A, ∃ j ∈ B, G i j + G j i < 2 := by
      by_contra! heavy
      exact hs ⟨A, B, C, by rw [ab, e], na, nb, dab, da, db, hc, heavy⟩
    obtain ⟨i, hi, j, hj, h⟩ := weak
    exact ⟨i, hi, j, hj, meetPath sq
      (alive i (incl (ab ▸ Finset.mem_union_left B hi)))
      (alive j (incl (ab ▸ Finset.mem_union_right A hj))) h⟩
  have full := join ∅ S (by simp) (by simp) (by simp)
  have omitRow (l : R) (hl : l ∈ S) : ∀ i ∈ S.erase l,
      Path ok (W i) ((S.erase l).biUnion W) := by
    apply join {l} (S.erase l)
    · ext u
      by_cases eq : u = l
      · subst u; simp [hl]
      · simp [eq]
    · exact Finset.disjoint_left.mpr fun u hu hc =>
        (Finset.mem_erase.mp hu).1 (Finset.mem_singleton.mp hc)
    · simp
  have omSub (l : R) : (S.erase l).biUnion W ⊆ S.biUnion W := by
    intro k hk
    obtain ⟨j, hj, hjk⟩ := Finset.mem_biUnion.mp hk
    exact Finset.mem_biUnion.mpr ⟨j, (Finset.mem_erase.mp hj).2, hjk⟩
  have outside (l : R) (hl : l ∈ S) {k : I} (hk : k ∈ W l) :
      k ∉ (S.erase l).biUnion W := by
    intro h
    obtain ⟨v, hv, hkv⟩ := Finset.mem_biUnion.mp h
    obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hv
    exact Finset.disjoint_left.mp (apart v mem l hl ne) hkv hk
  have propagate (j : R) (hj : j ∈ S) (k : I) (hkj : k ∈ W j)
      (i : R) (hi : i ∈ S) (nij : i ≠ j) (lock : ¬ ok (insert k (W i))) :
      ∀ v ∈ S, v ≠ j → ¬ ok (insert k (W v)) := by
    have hkE : k ∈ S.biUnion W := Finset.mem_biUnion.mpr ⟨j, hj, hkj⟩
    obtain ⟨t, ht, nti, ntk, must⟩ :=
      mandatory sq ur (W i) (S.biUnion W) k (sub (full i hi)) (alive i hi) lock
        ⟨_, Finset.Subset.rfl, hkE, full i hi⟩
    obtain ⟨l, hl, htl⟩ := Finset.mem_biUnion.mp ht
    have el : l = j := by
      by_contra nl
      have ni : i ≠ l := by rintro rfl; exact nti htl
      have pk := omitRow l hl i (Finset.mem_erase.mpr ⟨ni, hi⟩)
      exact outside l hl htl (must _ (omSub l)
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨Ne.symm nl, hj⟩, hkj⟩) pk)
    subst l
    intro v hv nv unlock
    have pv := omitRow j hj v (Finset.mem_erase.mpr ⟨nv, hv⟩)
    have pi := omitRow j hj i (Finset.mem_erase.mpr ⟨nij, hi⟩)
    have pk := Path.step pi k (good (liftP sq pv k unlock))
    have ht' := must _ (ins_sub hkE (omSub j)) (Finset.mem_insert_self _ _) pk
    exact (Finset.mem_insert.mp ht').elim ntk (outside j hj htl)
  let H := S.filter fun j => ∀ i ∈ S, i ≠ j → ∀ k ∈ W j, ok (insert k (W i))
  have memH (j : R) : j ∈ H ↔ j ∈ S ∧
      ∀ i ∈ S, i ≠ j → ∀ k ∈ W j, ok (insert k (W i)) := Finset.mem_filter
  refine ⟨H, fun j hj => ((memH j).mp hj).1, ?_, ?_⟩
  · let E := H.biUnion W
    let pool := E.powerset.filter fun D => ¬ ok D
    have mpool (D : Finset I) : D ∈ pool ↔ D ⊆ E ∧ ¬ ok D := by
      simp only [pool, Finset.mem_filter, Finset.mem_powerset]
    obtain ⟨D, hD, hmax⟩ := Finset.exists_max_image pool (fun u : Finset I => u.card)
      ⟨∅, (mpool _).mpr ⟨Finset.empty_subset _, empty⟩⟩
    obtain ⟨dE, bad⟩ := (mpool D).mp hD
    have hit (k : I) (hk : k ∈ E) (nk : k ∉ D) : ok (insert k D) := by
      by_contra hn
      have b := hmax _ ((mpool _).mpr ⟨ins_sub hk dE, hn⟩)
      rw [Finset.card_insert_of_notMem nk] at b
      omega
    have miss (j : R) (hj : j ∈ H) : (W j \ D).Nonempty := by
      by_contra hn
      have contained : W j ⊆ D := by
        intro k hk
        by_contra nd
        exact hn ⟨k, Finset.mem_sdiff.mpr ⟨hk, nd⟩⟩
      have hjS := ((memH j).mp hj).1
      have p := boxPath sq (alive j hjS) D (by
        intro k hk
        obtain ⟨l, hl, hk'⟩ := Finset.mem_biUnion.mp (dE hk)
        by_cases e : j = l
        · subst l
          simpa only [Finset.insert_eq_of_mem hk'] using alive j hjS
        · exact ((memH l).mp hl).2 j hjS e k hk')
      exact bad (by simpa only [Finset.union_eq_right.mpr contained] using good p)
    have dis : (H : Set R).PairwiseDisjoint (fun j => W j \ D) := by
      intro i hi j hj ne
      exact (apart i ((memH i).mp hi).1 j ((memH j).mp hj).1 ne).mono
        (fun _ hk => (Finset.mem_sdiff.mp hk).1) (fun _ hk => (Finset.mem_sdiff.mp hk).1)
    calc
      H.card = ∑ _j ∈ H, (1 : ℕ) := by simp
      _ ≤ ∑ j ∈ H, (W j \ D).card := Finset.sum_le_sum fun j hj =>
        Finset.card_pos.mpr (miss j hj)
      _ = (H.biUnion fun j => W j \ D).card := (Finset.card_biUnion dis).symm
      _ ≤ a := by
        apply cap D _ bad
        intro k hk
        obtain ⟨j, hj, hk⟩ := Finset.mem_biUnion.mp hk
        obtain ⟨hw, nd⟩ := Finset.mem_sdiff.mp hk
        exact ⟨nd, hit k (Finset.mem_biUnion.mpr ⟨j, hj, hw⟩) nd⟩
  · intro j hj nH i hi ne
    have hn : ¬ ∀ v ∈ S, v ≠ j → ∀ k ∈ W j, ok (insert k (W v)) :=
      fun h => nH ((memH j).mpr ⟨hj, h⟩)
    push_neg at hn
    obtain ⟨v, hv, nv, k, hk, lock⟩ := hn
    exact Finset.card_pos.mpr
      ⟨k, memG.mpr ⟨hk, propagate j hj k hk v hv nv lock i hi ne⟩⟩

theorem structured_packing_bound (sq : Square ok) (ur : UniqueRepair ok)
    (empty : ¬ ok ∅) (W : R → Finset I) (F : Finset R) (a g : ℕ) (ha : 0 < a)
    (cap : AddCap ok a) (alive : ∀ i ∈ F, ok (W i))
    (apart : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (W i) (W j))
    (budget : ∀ i ∈ F, (guards ok (W i) (F.biUnion W)).card ≤ g) :
    F.card ≤ a + g := by
  classical
  apply separator_guard_bound (fun i j => (guards ok (W i) (W j)).card) F a g ha
  · intro i hi
    let V := fun j => guards ok (W i) (W j)
    have vs (j : R) : V j ⊆ W j := fun k hk => (memG.mp hk).1
    have dis : (↑(F.erase i) : Set R).PairwiseDisjoint V := by
      intro j hj l hl ne
      exact (apart j (Finset.mem_erase.mp hj).2 l (Finset.mem_erase.mp hl).2 ne).mono
        (vs j) (vs l)
    calc
      _ = ((F.erase i).biUnion V).card := (Finset.card_biUnion dis).symm
      _ ≤ (guards ok (W i) (F.biUnion W)).card := by
        apply Finset.card_le_card
        intro k hk
        obtain ⟨j, hj, h⟩ := Finset.mem_biUnion.mp hk
        obtain ⟨hw, lock⟩ := memG.mp h
        exact memG.mpr ⟨Finset.mem_biUnion.mpr ⟨j, (Finset.mem_erase.mp hj).2, hw⟩, lock⟩
      _ ≤ g := budget i hi
  · intro S hS _
    exact resolve sq ur empty W S a cap (fun i hi => alive i (hS hi))
      (fun i hi j hj => apart i (hS hi) j (hS hj))

def RejectBudget (ok : Finset I → Prop) (s : ℕ) : Prop :=
  ∀ X A D : Finset I, ¬ ok X →
    (∀ i ∈ A, i ∉ X ∧ ok (insert i X)) →
    (∀ i ∈ D, i ∈ X ∧ ok (X.erase i)) →
    A.card + (s - 1) * D.card ≤ s

def AcceptBudget (ok : Finset I → Prop) (s : ℕ) : Prop :=
  ∀ X A D : Finset I, ok X →
    (∀ i ∈ A, i ∉ X ∧ ¬ ok (insert i X)) →
    (∀ i ∈ D, i ∈ X ∧ ¬ ok (X.erase i)) →
    A.card + (s - 1) * D.card ≤ s * (s - 1)

private theorem undoInsert {i : I} {T : Finset I} (hi : i ∉ T) :
    (insert i T).erase i = T := by
  ext u
  by_cases e : u = i
  · subst u; simp [hi]
  · simp [e]

private theorem twoCard {i j : I} (e : i ≠ j) : ({i, j} : Finset I).card = 2 := by
  rw [Finset.card_insert_of_notMem (show i ∉ ({j} : Finset I) by simpa using e),
    Finset.card_singleton]

theorem structure_of_reject_budget {s : ℕ} (hs : 3 ≤ s) (rb : RejectBudget ok s) :
    Square ok ∧ UniqueRepair ok := by
  classical
  constructor
  · intro X i j hx hi hj
    by_cases ei : i ∈ X
    · simpa only [Finset.insert_eq_of_mem ei] using hj
    by_cases ej : j ∈ X
    · have hji : j ∈ insert i X := Finset.mem_insert_of_mem ej
      simpa only [Finset.insert_eq_of_mem hji] using hi
    by_cases e : i = j
    · subst j; simpa using hi
    let Y := insert j (insert i X)
    have ni : i ∉ insert j X := by simp [e, ei]
    have nj : j ∉ insert i X := by simp [Ne.symm e, ej]
    have di : Y.erase i = insert j X := by
      change (insert j (insert i X)).erase i = insert j X
      rw [Finset.insert_comm j i X, undoInsert ni]
    have dj : Y.erase j = insert i X := undoInsert nj
    by_contra bad
    have hd : ∀ t ∈ ({i,j} : Finset I), t ∈ Y ∧ ok (Y.erase t) := by
      intro t ht
      rcases Finset.mem_insert.mp ht with eq | ht
      · subst t
        exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self i X), by simpa only [di] using hj⟩
      · have eq := Finset.mem_singleton.mp ht
        subst t
        exact ⟨Finset.mem_insert_self _ _, by simpa only [dj] using hi⟩
    have h := rb Y ∅ {i,j} bad (by simp) hd
    rw [twoCard e, Finset.card_empty, Nat.zero_add] at h
    omega
  · intro X k hx bad i j hi hj
    have nk : k ∉ X := fun h => bad (by simpa only [Finset.insert_eq_of_mem h] using hx)
    let Y := insert k X
    have fresh {u : I} (h : ok (insert u Y)) : u ∉ Y := by
      intro hu
      exact bad (by simpa only [Finset.insert_eq_of_mem hu] using h)
    by_contra e
    have ha : ∀ t ∈ ({i,j} : Finset I), t ∉ Y ∧ ok (insert t Y) := by
      intro t ht
      rcases Finset.mem_insert.mp ht with eq | ht
      · subst t; exact ⟨fresh hi, hi⟩
      · have eq := Finset.mem_singleton.mp ht
        subst t; exact ⟨fresh hj, hj⟩
    have hd : ∀ t ∈ ({k} : Finset I), t ∈ Y ∧ ok (Y.erase t) := by
      intro t ht
      have eq := Finset.mem_singleton.mp ht
      subst t
      exact ⟨Finset.mem_insert_self _ _, by simpa only [Y, undoInsert nk] using hx⟩
    have h := rb Y {i,j} {k} bad ha hd
    rw [twoCard e, Finset.card_singleton, Nat.mul_one] at h
    omega

theorem priced_packing {s : ℕ} (hs : 3 ≤ s) (base : ¬ ok ∅)
    (rb : RejectBudget ok s) (ab : AcceptBudget ok s)
    (W : R → Finset I) (F : Finset R) (alive : ∀ j ∈ F, ok (W j))
    (apart : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (W i) (W j)) :
    F.card ≤ s + (s - 1)^2 := by
  classical
  have shrink (j : R) (hj : j ∈ F) :
      ∃ U ⊆ W j, ok U ∧ ∃ k ∈ U, ¬ ok (U.erase k) := by
    let pool := (W j).powerset.filter ok
    have pm (U : Finset I) : U ∈ pool ↔ U ⊆ W j ∧ ok U := by
      simp only [pool, Finset.mem_filter, Finset.mem_powerset]
    obtain ⟨U, hu, low⟩ := Finset.exists_min_image pool (fun T : Finset I => T.card)
      ⟨W j, (pm _).mpr ⟨Finset.Subset.rfl, alive j hj⟩⟩
    obtain ⟨hsub, hU⟩ := (pm U).mp hu
    have hn : U.Nonempty := by
      by_contra hem
      exact base (by simpa only [Finset.not_nonempty_iff_eq_empty.mp hem] using hU)
    obtain ⟨k, hk⟩ := hn
    refine ⟨U, hsub, hU, k, hk, ?_⟩
    intro hok
    have hh := low (U.erase k) ((pm _).mpr ⟨(Finset.erase_subset _ _).trans hsub, hok⟩)
    have he := Finset.card_erase_of_mem hk
    have hp := Finset.card_pos.mpr (show U.Nonempty from ⟨k, hk⟩)
    change U.card ≤ (U.erase k).card at hh
    omega
  let V (j : R) := if h : j ∈ F then (shrink j h).choose else ∅
  have spec (j : R) (hj : j ∈ F) :
      V j ⊆ W j ∧ ok (V j) ∧ ∃ k ∈ V j, ¬ ok ((V j).erase k) := by
    simpa only [V, dif_pos hj] using (shrink j hj).choose_spec
  obtain ⟨sq, ur⟩ := structure_of_reject_budget hs rb
  apply structured_packing_bound sq ur base V F s ((s-1)^2) (by omega)
  · intro X A hx hA
    simpa using rb X A ∅ hx hA (by simp)
  · exact fun j hj => (spec j hj).2.1
  · intro i hi j hj ne
    exact (apart i hi j hj ne).mono (spec i hi).1 (spec j hj).1
  · intro j hj
    obtain ⟨_, vOk, k, hk, del⟩ := spec j hj
    let A := guards ok (V j) (F.biUnion V)
    have ha : ∀ i ∈ A, i ∉ V j ∧ ¬ ok (insert i (V j)) := by
      intro i hi
      have lock : ¬ ok (insert i (V j)) := (memG.mp hi).2
      exact ⟨fun h => lock (by simpa only [Finset.insert_eq_of_mem h] using vOk), lock⟩
    have hd : ∀ i ∈ ({k} : Finset I), i ∈ V j ∧ ¬ ok ((V j).erase i) := by
      intro i hi
      have e := Finset.mem_singleton.mp hi
      subst i
      exact ⟨hk, del⟩
    have h := ab (V j) A {k} vOk ha hd
    have e : s * (s-1) = (s-1)^2 + (s-1) := by
      calc
        s * (s-1) = ((s-1)+1) * (s-1) :=
          congrArg (fun z : ℕ => z * (s-1)) (show s = (s-1)+1 by omega)
        _ = _ := by ring
    rw [Finset.card_singleton, Nat.mul_one, e] at h
    change A.card ≤ (s-1)^2
    omega

/-- At side ratio `s-1`, the bound applies to the actual block sensitivity at
the chosen base, without a width restriction or a symmetry hypothesis. -/
theorem priced_blockSensitivityAt [Fintype I] (f : (I → Bool) → Bool) (x : I → Bool)
    {s : ℕ} (hs : 3 ≤ s)
    (rb : RejectBudget (fun D => f (flip x D) ≠ f x) s)
    (ab : AcceptBudget (fun D => f (flip x D) ≠ f x) s) :
    blockSensitivityAt f x ≤ s + (s - 1)^2 := by
  classical
  have e : flip x ∅ = x := by
    funext i
    simp [flip]
  have base : ¬ (fun D => f (flip x D) ≠ f x) ∅ := fun h => h (congrArg f e)
  unfold blockSensitivityAt
  apply Finset.sup_le
  intro F _
  split_ifs with h
  · exact priced_packing hs base rb ab (fun A : Finset I => A) F
      (fun A hA => (h.2 A hA).2) h.1
  · exact Nat.zero_le _

end GuardPacking



end Problem

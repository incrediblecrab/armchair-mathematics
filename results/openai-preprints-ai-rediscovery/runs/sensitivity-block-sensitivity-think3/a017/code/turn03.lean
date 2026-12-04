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

namespace SingletonChart

abbrev R := Fin 13

def score (n : ℕ) : ℕ := n + min n 3

noncomputable def losses {I : Type} (f : (I → Bool) → Bool) (x : I → Bool)
    (W : R → Finset I) (i : I) : Finset R := by
  classical
  exact Finset.univ.filter fun k =>
    i ∉ W k ∧ f (flip (flip x {i}) (W k)) = f x

private def price (n : ℕ) : ℕ := if n = 1 then 28 else if n = 2 then 11 else 7
private def due (n : ℕ) : ℕ :=
  if n = 1 then 0 else if n = 2 then 28 else if n = 3 then 11 else 7

private theorem underpaid {I : Type} [Fintype I] (W : R → Finset I)
    (sep : Pairwise fun j k => Disjoint (W j) (W k))
    (a : R) (ha : (W a).card = 1) (hr : ∀ j, j ≠ a → 2 ≤ (W j).card)
    (G : I → Finset R)
    (cap : ∀ k, (Finset.univ.filter fun i => k ∈ G i).card + (W k).card ≤ 6) :
    ∃ d i, i ∈ W d ∧ (∑ k ∈ G i, price (W k).card) < due (W d).card := by
  classical
  let E (k : R) := Finset.univ.filter fun i => k ∈ G i
  let paid (i : I) := ∑ k ∈ G i, price (W k).card
  by_contra! h
  have lower : (∑ j, (W j).card * due (W j).card) ≤ ∑ i, paid i := by
    calc
      _ = ∑ j, ∑ _i ∈ W j, due (W j).card := by simp
      _ ≤ ∑ j, ∑ i ∈ W j, paid i :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i hi => h j i hi
      _ = ∑ i ∈ Finset.univ.biUnion W, paid i :=
        (Finset.sum_biUnion (fun j _ k _ hjk => sep hjk)).symm
      _ ≤ ∑ i, paid i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have column : (∑ i, paid i) = ∑ k, (E k).card * price (W k).card := by
    have row (i : I) : paid i = ∑ k : R, if k ∈ G i then price (W k).card else 0 := by
      rw [← Finset.sum_filter]
      simp [paid]
    simp_rw [row]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.sum_filter]
    simp [E]
  have account (j : R) :
      (E j).card * price (W j).card + 12 ≤
        (W j).card * due (W j).card + (if j = a then 152 else 0) := by
    have c : (E j).card + (W j).card ≤ 6 := cap j
    by_cases e : j = a
    · subst j
      rw [ha] at c
      simp [price, due, ha]
      omega
    · have r := hr j e
      have n1 : (W j).card ≠ 1 := by omega
      by_cases n2 : (W j).card = 2
      · rw [n2] at c
        simp [price, due, e, n2]
        omega
      by_cases n3 : (W j).card = 3
      · rw [n3] at c
        simp [price, due, e, n3]
        omega
      simp [price, due, e, n1, n2, n3]
      omega
  have total := Finset.sum_le_sum (s := (Finset.univ : Finset R)) fun j _ => account j
  have bad : (∑ k, (E k).card * price (W k).card) + 156 ≤
      (∑ k, (W k).card * due (W k).card) + 152 := by
    simpa [Finset.sum_add_distrib, R] using total
  omega

private theorem descent {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) (W : R → Finset I)
    (sep : Pairwise fun j k => Disjoint (W j) (W k))
    (hit : ∀ k, f (flip x (W k)) ≠ f x)
    (opt : ∀ y (V : R → Finset I), f y = f x →
      (Pairwise fun j k => Disjoint (V j) (V k)) →
      (∀ k, f (flip y (V k)) ≠ f x) →
      (∑ k, score (W k).card) ≤ ∑ k, score (V k).card)
    (d : R) (i : I) (hi : i ∈ W d) (neutral : f (flip x {i}) = f x)
    (thin : (losses f x W i).card ≤ 1)
    (wide : ∀ k ∈ losses f x W i, 3 ≤ (W k).card) :
    (if (W d).card = 3 then 2 else 1) ≤ (losses f x W i).card := by
  classical
  let G := losses f x W i
  let V (k : R) := if k = d then (W d).erase i
    else if k ∈ G then insert i (W k) else W k
  have dn : d ∉ G := by simp [G, losses, hi]
  have out {k : R} (hk : k ≠ d) : i ∉ W k :=
    fun h => Finset.disjoint_left.mp (sep hk) h hi
  have back (k : R) {z : I} (hz : z ∈ V k) (e : z ≠ i) : z ∈ W k := by
    by_cases h : k = d
    · subst k
      exact Finset.mem_of_mem_erase (by simpa [V] using hz : z ∈ (W d).erase i)
    by_cases g : k ∈ G <;> simpa [V, h, g, e] using hz
  have tagged (k : R) (hk : i ∈ V k) : k ∈ G := by
    by_cases h : k = d
    · subst k; simp [V] at hk
    by_contra ng
    exact out h (by simpa [V, h, ng] using hk)
  have splitV : Pairwise fun k l => Disjoint (V k) (V l) := by
    intro k l ne
    apply Finset.disjoint_left.mpr
    intro z hk hl
    by_cases e : z = i
    · subst z
      have sub : ({k,l} : Finset R) ⊆ G := by
        intro j hj
        rcases Finset.mem_insert.mp hj with ej | hj
        · rw [ej]
          exact tagged k hk
        · rw [Finset.mem_singleton.mp hj]
          exact tagged l hl
      have two := Finset.card_le_card sub
      have one : G.card ≤ 1 := thin
      simp [ne] at two
      omega
    · exact Finset.disjoint_left.mp (sep ne) (back k hk e) (back l hl e)
  have hits (k : R) : f (flip (flip x {i}) (V k)) ≠ f x := by
    by_cases h : k = d
    · subst k
      have eq : flip (flip x {i}) ((W d).erase i) = flip x (W d) := by
        funext z
        by_cases e : z = i
        · subst z; simp [flip, hi]
        · simp [flip, e]
      simpa [V, eq] using hit d
    by_cases g : k ∈ G
    · have eq : flip (flip x {i}) (insert i (W k)) = flip x (W k) := by
        funext z
        by_cases e : z = i
        · subst z; simp [flip, out h]
        · simp [flip, e]
      simpa [V, h, g, eq] using hit k
    · intro same
      apply g
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, out h, by simpa [V, h, g] using same⟩
  have per (k : R) :
      score (V k).card + (if k = d then (if (W d).card = 3 then 2 else 1) else 0) ≤
        score (W k).card + (if k ∈ G then 1 else 0) := by
    by_cases h : k = d
    · subst k
      have er := Finset.card_erase_add_one hi
      simp only [V, if_pos rfl, if_neg dn, Nat.add_zero, score, min_def]
      split_ifs <;> omega
    by_cases g : k ∈ G
    · have w := wide k g
      simp [V, h, g, out h, score, min_def] <;> split_ifs <;> omega
    · simp [V, h, g]
  have ones : (∑ k : R, if k ∈ G then 1 else 0 : ℕ) = G.card := by
    rw [← Finset.sum_filter]
    simp
  have tot := Finset.sum_le_sum (s := (Finset.univ : Finset R)) fun k _ => per k
  have b : (∑ k, score (V k).card) + (if (W d).card = 3 then 2 else 1) ≤
      (∑ k, score (W k).card) + G.card := by
    simpa [Finset.sum_add_distrib, ones] using tot
  have o := opt _ V neutral splitV hits
  change _ ≤ G.card
  omega

theorem cheap_pair_shift {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) (W : R → Finset I)
    (sep : Pairwise fun j k => Disjoint (W j) (W k))
    (hit : ∀ k, f (flip x (W k)) ≠ f x)
    (tight : ∀ k B, B ⊆ W k → B ≠ W k → f (flip x B) = f x)
    (cap : ∀ k, sensitivityAt f (flip x (W k)) ≤ 6)
    (opt : ∀ y (V : R → Finset I), f y = f x →
      (Pairwise fun j k => Disjoint (V j) (V k)) →
      (∀ k, f (flip y (V k)) ≠ f x) →
      (∑ k, score (W k).card) ≤ ∑ k, score (V k).card)
    (a : R) (ha : (W a).card = 1) (hr : ∀ j, j ≠ a → 2 ≤ (W j).card) :
    ∃ d i, (W d).card = 2 ∧ i ∈ W d ∧ f (flip x {i}) = f x ∧
      a ∉ losses f x W i ∧ (losses f x W i).card ≤ 3 := by
  classical
  let G := losses f x W
  have caps (k : R) :
      (Finset.univ.filter fun i => k ∈ G i).card + (W k).card ≤ 6 := by
    let E := Finset.univ.filter fun i => k ∈ G i
    have ext {i : I} (he : i ∈ E) :
        i ∉ W k ∧ f (flip (flip x {i}) (W k)) = f x :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp he).2).2
    have dis : Disjoint E (W k) :=
      Finset.disjoint_left.mpr fun _ he hw => (ext he).1 hw
    have sub : E ∪ W k ⊆ Finset.univ.filter
        (fun i => f (flip (flip x (W k)) {i}) ≠ f (flip x (W k))) := by
      intro i hi
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.mp hi with he | hw
      · have eq : flip (flip x (W k)) {i} = flip (flip x {i}) (W k) := by
          funext z
          by_cases h : z ∈ W k <;> by_cases e : z = i <;> simp [flip, *]
        rw [eq, (ext he).2]
        exact (hit k).symm
      · have eq : flip (flip x (W k)) {i} = flip x ((W k).erase i) := by
          funext z
          by_cases e : z = i
          · subst z; simp [flip, hw]
          · simp [flip, e]
        have ne : (W k).erase i ≠ W k := fun e => Finset.notMem_erase i _ (e.symm ▸ hw)
        rw [eq, tight k _ (Finset.erase_subset _ _) ne]
        exact (hit k).symm
    calc
      _ = (E ∪ W k).card := (Finset.card_union_of_disjoint dis).symm
      _ ≤ sensitivityAt f (flip x (W k)) := Finset.card_le_card sub
      _ ≤ 6 := cap k
  obtain ⟨d,i,hi,low⟩ := underpaid W sep a ha hr G caps
  have nd : d ≠ a := by
    rintro rfl
    simp [due, ha] at low
  have sz := hr d nd
  have n1 : (W d).card ≠ 1 := by omega
  have neutral : f (flip x {i}) = f x := by
    apply tight d _ (Finset.singleton_subset_iff.mpr hi)
    intro eq
    exact n1 (by rw [← eq]; simp)
  have count : (G i).card * 7 ≤ ∑ k ∈ G i, price (W k).card := by
    calc
      _ = ∑ _k ∈ G i, 7 := by simp
      _ ≤ _ := Finset.sum_le_sum fun k _ => by unfold price; split_ifs <;> decide
  have single (k : R) (hk : k ∈ G i) : price (W k).card ≤ ∑ l ∈ G i, price (W l).card :=
    Finset.single_le_sum (fun l _ => Nat.zero_le (price (W l).card)) hk
  by_cases n2 : (W d).card = 2
  · simp [due, n2] at low
    refine ⟨d,i,n2,hi,neutral,?_,?_⟩
    · intro h
      have s := single a h
      rw [show price (W a).card = 28 by simp [price, ha]] at s
      omega
    · change (G i).card ≤ 3
      omega
  · have small : (∑ k ∈ G i, price (W k).card) < 11 := by
      by_cases n3 : (W d).card = 3 <;> simp [due, n1, n2, n3] at low <;> omega
    have wide (k : R) (hk : k ∈ G i) : 3 ≤ (W k).card := by
      have s := single k hk
      by_cases e : k = a
      · subst k
        rw [show price (W a).card = 28 by simp [price, ha]] at s
        omega
      have r := hr k e
      by_contra! bad
      have eq : (W k).card = 2 := by omega
      rw [show price (W k).card = 11 by simp [price, eq]] at s
      omega
    have thin : (G i).card ≤ 1 := by omega
    have b := descent f x W sep hit opt d i hi neutral thin wide
    change (if (W d).card = 3 then 2 else 1) ≤ (G i).card at b
    by_cases n3 : (W d).card = 3
    · rw [if_pos n3] at b
      omega
    · rw [if_neg n3] at b
      rw [show due (W d).card = 7 by simp [due, n1, n2, n3]] at low
      omega

theorem one_singleton_large_corner {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) (W : R → Finset I)
    (sep : Pairwise fun j k => Disjoint (W j) (W k))
    (hit : ∀ k, f (flip x (W k)) ≠ f x)
    (tight : ∀ k B, B ⊆ W k → B ≠ W k → f (flip x B) = f x)
    (cap : ∀ k, sensitivityAt f (flip x (W k)) ≤ 6)
    (opt : ∀ y (V : R → Finset I), f y = f x →
      (Pairwise fun j k => Disjoint (V j) (V k)) →
      (∀ k, f (flip y (V k)) ≠ f x) →
      (∑ k, score (W k).card) ≤ ∑ k, score (V k).card)
    (a : R) (ha : (W a).card = 1) (hr : ∀ j, j ≠ a → 2 ≤ (W j).card) :
    ∃ i : I, f (flip x {i}) = f x ∧ 2 ≤ sensitivityAt f (flip x {i}) ∧
      11 ≤ blockSensitivityAt f (flip x {i}) := by
  classical
  obtain ⟨d,i,hd,hi,neutral,keep,thin⟩ :=
    cheap_pair_shift f x W sep hit tight cap opt a ha hr
  let y := flip x {i}
  let G := losses f x W i
  have fy : f y = f x := neutral
  have da : d ≠ a := by rintro rfl; omega
  have out {k : R} (hk : k ≠ d) : i ∉ W k :=
    fun h => Finset.disjoint_left.mp (sep hk) h hi
  have cut : flip y ((W d).erase i) = flip x (W d) :=
    _root_.Problem.Problem.N60Repair.shift_erase x (W d) hi
  obtain ⟨u,hu⟩ := Finset.card_eq_one.mp ha
  have ec : ((W d).erase i).card = 1 := by
    have e := Finset.card_erase_add_one hi
    omega
  obtain ⟨v,hv⟩ := Finset.card_eq_one.mp ec
  have uv : u ≠ v := by
    intro e
    have ua : u ∈ W a := by simp [hu]
    have ve : v ∈ (W d).erase i := by simp [hv]
    exact Finset.disjoint_left.mp (sep da.symm) ua (e ▸ Finset.mem_of_mem_erase ve)
  have atU : f (flip y {u}) ≠ f y := by
    rw [← hu, fy]
    intro same
    exact keep (Finset.mem_filter.mpr ⟨Finset.mem_univ _, out da.symm, same⟩)
  have atV : f (flip y {v}) ≠ f y := by
    rw [← hv, cut, fy]
    exact hit d
  refine ⟨i,neutral,?_,?_⟩
  · change 2 ≤ sensitivityAt f y
    have sub : ({u,v} : Finset I) ⊆
        Finset.univ.filter (fun j => f (flip y {j}) ≠ f y) := by
      intro j hj
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact atU
      · obtain rfl := Finset.mem_singleton.mp hj
        exact atV
    simpa [uv, sensitivityAt] using Finset.card_le_card sub
  · change 11 ≤ blockSensitivityAt f y
    obtain ⟨t,ht⟩ : ∃ t : R, (G.erase t).card ≤ 2 := by
      by_cases emp : G = ∅
      · exact ⟨0, by simp [emp]⟩
      · obtain ⟨t,mem⟩ := Finset.nonempty_iff_ne_empty.mpr emp
        have er := Finset.card_erase_add_one mem
        have gc : G.card ≤ 3 := thin
        exact ⟨t, by omega⟩
    let H : Finset R := Finset.univ \ G.erase t
    have size : 11 ≤ H.card := by
      have eq : H.card = 13 - (G.erase t).card := by
        dsimp only [H]
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
        simp [R]
      omega
    let V (k : R) := if k = d then (W d).erase i
      else if k = t then insert i (W k) else W k
    have back {k : R} {z : I} (hz : z ∈ V k) (e : z ≠ i) : z ∈ W k := by
      by_cases h : k = d
      · subst k
        exact Finset.mem_of_mem_erase (by simpa [V] using hz : z ∈ (W d).erase i)
      by_cases g : k = t
      · have mem : z ∈ insert i (W k) := by
          simpa only [V, if_neg h, if_pos g] using hz
        exact (Finset.mem_insert.mp mem).resolve_left e
      · simpa only [V, if_neg h, if_neg g] using hz
    have tagged {k : R} (hk : i ∈ V k) : k = t := by
      by_cases h : k = d
      · subst k; simp [V] at hk
      by_contra ng
      exact out h (by simpa [V, h, ng] using hk)
    have dis : Pairwise fun k l => Disjoint (V k) (V l) := by
      intro k l ne
      apply Finset.disjoint_left.mpr
      intro z hk hl
      by_cases e : z = i
      · subst z
        exact ne ((tagged hk).trans (tagged hl).symm)
      · exact Finset.disjoint_left.mp (sep ne) (back hk e) (back hl e)
    have alive (k : R) (hk : k ∈ H) : f (flip y (V k)) ≠ f y := by
      rw [fy]
      by_cases h : k = d
      · subst k; simpa [V, cut] using hit d
      by_cases g : k = t
      · have ins : flip y (insert i (W k)) = flip x (W k) := by
          funext z
          by_cases e : z = i
          · subst z; simp [y, flip, out h]
          · simp [y, flip, e]
        simpa only [V, if_neg h, if_pos g, ins] using hit k
      · intro same
        have mem : k ∈ G := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, out h, by simpa [V, h, g] using same⟩
        exact (Finset.mem_sdiff.mp hk).2 (Finset.mem_erase.mpr ⟨g, mem⟩)
    have nonempty (k : R) (hk : k ∈ H) : (V k).Nonempty := by
      apply Finset.nonempty_iff_ne_empty.mpr
      intro emp
      apply alive k hk
      have iden : flip y (∅ : Finset I) = y := by funext z; simp [flip]
      rw [emp, iden]
    have inj : Set.InjOn V (↑H : Set R) := by
      intro k hk l hl eq
      by_contra ne
      obtain ⟨z,hz⟩ := nonempty k hk
      exact Finset.disjoint_left.mp (dis ne) hz (eq ▸ hz)
    let blocks := H.image V
    have good : (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
        (∀ B ∈ blocks, B.Nonempty ∧ f (flip y B) ≠ f y) := by
      constructor
      · intro A hA B hB ne
        obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hB
        exact dis (fun eq => ne (congrArg V eq))
      · intro B hB
        obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hB
        exact ⟨nonempty k hk, alive k hk⟩
    calc
      11 ≤ H.card := size
      _ = blocks.card := (Finset.card_image_of_injOn inj).symm
      _ ≤ blockSensitivityAt f y := by
        unfold blockSensitivityAt
        refine le_trans ?_ (Finset.le_sup (Finset.mem_univ blocks))
        simp only [if_pos good, le_refl]

end SingletonChart



end Problem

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

namespace NineMass

set_option maxHeartbeats 4000000

variable {I J : Type*} [DecidableEq I] [Fintype I] [Fintype J]

def up (f : Finset I → Bool) (X : Finset I) : Finset I :=
  Finset.univ.filter fun i => i ∉ X ∧ f (insert i X) = true

def guard (f : Finset I → Bool) (X : Finset I) : Finset I :=
  Finset.univ.filter fun i => i ∉ X ∧ f (insert i X) = false

def down (f : Finset I → Bool) (X : Finset I) : Finset I :=
  Finset.univ.filter fun i => i ∈ X ∧ f (X.erase i) ≠ f X

noncomputable def load (w : J → ℝ) (D : J → Finset I) (i : I) : ℝ :=
  ∑ a, if i ∈ D a then w a else 0

private def mark (K : Finset I) (i : I) : ℝ := if i ∈ K then 1 else 0

private theorem mark_nn (K : Finset I) (i : I) : 0 ≤ mark K i := by
  unfold mark
  split_ifs <;> norm_num

private theorem load_nn {w : J → ℝ} (hw : ∀ a, 0 ≤ w a) (D : J → Finset I) (i : I) :
    0 ≤ load w D i := by
  unfold load
  apply Finset.sum_nonneg
  intro a _
  split_ifs <;> simp [hw]

private theorem incidence (w : J → ℝ) (D : J → Finset I) (p : I → ℝ) :
    (∑ a, w a * ∑ i ∈ D a, p i) = ∑ i, p i * load w D i := by
  classical
  calc
    _ = ∑ a, ∑ i : I, if i ∈ D a then w a * p i else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      have hf : Finset.univ.filter (fun i => i ∈ D a) = D a := by ext i; simp
      rw [Finset.mul_sum, ← Finset.sum_filter, hf]
    _ = ∑ i : I, ∑ a : J, if i ∈ D a then w a * p i else 0 := Finset.sum_comm
    _ = _ := by simp only [load, Finset.mul_sum, mul_ite, mul_zero, mul_comm]

private theorem marked (K : Finset I) (p : I → ℝ) :
    (∑ i, mark K i * p i) = ∑ i ∈ K, p i := by
  classical
  have hf : Finset.univ.filter (fun i => i ∈ K) = K := by ext i; simp
  simp only [mark, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter, hf]

private theorem hit {U K : Finset I} (h : ¬Disjoint U K) :
    1 ≤ ∑ i ∈ U, mark K i := by
  obtain ⟨i, hi, hk⟩ := Finset.not_disjoint_iff.mp h
  calc
    (1 : ℝ) = mark K i := by simp [mark, hk]
    _ ≤ _ := Finset.single_le_sum (fun j _ => mark_nn K j) hi

private theorem two_sum (U : Finset I) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    {i j : I} (hi : i ∈ U) (hj : j ∈ U) (hne : i ≠ j) :
    p i + p j ≤ ∑ k ∈ U, p k := by
  calc
    p i + p j ≤ (∑ k ∈ U.erase j, p k) + p j :=
      add_le_add
        (Finset.single_le_sum (fun k _ => hp k) (Finset.mem_erase.mpr ⟨hne, hi⟩))
        (le_refl (p j))
    _ = _ := Finset.sum_erase_add _ _ hj

private theorem capacity {w : J → ℝ} {D : J → Finset I}
    (cap : ∀ i, load w D i ≤ 1) (K : Finset I) :
    (∑ i ∈ K, load w D i) ≤ (K.card : ℝ) := by
  have h : (∑ i ∈ K, load w D i) ≤ ∑ _i ∈ K, (1 : ℝ) :=
    Finset.sum_le_sum fun i _ => cap i
  simpa using h

private theorem cut_cost (w : J → ℝ) (B G : J → Finset I) (hw : ∀ a, 0 ≤ w a)
    (cap : ∀ i, load w B i ≤ 1) (K D : Finset I)
    (cut : ∀ b, ¬Disjoint (B b) K ∨ ¬Disjoint (G b) D) :
    (∑ b, w b) ≤ (K.card : ℝ) + ∑ i ∈ D, load w G i := by
  calc
    _ ≤ ∑ b, (w b * (∑ i ∈ B b, mark K i) + w b * (∑ i ∈ G b, mark D i)) := by
      apply Finset.sum_le_sum
      intro b _
      have hnB := Finset.sum_nonneg (s := B b) (fun i _ => mark_nn K i)
      have hnG := Finset.sum_nonneg (s := G b) (fun i _ => mark_nn D i)
      have h : 1 ≤ (∑ i ∈ B b, mark K i) + ∑ i ∈ G b, mark D i := by
        rcases cut b with h | h <;> linarith [hit h]
      simpa only [mul_one, mul_add] using mul_le_mul_of_nonneg_left h (hw b)
    _ = (∑ i ∈ K, load w B i) + ∑ i ∈ D, load w G i := by
      rw [Finset.sum_add_distrib, incidence, incidence, marked, marked]
    _ ≤ _ := by linarith only [capacity cap K]

private theorem start_at (p : Finset I → Prop) {U : Finset I} (hu : p U) :
    ∃ X, p X ∧ ∀ i ∈ X, ¬p (X.erase i) := by
  classical
  let M := Finset.univ.filter p
  have hm : U ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
  obtain ⟨X, hx, hmin⟩ := M.exists_min_image Finset.card ⟨U, hm⟩
  refine ⟨X, (Finset.mem_filter.mp hx).2, ?_⟩
  intro i hi he
  have h := hmin (X.erase i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
  rw [Finset.card_erase_of_mem hi] at h
  have hpos := Finset.card_pos.mpr ⟨i, hi⟩
  omega

private theorem stop_at (p : Finset I → Prop) {U : Finset I} (hu : p U) :
    ∃ X, p X ∧ ∀ j, j ∉ X → ¬p (insert j X) := by
  classical
  let M := Finset.univ.filter p
  have hm : U ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
  obtain ⟨X, hx, hmax⟩ := M.exists_max_image Finset.card ⟨U, hm⟩
  refine ⟨X, (Finset.mem_filter.mp hx).2, ?_⟩
  intro j hj hp
  have hh := hmax (insert j X) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
  simp [hj] at hh

private def UniqueDel (f : Finset I → Bool) : Prop :=
  ∀ X, f X = false → ∀ i ∈ X, f (X.erase i) = true →
    ∀ j ∈ X, f (X.erase j) = true → i = j

private theorem certify (f : Finset I → Bool) (ud : UniqueDel f) {B X : Finset I}
    (hon : f B = true) (hBX : B ⊆ X) (hd : Disjoint X (guard f B)) : f X = true := by
  classical
  cases e : f X
  · exfalso
    obtain ⟨Z, ⟨hbz, hzx, hz⟩, hm⟩ :=
      start_at (fun Z => B ⊆ Z ∧ Z ⊆ X ∧ f Z = false) (U := X)
        ⟨hBX, Finset.Subset.rfl, e⟩
    have pred (i : I) (hi : i ∈ Z) (hn : i ∉ B) : f (Z.erase i) = true := by
      cases h : f (Z.erase i)
      · exfalso
        exact hm i hi ⟨fun j hj => Finset.mem_erase.mpr
          ⟨fun ej => hn (ej ▸ hj), hbz hj⟩, (Finset.erase_subset _ _).trans hzx, h⟩
      · rfl
    have ex : ∃ i ∈ Z, i ∉ B := by
      by_contra! h
      have he : Z = B := Finset.Subset.antisymm (fun i hi => h i hi) hbz
      simp [he, hon] at hz
    obtain ⟨i, hi, hn⟩ := ex
    have eq : Z = insert i B := by
      ext j
      constructor
      · intro hj
        by_cases h : j ∈ B
        · exact Finset.mem_insert_of_mem h
        · exact Finset.mem_insert.mpr (Or.inl (ud Z hz j hj (pred j hj h) i hi (pred i hi hn)))
      · intro hj
        rcases Finset.mem_insert.mp hj with rfl | h
        · exact hi
        · exact hbz h
    exact Finset.disjoint_left.mp hd (hzx hi)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn, eq ▸ hz⟩)
  · rfl

private theorem stop_reject (f : Finset I → Bool) {U H : Finset I}
    (hd : Disjoint U H) (hu : f U = false) :
    ∃ X, U ⊆ X ∧ Disjoint X H ∧ f X = false ∧
      ∀ j, j ∉ X → j ∉ H → j ∈ up f X := by
  classical
  obtain ⟨X, ⟨hUX, hXH, hr⟩, hm⟩ :=
    stop_at (fun X => U ⊆ X ∧ Disjoint X H ∧ f X = false)
      (U := U) ⟨Finset.Subset.rfl, hd, hu⟩
  refine ⟨X, hUX, hXH, hr, ?_⟩
  intro j hj hjH
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, hj, ?_⟩
  cases e : f (insert j X)
  · exfalso
    apply hm j hj
    refine ⟨hUX.trans (Finset.subset_insert _ _), ?_, e⟩
    exact Finset.disjoint_left.mpr fun k hk hkH => by
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · exact hjH hkH
      · exact Finset.disjoint_left.mp hXH hk' hkH
  · rfl

private theorem reject_interval (f : Finset I → Bool) (ud : UniqueDel f)
    {U X : Finset I} {g : I} (hg : g ∈ U) (hr : f X = false)
    (bottom : ∀ Z, U ⊆ Z → Z ⊆ X → f (Z.erase g) = true)
    {Y : Finset I} (hUY : U ⊆ Y) (hYX : Y ⊆ X) : f Y = false := by
  classical
  cases e : f Y
  · rfl
  · exfalso
    obtain ⟨Z, ⟨hUZ, hZX, hz⟩, hm⟩ :=
      stop_at (fun Z => U ⊆ Z ∧ Z ⊆ X ∧ f Z = true)
        (U := Y) ⟨hUY, hYX, e⟩
    have hex : ∃ j ∈ X, j ∉ Z := by
      by_contra! hall
      have heq : X = Z := by ext j; exact ⟨hall j, fun hj => hZX hj⟩
      simp [heq, hz] at hr
    obtain ⟨j, hjX, hjZ⟩ := hex
    have hzi : Z ⊆ insert j Z := Finset.subset_insert _ _
    have hix : insert j Z ⊆ X := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · exact hjX
      · exact hZX hk'
    have hfalse : f (insert j Z) = false := by
      cases h : f (insert j Z)
      · rfl
      · exact (hm j hjZ ⟨hUZ.trans hzi, hix, h⟩).elim
    have heq := ud _ hfalse j (Finset.mem_insert_self _ _)
      (by simpa [hjZ] using hz) g (hzi (hUZ hg)) (bottom _ (hUZ.trans hzi) hix)
    exact hjZ (heq.symm ▸ hUZ hg)

private def Rigid (f : Finset I → Bool) : Prop :=
  ∀ X, f X = false → ∀ i ∈ X, f (X.erase i) = true → (up f X).card = 0

private theorem guard_cut (f : Finset I → Bool) (ud : UniqueDel f)
    (mixed : ∀ X, f X = false → ∀ i ∈ X, f (X.erase i) = true → (up f X).card ≤ 1)
    (B G : J → Finset I)
    (disj : ∀ a, Disjoint (B a) (G a))
    (cert : ∀ a X, B a ⊆ X → Disjoint X (G a) → f X = true)
    (trip : ∀ a, ∀ g ∈ G a, f (insert g (B a)) = false)
    (a : J) (g : I) (hg : g ∈ G a) :
    ∃ K : Finset I, K.card ≤ (G a).card ∧ (Rigid f → K ⊆ G a) ∧
      ∀ b, ¬Disjoint (B b) K ∨ ¬Disjoint (G b) (insert g (B a)) := by
  classical
  let U := insert g (B a)
  let H := (G a).erase g
  have hgU : g ∈ U := Finset.mem_insert_self _ _
  have hUH : Disjoint U H := by
    apply Finset.disjoint_left.mpr
    intro j hj hH
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact (Finset.mem_erase.mp hH).1 rfl
    · exact Finset.disjoint_left.mp (disj a) hj' (Finset.mem_erase.mp hH).2
  obtain ⟨X, hUX, hXH, hr, hstop⟩ := stop_reject f hUH (trip a g hg)
  have bottom (Z : Finset I) (hUZ : U ⊆ Z) (hZX : Z ⊆ X) :
      f (Z.erase g) = true := by
    apply cert a
    · intro j hj
      exact Finset.mem_erase.mpr
        ⟨fun e => Finset.disjoint_left.mp (disj a) hj (e.symm ▸ hg),
         hUZ (Finset.mem_insert_of_mem hj)⟩
    · apply Finset.disjoint_left.mpr
      intro j hj hjG
      exact Finset.disjoint_left.mp hXH (hZX (Finset.mem_erase.mp hj).2)
        (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, hjG⟩)
  let K := H ∪ up f X
  have hK : K.card ≤ (G a).card := by
    have h₁ := Finset.card_union_le H (up f X)
    have h₂ := mixed X hr g (hUX hgU) (bottom X hUX Finset.Subset.rfl)
    have h₃ : 0 < (G a).card := Finset.card_pos.mpr ⟨g, hg⟩
    have h₄ : H.card = (G a).card - 1 := Finset.card_erase_of_mem hg
    change (H ∪ up f X).card ≤ _
    omega
  refine ⟨K, hK, ?_, ?_⟩
  · intro hrig j hj
    rcases Finset.mem_union.mp hj with h | h
    · exact (Finset.mem_erase.mp h).2
    · have hz := hrig X hr g (hUX hgU) (bottom X hUX Finset.Subset.rfl)
      have hp : 0 < (up f X).card := Finset.card_pos.mpr ⟨j, h⟩
      omega
  intro b
  by_cases hb : Disjoint (B b) K
  · right
    intro hGU
    have hbX : B b ⊆ X := by
      intro j hj
      by_contra hjX
      have hn := Finset.disjoint_left.mp hb hj
      exact hn (Finset.mem_union_right _ (hstop j hjX
        (fun h => hn (Finset.mem_union_left _ h))))
    have hY : f (U ∪ B b) = true := by
      apply cert b _ Finset.subset_union_right
      apply Finset.disjoint_left.mpr
      intro j hj hjG
      rcases Finset.mem_union.mp hj with hu | hB
      · exact Finset.disjoint_left.mp hGU hjG hu
      · exact Finset.disjoint_left.mp (disj b) hB hjG
    have hrY := reject_interval f ud hgU hr bottom
      (Y := U ∪ B b) Finset.subset_union_left (Finset.union_subset hUX hbX)
    simp [hrY] at hY
  · exact Or.inl hb

private theorem singleton_load (f : Finset I → Bool) (ud : UniqueDel f)
    (w : J → ℝ) (B G : J → Finset I) (hw : ∀ a, 0 ≤ w a)
    (cap : ∀ i, load w B i ≤ 1)
    (hon : ∀ a, f (B a) = true) (disj : ∀ a, Disjoint (B a) (G a))
    (cert : ∀ a X, B a ⊆ X → Disjoint X (G a) → f X = true)
    (trip : ∀ a, ∀ g ∈ G a, f (insert g (B a)) = false)
    (a : J) {i : I} (he : B a = {i}) :
    2 * load w G i ≤ ((G a).card : ℝ) := by
  classical
  have hiG : i ∉ G a := Finset.disjoint_left.mp (disj a) (by simp [he])
  have meet (Z : Finset I) (hi : i ∈ Z) (hz : f Z = false) : ∃ j ∈ Z, j ∈ G a := by
    apply Finset.not_disjoint_iff.mp
    intro hd
    have ht := cert a Z (by rw [he]; exact Finset.singleton_subset_iff.mpr hi) hd
    simp [hz] at ht
  have per (b : J) : 2 * (if i ∈ G b then w b else 0) ≤
      w b * ∑ k ∈ B b, mark (G a) k := by
    by_cases h : i ∈ G b
    · rw [if_pos h]
      let Y := insert i (B b)
      have hiY : i ∈ Y := Finset.mem_insert_self _ _
      have hni : i ∉ B b := fun hb => Finset.disjoint_left.mp (disj b) hb h
      have hy : f Y = false := trip b i h
      obtain ⟨j, hj, hjG⟩ := meet Y hiY hy
      have hji : j ≠ i := fun e => hiG (e ▸ hjG)
      have hjB : j ∈ B b := (Finset.mem_insert.mp hj).resolve_left hji
      have hdel : f (Y.erase j) = false := by
        cases e : f (Y.erase j)
        · rfl
        · exact (hji (ud Y hy j hj e i hiY (by simpa [Y, hni] using hon b))).elim
      obtain ⟨k, hk, hkG⟩ := meet (Y.erase j) (Finset.mem_erase.mpr ⟨Ne.symm hji, hiY⟩) hdel
      have hki : k ≠ i := fun e => hiG (e ▸ hkG)
      have hkB : k ∈ B b := (Finset.mem_insert.mp (Finset.mem_erase.mp hk).2).resolve_left hki
      have hh := two_sum (B b) (mark (G a)) (mark_nn _) hkB hjB (Finset.mem_erase.mp hk).1
      have htwo : 2 ≤ ∑ k ∈ B b, mark (G a) k := by
        simpa only [mark, if_pos hkG, if_pos hjG, one_add_one_eq_two] using hh
      simpa only [mul_comm (2 : ℝ) (w b)] using mul_le_mul_of_nonneg_left htwo (hw b)
    · rw [if_neg h, mul_zero]
      exact mul_nonneg (hw b) (Finset.sum_nonneg fun k _ => mark_nn _ k)
  calc
    2 * load w G i = ∑ b, 2 * (if i ∈ G b then w b else 0) := by rw [load, Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun b _ => per b
    _ = ∑ k ∈ G a, load w B k := by rw [incidence, marked]
    _ ≤ _ := capacity cap _

/-- Without mixed rejecting stars, two blocks that avoid each other's guards
have identical guard sets. A fixed guard class is hit by three coordinates. -/
private theorem rigid_mass (f : Finset I → Bool) (zero : f ∅ = false)
    (ud : UniqueDel f) (rig : Rigid f)
    (rise : ∀ X, f X = false → (up f X).card ≤ 3)
    (w : J → ℝ) (B G : J → Finset I) (hw : ∀ a, 0 ≤ w a)
    (cap : ∀ i, load w B i ≤ 1) (disj : ∀ a, Disjoint (B a) (G a))
    (cert : ∀ a X, B a ⊆ X → Disjoint X (G a) → f X = true)
    (trip : ∀ a, ∀ g ∈ G a, f (insert g (B a)) = false)
    (six : ∀ a, (G a).card ≤ 6)
    (three : ∀ a, (B a).card ≠ 1 → (G a).card ≤ 3) : (∑ a, w a) ≤ 9 := by
  classical
  have mixed (X : Finset I) (hx : f X = false) (i : I) (hi : i ∈ X)
      (he : f (X.erase i) = true) : (up f X).card ≤ 1 := by
    rw [rig X hx i hi he]; decide
  have compat (a b : J) (hba : Disjoint (B b) (G a)) (hab : Disjoint (B a) (G b)) :
      G b ⊆ G a := by
    intro g hg
    obtain ⟨K, _, sub, cut⟩ := guard_cut f ud mixed B G disj cert trip b g hg
    rcases cut a with h | h
    · exact (h (Finset.disjoint_left.mpr fun j hj hk =>
        Finset.disjoint_left.mp hab hj (sub rig hk))).elim
    · obtain ⟨i, hi, hi'⟩ := Finset.not_disjoint_iff.mp h
      rcases Finset.mem_insert.mp hi' with rfl | hb
      · exact hi
      · exact (Finset.disjoint_left.mp hba hb hi).elim
  have local_cut (a : J) : ∃ K : Finset I, G a ⊆ K ∧ K.card ≤ (G a).card + 3 ∧
      ∀ b, Disjoint (B b) K → ¬Disjoint (B a) (G b) := by
    obtain ⟨X, _, hxG, hx, stop⟩ :=
      stop_reject f (U := ∅) (H := G a) (by simp) zero
    refine ⟨G a ∪ up f X, Finset.subset_union_left, ?_, ?_⟩
    · have h := Finset.card_union_le (G a) (up f X)
      have hr := rise X hx
      omega
    · intro b hb hab
      have hba : Disjoint (B b) (G a) := Finset.disjoint_left.mpr fun i hi hg =>
        Finset.disjoint_left.mp hb hi (Finset.mem_union_left _ hg)
      have hsub := compat a b hba hab
      have hBX : B b ⊆ X := by
        intro i hi
        by_contra hn
        exact Finset.disjoint_left.mp hb hi (Finset.mem_union_right _
          (stop i hn (Finset.disjoint_left.mp hba hi)))
      have ht := cert b X hBX (Finset.disjoint_left.mpr fun i hi hg =>
        Finset.disjoint_left.mp hxG hi (hsub hg))
      simp [hx] at ht
  by_cases sing : ∃ a, (B a).card = 1
  · obtain ⟨a, ha⟩ := sing
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp ha
    obtain ⟨K, hGK, hk, ht⟩ := local_cut a
    have every (b : J) : ¬Disjoint (B b) K := by
      intro hb
      obtain ⟨j, hj, hjG⟩ := Finset.not_disjoint_iff.mp (ht b hb)
      have hji : j = i := by simpa [hi] using hj
      subst j
      have hyes := cert a (insert i (B b))
        (by rw [hi]; exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
        (Finset.disjoint_left.mpr fun k hmem hg => by
          rcases Finset.mem_insert.mp hmem with rfl | h
          · exact Finset.disjoint_left.mp (disj a) (by simp [hi]) hg
          · exact Finset.disjoint_left.mp hb h (hGK hg))
      simp [trip b i hjG] at hyes
    have hc := cut_cost w B G hw cap K ∅ (fun b => Or.inl (every b))
    have hkn : K.card ≤ 9 := by have := six a; omega
    have hkr : (K.card : ℝ) ≤ 9 := by exact_mod_cast hkn
    simpa using (show (∑ a, w a) ≤ (9 : ℝ) by
      simp only [Finset.sum_empty, add_zero] at hc
      exact hc.trans hkr)
  · let W := ∑ a, w a
    have small (a : J) : (G a).card ≤ 3 := three a (fun h => sing ⟨a, h⟩)
    have price (a : J) : W - 6 ≤ ∑ i ∈ B a, load w G i := by
      obtain ⟨K, _, hk, cut⟩ := local_cut a
      have hc := cut_cost w B G hw cap K (B a) (fun b => by
        by_cases h : Disjoint (B b) K
        · exact Or.inr (fun hh => cut b h hh.symm)
        · exact Or.inl h)
      have hkn : K.card ≤ 6 := by have := small a; omega
      have hkr : (K.card : ℝ) ≤ 6 := by exact_mod_cast hkn
      dsimp only [W]
      linarith only [hkr, hc]
    have spent : W * (W - 6) ≤ W * 3 := by
      calc
        _ = ∑ a, w a * (W - 6) := by rw [← Finset.sum_mul]
        _ ≤ ∑ a, w a * ∑ i ∈ B a, load w G i :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (price a) (hw a)
        _ = ∑ i, load w G i * load w B i := incidence w B _
        _ ≤ ∑ i, load w G i := Finset.sum_le_sum fun i _ => by
          simpa using mul_le_mul_of_nonneg_left (cap i) (load_nn hw G i)
        _ = ∑ a, w a * ((G a).card : ℝ) := by
          simpa using (incidence w G (fun _ => (1 : ℝ))).symm
        _ ≤ ∑ a, w a * 3 := Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (by exact_mod_cast small a) (hw a)
        _ = W * 3 := by rw [← Finset.sum_mul]
    change W ≤ 9
    by_contra! h
    have hp : 0 < W := by linarith
    nlinarith only [spent, mul_pos hp (sub_pos.mpr h)]

private theorem packing_core (f : Finset I → Bool) (zero : f ∅ = false)
    (reject : ∀ X, f X = false → (up f X).card + 2 * (down f X).card ≤ 3)
    (policies : (∀ X, f X = true → (guard f X).card + 2 * (down f X).card ≤ 6) ∨
      ((∀ X, f X = true → (guard f X).card + 3 * (down f X).card ≤ 9) ∧ Rigid f))
    (w : J → ℝ) (A : J → Finset I)
    (hw : ∀ a, 0 ≤ w a) (onA : ∀ a, f (A a) = true)
    (capA : ∀ i, load w A i ≤ 1) : (∑ a, w a) ≤ 9 := by
  classical
  have del (X : Finset I) (hx : f X = false) (i : I) (hi : i ∈ X)
      (he : f (X.erase i) = true) : i ∈ down f X :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, by simp [he, hx]⟩
  have ud : UniqueDel f := by
    intro X hx i hi hei j hj hej
    have h := reject X hx
    have h1 : (down f X).card ≤ 1 := by omega
    first
    | exact Finset.card_le_one.mp h1 i (del X hx i hi hei) j (del X hx j hj hej)
    | exact Finset.card_le_one.mp h1 (del X hx i hi hei) (del X hx j hj hej)
  have mixed (X : Finset I) (hx : f X = false) (i : I) (hi : i ∈ X)
      (he : f (X.erase i) = true) : (up f X).card ≤ 1 := by
    have h := reject X hx
    have hpos := Finset.card_pos.mpr ⟨i, del X hx i hi he⟩
    omega
  have minimal (a : J) : ∃ B, B ⊆ A a ∧ f B = true ∧ ∀ i ∈ B, f (B.erase i) = false := by
    obtain ⟨B, ⟨hBA, he⟩, hm⟩ := start_at (fun X => X ⊆ A a ∧ f X = true)
      (U := A a) ⟨Finset.Subset.rfl, onA a⟩
    refine ⟨B, hBA, he, ?_⟩
    intro i hi
    cases e : f (B.erase i)
    · rfl
    · exact (hm i hi ⟨(Finset.erase_subset _ _).trans hBA, e⟩).elim
  choose B hBA hon hmin using minimal
  let G := fun a => guard f (B a)
  have cap (i : I) : load w B i ≤ 1 := by
    apply le_trans _ (capA i)
    unfold load
    apply Finset.sum_le_sum
    intro a _
    by_cases h : i ∈ B a
    · simp [h, hBA a h]
    · simp only [if_neg h]
      split_ifs <;> simp [hw]
  have disj (a : J) : Disjoint (B a) (G a) := Finset.disjoint_left.mpr
    fun _ hi hg => (Finset.mem_filter.mp hg).2.1 hi
  have cert (a : J) (X : Finset I) (h : B a ⊆ X) (hd : Disjoint X (G a)) :
      f X = true := certify f ud (hon a) h hd
  have trip (a : J) (g : I) (hg : g ∈ G a) : f (insert g (B a)) = false :=
    (Finset.mem_filter.mp hg).2.2
  have pos (a : J) : 0 < (B a).card := by
    by_contra! h
    have he : B a = ∅ := Finset.card_eq_zero.mp (by omega)
    have hh := hon a
    simp [he, zero] at hh
  have deletion_bound (a : J) : (B a).card ≤ (down f (B a)).card := by
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, by simp [hmin a i hi, hon a]⟩
  by_cases accept : ∀ X, f X = true → (guard f X).card + 2 * (down f X).card ≤ 6
  swap
  · obtain ⟨hthree, rig⟩ := policies.resolve_left accept
    have hraw (a : J) : (G a).card + 3 * (B a).card ≤ 9 := by
      change (guard f (B a)).card + 3 * (B a).card ≤ 9
      have h := hthree _ (hon a)
      have hh := deletion_bound a
      omega
    apply rigid_mass f zero ud rig (fun X hx => by have := reject X hx; omega)
      w B G hw cap disj cert trip
    · intro a
      have := hraw a
      have := pos a
      omega
    · intro a hn
      have := hraw a
      have := pos a
      omega
  have budget (a : J) : (G a).card + 2 * (B a).card ≤ 6 := by
    have h := accept _ (hon a)
    have hh := deletion_bound a
    change (guard f (B a)).card + 2 * (B a).card ≤ 6
    omega
  let S := up f ∅
  have hs : (S.card : ℝ) ≤ 3 := by
    have h := reject ∅ zero
    have h' : (up f ∅).card ≤ 3 := by omega
    exact_mod_cast h'
  let W := ∑ a, w a
  let D := fun i => load w G i
  have Dnn (i : I) : 0 ≤ D i := load_nn hw G i
  have gtotal : (∑ i, D i) ≤ 2 * W + 6 := by
    have per (a : J) : ((G a).card : ℝ) ≤ 2 + 2 * ∑ i ∈ B a, mark S i := by
      have h := budget a
      by_cases he : (B a).card = 1
      · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp he
        have hS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp,
          by simpa [hi] using hon a⟩
        have h4 : (G a).card ≤ 4 := by omega
        have h4' : ((G a).card : ℝ) ≤ 4 := by exact_mod_cast h4
        have hm : (∑ j ∈ B a, mark S j) = 1 := by simp [hi, mark, hS]
        linarith only [h4', hm]
      · have h₂ : (G a).card ≤ 2 := by have := pos a; omega
        have h₂' : ((G a).card : ℝ) ≤ 2 := by exact_mod_cast h₂
        linarith [Finset.sum_nonneg (s := B a) (fun i _ => mark_nn S i)]
    calc
      _ = ∑ a, w a * ((G a).card : ℝ) := by
        simpa [D] using (incidence w G (fun _ => (1 : ℝ))).symm
      _ ≤ ∑ a, (w a * 2 + 2 * (w a * ∑ i ∈ B a, mark S i)) := by
        apply Finset.sum_le_sum
        intro a _
        nlinarith only [mul_le_mul_of_nonneg_left (per a) (hw a)]
      _ = W * 2 + 2 * ∑ i ∈ S, load w B i := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, incidence, marked]
      _ ≤ _ := by linarith only [capacity cap S, hs]
  change W ≤ 9
  by_contra! bad
  let H := Finset.univ.filter fun i => 2 ≤ D i
  obtain ⟨X, _, hXH, hx, stop⟩ := stop_reject f (U := ∅) (H := H) (by simp) zero
  let T := up f X
  have ht : (T.card : ℝ) ≤ 3 := by
    have h := reject X hx
    have h' : (up f X).card ≤ 3 := by omega
    exact_mod_cast h'
  let p := fun i => D i + 4 * mark T i
  have pnn (i : I) : 0 ≤ p i := add_nonneg (Dnn i) (mul_nonneg (by norm_num) (mark_nn T i))
  have Dp (i : I) : D i ≤ p i := le_add_of_nonneg_right (mul_nonneg (by norm_num) (mark_nn T i))
  have price (a : J) : 4 ≤ ∑ i ∈ B a, p i := by
    by_cases touch : Disjoint (B a) T
    · by_cases inside : G a ⊆ H
      · have miss : ∃ i ∈ B a, i ∉ X := by
          by_contra! hall
          have he := cert a X (fun i hi => hall i hi)
            (Finset.disjoint_left.mpr fun j hj hjG => Finset.disjoint_left.mp hXH hj (inside hjG))
          simp [hx] at he
        obtain ⟨i, hi, hiX⟩ := miss
        have second : ∃ j ∈ B a, j ∉ insert i X := by
          by_contra! hall
          have hd : Disjoint (insert i X) (G a) := by
            apply Finset.disjoint_left.mpr
            intro j hj hg
            rcases Finset.mem_insert.mp hj with rfl | hj'
            · exact Finset.disjoint_left.mp (disj a) hi hg
            · exact Finset.disjoint_left.mp hXH hj' (inside hg)
          have he := cert a _ (fun j hj => hall j hj) hd
          exact Finset.disjoint_left.mp touch hi
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiX, he⟩)
        obtain ⟨j, hj, hjX⟩ := second
        have heavy (k : I) (hk : k ∈ B a) (hn : k ∉ X) : 2 ≤ p k := by
          have hH : k ∈ H := by
            by_contra hh
            exact Finset.disjoint_left.mp touch hk (stop k hn hh)
          exact le_trans (Finset.mem_filter.mp hH).2 (Dp k)
        have hji : j ≠ i := fun e => hjX (Finset.mem_insert.mpr (Or.inl e))
        have hn : j ∉ X := fun h => hjX (Finset.mem_insert_of_mem h)
        linarith only [heavy i hi hiX, heavy j hj hn, two_sum (B a) p pnn hj hi hji]
      · have ex : ∃ g ∈ G a, g ∉ H := by
          by_contra! hall
          exact inside (fun i hi => hall i hi)
        obtain ⟨g, hg, hout⟩ := ex
        have low : D g < 2 := lt_of_not_ge
          (fun h => hout (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        obtain ⟨K, hK, _, hcut⟩ := guard_cut f ud mixed B G disj cert trip a g hg
        have hc := cut_cost w B G hw cap K (insert g (B a)) hcut
        have hn : g ∉ B a := fun h => Finset.disjoint_left.mp (disj a) h hg
        change W ≤ (K.card : ℝ) + ∑ i ∈ insert g (B a), D i at hc
        rw [Finset.sum_insert hn] at hc
        have hsize : 2 ≤ (B a).card := by
          by_contra! hh
          have he : (B a).card = 1 := by have := pos a; omega
          obtain ⟨i, hsingle⟩ := Finset.card_eq_one.mp he
          have hlight := singleton_load f ud w B G hw cap hon disj cert trip a hsingle
          change 2 * D i ≤ ((G a).card : ℝ) at hlight
          have h4 : (G a).card ≤ 4 := by have := budget a; omega
          have h4' : ((G a).card : ℝ) ≤ 4 := by exact_mod_cast h4
          have hk4 : (K.card : ℝ) ≤ 4 := by exact_mod_cast hK.trans h4
          rw [hsingle, Finset.sum_singleton] at hc
          linarith only [hc, low, hlight, h4', hk4, bad]
        have h2 : (G a).card ≤ 2 := by have := budget a; omega
        have hk2 : (K.card : ℝ) ≤ 2 := by exact_mod_cast hK.trans h2
        have hsum : 4 ≤ ∑ i ∈ B a, D i := by linarith only [hc, low, bad, hk2]
        exact hsum.trans (Finset.sum_le_sum fun i _ => Dp i)
    · obtain ⟨i, hi, hiT⟩ := Finset.not_disjoint_iff.mp touch
      have h4 : 4 ≤ p i := by simpa [p, mark, hiT] using
        (le_add_of_nonneg_left (Dnn i) : (4 : ℝ) ≤ D i + 4)
      exact h4.trans (Finset.single_le_sum (fun j _ => pnn j) hi)
  have spent : W * 4 ≤ ∑ i, p i := by
    calc
      _ = ∑ a, w a * 4 := by rw [← Finset.sum_mul]
      _ ≤ ∑ a, w a * ∑ i ∈ B a, p i :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (price a) (hw a)
      _ = ∑ i, p i * load w B i := incidence w B p
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
        simpa using mul_le_mul_of_nonneg_left (cap i) (pnn i)
  have hmark : (∑ i, mark T i) = (T.card : ℝ) := by simpa using marked T (fun _ => (1 : ℝ))
  have total : (∑ i, p i) = (∑ i, D i) + 4 * T.card := by
    simp only [p, Finset.sum_add_distrib, ← Finset.mul_sum, hmark]
  linarith only [spent, total, ht, gtotal, bad]

theorem packing_le_nine (f : Finset I → Bool) (zero : f ∅ = false)
    (reject : ∀ X, f X = false → (up f X).card + 2 * (down f X).card ≤ 3)
    (accept : ∀ X, f X = true → (guard f X).card + 2 * (down f X).card ≤ 6)
    (w : J → ℝ) (A : J → Finset I)
    (hw : ∀ a, 0 ≤ w a) (onA : ∀ a, f (A a) = true)
    (capA : ∀ i, load w A i ≤ 1) : (∑ a, w a) ≤ 9 :=
  packing_core f zero reject (Or.inl accept) w A hw onA capA

private theorem reject_round (u d : ℕ) {q : ℝ} (hq : 3 / 2 < q)
    (h : (u : ℝ) + q * d ≤ 3) :
    u + 2 * d ≤ 3 ∧ (2 < q → 0 < d → u = 0) := by
  have hp : 0 < q := by linarith
  have hu : (0 : ℝ) ≤ u := Nat.cast_nonneg _
  have hd : d ≤ 1 := by
    by_contra! hh
    have h2 : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
    linarith only [h, hu, hq, mul_le_mul_of_nonneg_left h2 hp.le]
  by_cases e : d = 0
  · subst d
    simp only [Nat.cast_zero, mul_zero, add_zero] at h
    have hh : u ≤ 3 := by exact_mod_cast h
    exact ⟨by omega, fun _ hn => by omega⟩
  · have e' : d = 1 := by omega
    subst d
    simp only [Nat.cast_one, mul_one] at h
    have hh : u ≤ 1 := by
      by_contra! hn
      have hr : (2 : ℝ) ≤ u := by exact_mod_cast (show 2 ≤ u by omega)
      linarith
    refine ⟨by omega, ?_⟩
    intro hq' _
    by_contra hn
    have hr : (1 : ℝ) ≤ u := by exact_mod_cast (show 1 ≤ u by omega)
    linarith

private theorem accept_round (g d k : ℕ) {q : ℝ} (hp : 0 < q) (hk : q ≤ k)
    (h : (g : ℝ) + q * d ≤ 3 * q) : g + k * d ≤ 3 * k := by
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hd : (d : ℝ) ≤ 3 := by
    by_contra! hh
    nlinarith only [h, hg, mul_pos hp (sub_pos.mpr hh)]
  have hb : (g : ℝ) + (k : ℝ) * d ≤ 3 * k := by
    nlinarith only [h, mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hd)]
  exact_mod_cast hb

/-- At budget three, bit costs `1,q` with `3/2 < q ≤ 3` cannot give a
fractional counterexample at the rejecting empty input. -/
theorem weighted_packing_le_nine (f : Finset I → Bool) (zero : f ∅ = false)
    (q : ℝ) (hq : 3 / 2 < q) (hq3 : q ≤ 3)
    (reject : ∀ X, f X = false → ((up f X).card : ℝ) + q * (down f X).card ≤ 3)
    (accept : ∀ X, f X = true → ((guard f X).card : ℝ) + q * (down f X).card ≤ 3 * q)
    (w : J → ℝ) (A : J → Finset I) (hw : ∀ a, 0 ≤ w a)
    (onA : ∀ a, f (A a) = true) (capA : ∀ i, load w A i ≤ 1) :
    (∑ a, w a) ≤ 9 := by
  have hp : 0 < q := by linarith
  apply packing_core f zero (fun X hx => (reject_round _ _ hq (reject X hx)).1) ?_
    w A hw onA capA
  by_cases h2 : q ≤ 2
  · left
    intro X hx
    exact accept_round _ _ 2 hp (by simpa using h2) (accept X hx)
  · right
    refine ⟨fun X hx => accept_round _ _ 3 hp (by simpa using hq3) (accept X hx), ?_⟩
    intro X hx i hi he
    apply (reject_round _ _ hq (reject X hx)).2 (lt_of_not_ge h2)
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hi, by simp [he, hx]⟩⟩

end NineMass



end Problem

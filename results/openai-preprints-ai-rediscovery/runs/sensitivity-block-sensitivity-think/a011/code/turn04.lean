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

namespace BoundedReplay
namespace Corner

private noncomputable def step {I : Type} (x : I → Bool) (i : I) : I → Bool :=
  flip x {i}

private theorem step_comm {I : Type} (x : I → Bool) (i j : I) :
    step (step x i) j = step (step x j) i := by
  classical
  by_cases e : i = j
  · subst j
    rfl
  funext a
  by_cases hi : a = i
  · subst a
    simp [step, flip, e]
  by_cases hj : a = j
  · subst a
    simp [step, flip, Ne.symm e]
  simp [step, flip, hi, hj]

private noncomputable def dirs {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : Finset I :=
  Finset.univ.filter fun i => f (step x i) ≠ f x

@[simp] private theorem mem_dirs {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (i : I) :
    i ∈ dirs f x ↔ f (step x i) ≠ f x := by
  classical
  simp [dirs]

private theorem union_cap {α β : Type} [DecidableEq β]
    (A : Finset α) (D : α → Finset β) (k : ℕ)
    (h : ∀ i ∈ A, (D i).card ≤ k) :
    (A.biUnion D).card ≤ A.card * k := by
  calc
    _ ≤ ∑ i ∈ A, (D i).card := by apply Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ A, k := Finset.sum_le_sum h
    _ = _ := by simp

private theorem sparse_side {I : Type} (A B : Finset I) (D : I → Finset I)
    (k : ℕ) (hd : ∀ i, (D i).card ≤ k)
    (hit : ∀ i ∈ A, ∀ j ∈ B, j ∈ D i ∨ i ∈ D j)
    (hn : (k + 1)^2 < A.card + B.card) :
    A.card ≤ k ∨ B.card ≤ k := by
  classical
  let R (i : I) : Finset (I × I) := (D i).image fun j => (i, j)
  let S (j : I) : Finset (I × I) := (D j).image fun i => (i, j)
  have sub : A.product B ⊆ A.biUnion R ∪ B.biUnion S := by
    rintro ⟨i, j⟩ hp
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp
    rcases hit i hi j hj with h | h
    · exact Finset.mem_union.mpr <| Or.inl <| Finset.mem_biUnion.mpr
        ⟨i, hi, Finset.mem_image.mpr ⟨j, h, rfl⟩⟩
    · exact Finset.mem_union.mpr <| Or.inr <| Finset.mem_biUnion.mpr
        ⟨j, hj, Finset.mem_image.mpr ⟨i, h, rfl⟩⟩
  have edges : A.card * B.card ≤ A.card * k + B.card * k := by
    calc
      _ = (A.product B).card := by simp
      _ ≤ _ := Finset.card_le_card sub
      _ ≤ (A.biUnion R).card + (B.biUnion S).card := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add
        (union_cap A R k fun i _ => Finset.card_image_le.trans (hd i))
        (union_cap B S k fun j _ => Finset.card_image_le.trans (hd j))
  by_cases ha : A.card ≤ k
  · exact Or.inl ha
  right
  by_contra hb
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ A.card by omega)
  obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ B.card by omega)
  rw [hu, hv] at edges hn
  nlinarith [Nat.zero_le (u * v)]

theorem fill {I : Type} [Fintype I] (k : ℕ)
    (hn : (k + 1)^2 < Fintype.card I) (f : (I → Bool) → Bool)
    (hface : ∀ (x : I → Bool) (i : I), x i = true →
      ((Finset.univ.filter fun j : I => f (flip x {j}) ≠ f x).erase i).card ≤ k) :
    ∃ g : (I → Bool) → Bool,
      (∀ x, x ≠ (fun _ => false) → g x = f x) ∧ sensitivity g ≤ k := by
  classical
  let o : I → Bool := fun _ => false
  let p (i : I) := step o i
  let A := Finset.univ.filter fun i : I => f (p i) ≠ false
  let B := Finset.univ.filter fun i : I => f (p i) ≠ true
  let E (i : I) := (dirs f (p i)).erase i
  have he (i : I) : (E i).card ≤ k :=
    hface (p i) i (by simp [p, o, step, flip])
  have cover : A ∪ B = Finset.univ := by
    ext i
    cases e : f (p i) <;> simp [A, B, e]
  have hsize : Fintype.card I ≤ A.card + B.card := by
    simpa only [cover, Finset.card_univ] using Finset.card_union_le A B
  have different {a b : Bool} (ha : a ≠ false) (hb : b ≠ true) : a ≠ b := by
    intro h
    subst b
    cases a with
    | false => exact ha rfl
    | true => exact hb rfl
  have hit : ∀ i ∈ A, ∀ j ∈ B, j ∈ E i ∨ i ∈ E j := by
    intro i hi j hj
    have hcol : f (p i) ≠ f (p j) :=
      different (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    have hij : i ≠ j := fun eq => hcol (congrArg (fun t => f (p t)) eq)
    by_cases h : f (step (p i) j) = f (p i)
    · have eq : f (step (p j) i) = f (p i) :=
        (congrArg f (step_comm o j i)).trans h
      exact Or.inr <| Finset.mem_erase.mpr
        ⟨hij, (mem_dirs ..).mpr (fun e => hcol (eq.symm.trans e))⟩
    · exact Or.inl <| Finset.mem_erase.mpr ⟨Ne.symm hij, (mem_dirs ..).mpr h⟩
  obtain ⟨c, hc⟩ : ∃ c : Bool,
      (Finset.univ.filter fun i : I => f (p i) ≠ c).card ≤ k :=
    (sparse_side A B E k he hit (hn.trans_le hsize)).elim
      (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
  let g : (I → Bool) → Bool := fun x => if x = o then c else f x
  have agree (x : I → Bool) (hx : x ≠ o) : g x = f x := by simp [g, hx]
  have gp (i : I) : p i ≠ o := by
    intro e
    simpa [p, o, step, flip] using congrFun e i
  have gc : g o = c := by simp [g]
  have origin : (dirs g o).card ≤ k := by
    have eq : dirs g o = Finset.univ.filter fun i : I => f (p i) ≠ c := by
      ext i
      simp only [mem_dirs, Finset.mem_filter, Finset.mem_univ, true_and]
      change (g (p i) ≠ g o) ↔ _
      rw [agree _ (gp i), gc]
    rwa [eq]
  have facet (x : I → Bool) (i : I) (hi : x i = true) :
      ((dirs g x).erase i).card ≤ k := by
    have hx : x ≠ o := by
      intro e
      simp [e, o] at hi
    have eq : (dirs g x).erase i = (dirs f x).erase i := by
      ext j
      by_cases hji : j = i
      · subst j
        simp
      · have ht : step x j ≠ o := by
          intro e
          simpa [step, flip, Ne.symm hji, o, hi] using congrFun e i
        simp [hji, agree _ hx, agree _ ht]
    rw [eq]
    exact hface x i hi
  have nonzero (x : I → Bool) (hx : x ≠ o) : ∃ i, x i = true := by
    by_contra h
    apply hx
    funext i
    change x i = false
    cases e : x i with
    | false => rfl
    | true => exact (h ⟨i, e⟩).elim
  let up (x : I → Bool) := (dirs g x).filter fun j => x j = false
  have up_cap (x : I → Bool) : (up x).card ≤ k := by
    by_cases hx : x = o
    · subst x
      exact (Finset.card_le_card (Finset.filter_subset _ _)).trans origin
    obtain ⟨i, hi⟩ := nonzero x hx
    apply le_trans (Finset.card_le_card ?_) (facet x i hi)
    intro j hj
    obtain ⟨hd, hz⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_erase.mpr ⟨fun e => by subst j; simp [hi] at hz, hd⟩
  refine ⟨g, agree, ?_⟩
  unfold sensitivity
  apply Finset.sup_le
  intro x _
  change (dirs g x).card ≤ k
  by_contra! bad
  let D := dirs g x
  have hx : x ≠ o := by
    intro e
    rw [e] at bad
    exact (not_le_of_gt bad) origin
  have active (i : I) (hi : x i = true) : i ∈ D := by
    by_contra h
    have sub : D ⊆ D.erase i := by
      intro j hj
      exact Finset.mem_erase.mpr ⟨fun e => h (e ▸ hj), hj⟩
    exact (not_le_of_gt bad) ((Finset.card_le_card sub).trans (facet x i hi))
  obtain ⟨i₀, hi₀⟩ := nonzero x hx
  have dc : D.card ≤ k + 1 := by
    have hh := facet x i₀ hi₀
    change (D.erase i₀).card ≤ k at hh
    rw [Finset.card_erase_of_mem (active i₀ hi₀)] at hh
    omega
  let W := D ∪ D.biUnion (fun i => up (step x i))
  have small : W.card ≤ (k + 1)^2 := by
    calc
      _ ≤ D.card + (D.biUnion (fun i => up (step x i))).card :=
        Finset.card_union_le _ _
      _ ≤ (k + 1) + (k + 1) * k := Nat.add_le_add dc
        ((union_cap D _ k (fun i _ => up_cap (step x i))).trans
          (Nat.mul_le_mul_right k dc))
      _ = _ := by ring
  obtain ⟨j, hj⟩ : ∃ j, j ∉ W := by
    by_contra! h
    have sub : (Finset.univ : Finset I) ⊆ W := fun i _ => h i
    have hh := Finset.card_le_card sub
    rw [Finset.card_univ] at hh
    omega
  have hjD : j ∉ D := fun h => hj (Finset.mem_union.mpr (Or.inl h))
  have hxj : x j = false := by
    cases e : x j with
    | false => rfl
    | true => exact (hjD (active j e)).elim
  have center : g (step x j) = g x := by
    by_contra h
    exact hjD ((mem_dirs ..).mpr h)
  have sub : D ⊆ (dirs g (step x j)).erase j := by
    intro i hi
    have hij : i ≠ j := fun e => hjD (e ▸ hi)
    have hz : step x i j = false := by simp [step, flip, Ne.symm hij, hxj]
    have leaf : g (step (step x i) j) = g (step x i) := by
      by_contra h
      apply hj
      exact Finset.mem_union.mpr <| Or.inr <| Finset.mem_biUnion.mpr
        ⟨i, hi, Finset.mem_filter.mpr ⟨(mem_dirs ..).mpr h, hz⟩⟩
    apply Finset.mem_erase.mpr
    refine ⟨hij, (mem_dirs ..).mpr ?_⟩
    rw [step_comm x j i, leaf, center]
    exact (mem_dirs ..).mp hi
  exact (not_le_of_gt bad) ((Finset.card_le_card sub).trans
    (facet (step x j) j (by simp [step, flip, hxj])))

end Corner

private theorem at_le_global {J : Type} [Fintype J]
    (g : (J → Bool) → Bool) (y : J → Bool) : sensitivityAt g y ≤ sensitivity g := by
  classical
  unfold sensitivity
  apply Finset.le_sup
  apply Finset.mem_univ

variable {I : Type} [DecidableEq I]

private def predBad (T : Finset I) (F : Finset I → Bool) (c : Bool) : Finset T :=
  Finset.univ.filter fun i : T => F (T.erase i.val) ≠ c

private theorem mem_predBad (T : Finset I) (F : Finset I → Bool) (c : Bool) (i : T) :
    i ∈ predBad T F c ↔ F (T.erase i.val) ≠ c := by
  unfold predBad
  exact ⟨fun h => (Finset.mem_filter.mp h).2,
    fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩

private def stage (k : ℕ) (seed : Finset I → Bool) : ℕ → Finset I → Bool
  | 0 => seed
  | m + 1 => fun T =>
      if T.card ≤ 2 * k then seed T
      else decide ((predBad T (stage k seed m) true).card ≤ k)

def build (k : ℕ) (seed : Finset I → Bool) (T : Finset I) : Bool :=
  stage k seed T.card T

private theorem build_rule (k : ℕ) (seed : Finset I → Bool) (T : Finset I) :
    build k seed T =
      if T.card ≤ 2 * k then seed T
      else decide ((predBad T (build k seed) true).card ≤ k) := by
  change stage k seed T.card T = _
  cases e : T.card with
  | zero => simp [stage]
  | succ m =>
    have same : predBad T (stage k seed m) true = predBad T (build k seed) true := by
      ext i
      have hi : (T.erase i.val).card = m := by
        simp [Finset.card_erase_of_mem i.property, e]
      calc
        i ∈ predBad T (stage k seed m) true ↔ stage k seed m (T.erase i.val) ≠ true :=
          mem_predBad .. 
        _ ↔ build k seed (T.erase i.val) ≠ true := by
          unfold build
          rw [hi]
        _ ↔ i ∈ predBad T (build k seed) true := (mem_predBad ..).symm
    simp only [stage, same, e]

theorem build_on_trace (k : ℕ) (seed : Finset I → Bool) (T : Finset I)
    (h : T.card ≤ 2 * k) : build k seed T = seed T := by
  rw [build_rule, if_pos h]

private theorem forced (k : ℕ) (seed : Finset I → Bool) (T : Finset I)
    (h : 2 * k < T.card) (c : Bool) (hc : (predBad T (build k seed) c).card ≤ k) :
    build k seed T = c := by
  rw [build_rule, if_neg (Nat.not_le_of_gt h)]
  cases c with
  | true => simp [hc]
  | false =>
    have hn : ¬ (predBad T (build k seed) true).card ≤ k := by
      intro ht
      have sub : (Finset.univ : Finset T) ⊆
          predBad T (build k seed) false ∪ predBad T (build k seed) true := by
        intro i _
        cases hi : build k seed (T.erase i.val) <;> simp [mem_predBad, hi]
      have sz := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
      rw [Finset.card_univ, Fintype.card_coe] at sz
      omega
    simp [hn]

noncomputable def zeros (T : Finset I) (x : T → Bool) : Finset I := by
  classical
  exact T.filter fun a => ∃ h : a ∈ T, x ⟨a, h⟩ = false

noncomputable def face (F : Finset I → Bool) (T : Finset I) (x : T → Bool) : Bool :=
  F (zeros T x)

private theorem zeros_sub (T : Finset I) (x : T → Bool) : zeros T x ⊆ T :=
  Finset.filter_subset _ _

private theorem in_zeros (T : Finset I) (x : T → Bool) {a : I} (ha : a ∈ T) :
    a ∈ zeros T x ↔ x ⟨a, ha⟩ = false := by
  classical
  constructor
  · intro h
    obtain ⟨_, hv⟩ := (Finset.mem_filter.mp h).2
    exact hv
  · intro h
    exact Finset.mem_filter.mpr ⟨ha, ha, h⟩

private theorem zeros_origin (T : Finset I) : zeros T (fun _ => false) = T := by
  apply Finset.Subset.antisymm (zeros_sub ..)
  intro a ha
  exact (in_zeros _ _ ha).mpr rfl

private theorem zeros_single_flip (T : Finset I) (i : T) :
    zeros T (flip (fun _ => false) {i}) = T.erase i.val := by
  classical
  ext a
  by_cases ha : a ∈ T
  · rw [in_zeros _ _ ha]
    by_cases e : a = i.val
    · subst a
      simp [flip]
    · have ne : (⟨a, ha⟩ : T) ≠ i := fun h => e (congrArg Subtype.val h)
      simp [flip, ne, e, ha]
  · exact iff_of_false (fun h => ha (zeros_sub _ _ h))
      (fun h => ha (Finset.mem_erase.mp h).2)

private theorem erase_facet (F : Finset I → Bool) (T : Finset I) (k : ℕ)
    (x : T → Bool) (i : T) (hx : x i = true)
    (H : sensitivity (face F (T.erase i.val)) ≤ k) :
    ((Finset.univ.filter fun j : T => face F T (flip x {j}) ≠ face F T x).erase i).card ≤ k := by
  classical
  let U := T.erase i.val
  let emb : U ↪ T :=
    ⟨fun b => ⟨b.val, (Finset.mem_erase.mp b.property).2⟩,
      fun _ _ h => Subtype.ext (congrArg (fun z : T => z.val) h)⟩
  let y : U → Bool := fun b => x (emb b)
  have sync (v : T → Bool) (hv : v i = true) :
      zeros U (fun b => v (emb b)) = zeros T v := by
    apply Finset.Subset.antisymm
    · intro a ha
      have hu := zeros_sub U _ ha
      have ht := (Finset.mem_erase.mp hu).2
      exact (in_zeros T _ ht).mpr ((in_zeros U _ hu).mp ha)
    · intro a ha
      have ht := zeros_sub T v ha
      have hh := (in_zeros T v ht).mp ha
      have hn : a ≠ i.val := by
        intro he
        subst a
        change v i = false at hh
        simp [hv] at hh
      have hu : a ∈ U := Finset.mem_erase.mpr ⟨hn, ht⟩
      exact (in_zeros U _ hu).mpr hh
  have commute (a : U) :
      (fun b => flip x {emb a} (emb b)) = flip y {a} := by
    funext b
    by_cases e : b = a
    · subst b
      simp [flip, y]
    · have he : emb b ≠ emb a := fun h => e (emb.injective h)
      simp [flip, y, e, he]
  let Z := Finset.univ.filter fun a : U => face F U (flip y {a}) ≠ face F U y
  have cap : Z.card ≤ k := (at_le_global (face F U) y).trans H
  apply le_trans (Finset.card_le_card (t := Z.image emb) ?_) (Finset.card_image_le.trans cap)
  intro j hj
  obtain ⟨hne, hd⟩ := Finset.mem_erase.mp hj
  have hn : j.val ≠ i.val := fun h => hne (Subtype.ext h)
  let a : U := ⟨j.val, Finset.mem_erase.mpr ⟨hn, j.property⟩⟩
  have ha : emb a = j := rfl
  have ht : flip x {emb a} i = true := by simp [flip, ha, Ne.symm hne, hx]
  refine Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ha⟩
  change F (zeros U (flip y {a})) ≠ F (zeros U y)
  rw [← commute a, sync _ ht, sync x hx, ha]
  exact (Finset.mem_filter.mp hd).2

/-- Only the trace through layer `2*k` is guessed. Its deterministic extension
has sensitivity at most `k` if every face on at most `(k+1)^2` coordinates passes. -/
theorem replay_of_small_faces (k : ℕ) (seed : Finset I → Bool)
    (check : ∀ T : Finset I, T.card ≤ (k + 1)^2 →
      sensitivity (face (build k seed) T) ≤ k) :
    ∀ T : Finset I, sensitivity (face (build k seed) T) ≤ k := by
  classical
  let F := build k seed
  suffices main : ∀ n : ℕ, ∀ T : Finset I, T.card = n → sensitivity (face F T) ≤ k from
    fun T => main T.card T rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T hT
    by_cases small : T.card ≤ (k + 1)^2
    · exact check T small
    have big : (k + 1)^2 < Fintype.card T := by
      rw [Fintype.card_coe]
      omega
    have prev (i : T) : sensitivity (face F (T.erase i.val)) ≤ k := by
      have pos : 0 < T.card := Finset.card_pos.mpr ⟨i.val, i.property⟩
      have lt : (T.erase i.val).card < n := by
        rw [Finset.card_erase_of_mem i.property]
        omega
      exact ih _ lt _ rfl
    obtain ⟨g, agree, hg⟩ := Corner.fill k big (face F T)
      (fun x i hi => erase_facet F T k x i hi (prev i))
    let o : T → Bool := fun _ => false
    let c := g o
    have hg₀ : sensitivityAt g o ≤ k := (at_le_global g o).trans hg
    have eq : predBad T F c =
        Finset.univ.filter fun i : T => g (flip o {i}) ≠ g o := by
      ext i
      have hn : flip o {i} ≠ o := by
        intro he
        simpa [o, flip] using congrFun he i
      have he := agree (flip o {i}) hn
      change g (flip o {i}) = F (zeros T (flip (fun _ => false) {i})) at he
      rw [zeros_single_flip] at he
      simp only [mem_predBad, Finset.mem_filter, Finset.mem_univ, true_and, he, c]
    have hc : (predBad T F c).card ≤ k := by
      rw [eq]
      exact hg₀
    have high : 2*k < T.card := by
      have hlt : (k + 1)^2 < T.card := Nat.lt_of_not_ge small
      nlinarith [Nat.zero_le (k*k)]
    have pick := forced k seed T high c hc
    have same : face F T = g := by
      funext x
      by_cases hx : x = o
      · subst x
        change F (zeros T (fun _ => false)) = c
        rw [zeros_origin]
        exact pick
      · exact (agree x hx).symm
    rw [same]
    exact hg

private theorem pack_le_global {J : Type} [Fintype J]
    (f : (J → Bool) → Bool) (x : J → Bool) (blocks : Finset (Finset J))
    (h : (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
      (∀ B ∈ blocks, B.Nonempty ∧ f (flip x B) ≠ f x)) :
    blocks.card ≤ blockSensitivity f := by
  classical
  have localBound : blocks.card ≤ blockSensitivityAt f x := by
    unfold blockSensitivityAt
    refine le_trans ?_ (Finset.le_sup (show blocks ∈ _ from ?_))
    · simp only [if_pos h, le_refl]
    · apply Finset.mem_univ
  refine localBound.trans ?_
  unfold blockSensitivity
  apply Finset.le_sup
  apply Finset.mem_univ

private theorem zeros_ones (T : Finset I) : zeros T (fun _ => true) = ∅ := by
  ext a
  constructor
  · intro ha
    have ht := zeros_sub T _ ha
    have h : true = false := (in_zeros T (fun _ => true) ht).mp ha
    cases h
  · intro ha
    simp at ha

private theorem zeros_flip_ones (T : Finset I) (B : Finset T) :
    zeros T (flip (fun _ => true) B) = B.image (fun i : T => i.val) := by
  classical
  ext a
  constructor
  · intro ha
    have ht := zeros_sub T _ ha
    have hv := (in_zeros T (flip (fun _ => true) B) ht).mp ha
    have hb : (⟨a, ht⟩ : T) ∈ B := by
      by_contra hn
      simp [flip, hn] at hv
    exact Finset.mem_image.mpr ⟨⟨a, ht⟩, hb, rfl⟩
  · intro ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    apply (in_zeros T _ i.property).mpr
    simp [flip, hi]

/-- Disjoint blocks pinned in the trace survive replay as witnesses for the
formal block sensitivity; no values above the trace need to be supplied. -/
theorem realize_pinned_blocks (k : ℕ) (seed : Finset I → Bool) (T : Finset I)
    (blocks : Finset (Finset T))
    (check : ∀ U : Finset I, U.card ≤ (k + 1)^2 →
      sensitivity (face (build k seed) U) ≤ k)
    (hz : seed ∅ = false)
    (disj : ∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B)
    (pins : ∀ B ∈ blocks, B.Nonempty ∧ B.card ≤ 2*k ∧
      seed (B.image (fun i : T => i.val)) = true) :
    ∃ f : (T → Bool) → Bool, sensitivity f ≤ k ∧ blocks.card ≤ blockSensitivity f := by
  classical
  let f := face (build k seed) T
  let x : T → Bool := fun _ => true
  have h0 : f x = false := by
    change build k seed (zeros T (fun _ => true)) = false
    rw [zeros_ones, build_on_trace k seed ∅ (by simp), hz]
  refine ⟨f, replay_of_small_faces k seed check T, pack_le_global f x blocks ⟨disj, ?_⟩⟩
  intro B hB
  obtain ⟨hne, hs, hp⟩ := pins B hB
  have hc : (B.image (fun i : T => i.val)).card ≤ 2*k := Finset.card_image_le.trans hs
  have h1 : f (flip x B) = true := by
    change build k seed (zeros T (flip (fun _ => true) B)) = true
    rw [zeros_flip_ones, build_on_trace k seed _ hc, hp]
  exact ⟨hne, by simp [h1, h0]⟩

end BoundedReplay



end Problem

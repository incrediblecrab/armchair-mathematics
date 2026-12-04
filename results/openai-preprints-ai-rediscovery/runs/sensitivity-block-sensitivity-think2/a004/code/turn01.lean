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

namespace UniformRows

open scoped Classical BigOperators

/-- On inputs supported in `A`, the table is exactly AND on `A`.
For nonempty `A` this pins every proper subset to false, not just the empty input. -/
def MinimalRow {I : Type} (f : (I → Bool) → Bool) (A : Finset I) : Prop :=
  ∀ x : I → Bool, (∀ i, x i = true → i ∈ A) →
    (f x = true ↔ ∀ i ∈ A, x i = true)

def Axis (I : Type) : ℕ → Type
  | 0 => Unit
  | t + 1 => I × Axis I t

noncomputable instance axisFintype {I : Type} [Fintype I] :
    (t : ℕ) → Fintype (Axis I t)
  | 0 => inferInstanceAs (Fintype Unit)
  | t + 1 =>
    letI : Fintype (Axis I t) := axisFintype (I := I) t
    inferInstanceAs (Fintype (I × Axis I t))

private theorem axis_card (I : Type) [Fintype I] (t : ℕ) :
    Fintype.card (Axis I t) = Fintype.card I ^ t := by
  induction t with
  | zero =>
    change Fintype.card Unit = _
    simp
  | succ t ih =>
    change Fintype.card (I × Axis I t) = _
    rw [Fintype.card_prod, ih, pow_succ, Nat.mul_comm]

def compose {I K : Type} (f : (I → Bool) → Bool) (g : (K → Bool) → Bool)
    (z : I × K → Bool) : Bool :=
  f fun i => g fun j => z (i, j)

def table {I : Type} (f : (I → Bool) → Bool) :
    (t : ℕ) → (Axis I t → Bool) → Bool
  | 0 => fun z => z ()
  | t + 1 => compose f (table f t)

def rect {I J : Type} (A : J → Finset I) :
    (t : ℕ) → Axis J t → Finset (Axis I t)
  | 0, _ => {()}
  | t + 1, w => (A w.1).product (rect A t w.2)

private noncomputable def dirs {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : Finset I :=
  Finset.univ.filter fun i => f (flip x {i}) ≠ f x

private theorem dirs_le {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) :
    (dirs f x).card ≤ sensitivity f := by
  change sensitivityAt f x ≤ Finset.univ.sup (sensitivityAt f)
  exact Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ x)

private theorem eq_not_of_ne {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

private theorem compose_le {I K : Type} [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool) (g : (K → Bool) → Bool) :
    sensitivity (compose f g) ≤ sensitivity f * sensitivity g := by
  classical
  apply Finset.sup_le
  intro z _
  let row (i : I) (j : K) := z (i, j)
  let y (i : I) := g (row i)
  let A := dirs f y
  let B (i : I) := dirs g (row i)
  have hit (i : I) (j : K)
      (hh : compose f g (flip z {(i,j)}) ≠ compose f g z) :
      i ∈ A ∧ j ∈ B i := by
    let y' (a : I) := g fun b => flip z {(i,j)} (a,b)
    have hout : f y' ≠ f y := hh
    have off (a : I) (ha : a ≠ i) : y' a = y a := by
      apply congrArg g
      funext b
      simp [flip, row, Prod.mk.injEq, ha]
    have hon : y' i = g (flip (row i) {j}) := by
      apply congrArg g
      funext b
      simp [flip, row, Prod.mk.injEq]
    have hd : y' i ≠ y i := by
      intro e
      apply hout
      apply congrArg f
      funext a
      by_cases ha : a = i
      · subst a
        exact e
      · exact off a ha
    have hy : y' = flip y {i} := by
      funext a
      by_cases ha : a = i
      · subst a
        simpa [flip] using eq_not_of_ne hd
      · simpa [flip, ha] using off a ha
    constructor
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun e => hout ((congrArg f hy).trans e)⟩
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun e => hd (hon.trans e)⟩
  calc
    sensitivityAt (compose f g) z ≤
        (A.biUnion fun i => (B i).image fun j => (i,j)).card := by
      apply Finset.card_le_card
      rintro ⟨i,j⟩ hp
      obtain ⟨hi,hj⟩ := hit i j (Finset.mem_filter.mp hp).2
      exact Finset.mem_biUnion.mpr
        ⟨i, hi, Finset.mem_image.mpr ⟨j, hj, rfl⟩⟩
    _ ≤ ∑ i ∈ A, ((B i).image fun j => (i,j)).card := by
      apply Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ A, sensitivity g := by
      apply Finset.sum_le_sum
      intro i _
      exact le_trans Finset.card_image_le (dirs_le g (row i))
    _ = A.card * sensitivity g := by simp
    _ ≤ sensitivity f * sensitivity g :=
      Nat.mul_le_mul_right _ (dirs_le f y)

private theorem table_le {I : Type} [Fintype I] (f : (I → Bool) → Bool) (t : ℕ) :
    sensitivity (table f t) ≤ sensitivity f ^ t := by
  induction t with
  | zero =>
    apply Finset.sup_le
    intro x _
    calc
      sensitivityAt (table f 0) x ≤ Fintype.card (Axis I 0) := Finset.card_le_univ _
      _ = sensitivity f ^ 0 := by simp [axis_card]
  | succ t ih =>
    calc
      sensitivity (table f (t+1)) ≤ sensitivity f * sensitivity (table f t) :=
        compose_le f (table f t)
      _ ≤ sensitivity f * sensitivity f ^ t := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ, Nat.mul_comm]

private theorem compose_minimal {I K : Type} {f : (I → Bool) → Bool}
    {g : (K → Bool) → Bool} {A : Finset I} {B : Finset K}
    (ha : MinimalRow f A) (hb : MinimalRow g B) (hne : B.Nonempty) :
    MinimalRow (compose f g) (A.product B) := by
  intro z hz
  let y (i : I) := g fun j => z (i,j)
  have hr (i : I) : y i = true ↔ ∀ j ∈ B, z (i,j) = true :=
    hb _ fun j hj => (Finset.mem_product.mp (hz (i,j) hj)).2
  obtain ⟨b, hbmem⟩ := hne
  have hy (i : I) (hi : y i = true) : i ∈ A :=
    (Finset.mem_product.mp (hz (i,b) ((hr i).mp hi b hbmem))).1
  change f y = true ↔ _
  rw [ha y hy]
  constructor
  · rintro h ⟨i,j⟩ hij
    exact (hr i).mp (h i (Finset.mem_product.mp hij).1) j (Finset.mem_product.mp hij).2
  · intro h i hi
    exact (hr i).mpr fun j hj => h (i,j) (Finset.mem_product.mpr ⟨hi,hj⟩)

private theorem rect_nonempty {I J : Type} (A : J → Finset I)
    (hne : ∀ j, (A j).Nonempty) (t : ℕ) :
    ∀ w : Axis J t, (rect A t w).Nonempty := by
  induction t with
  | zero =>
    intro _
    exact ⟨(), Finset.mem_singleton_self _⟩
  | succ t ih =>
    intro w
    obtain ⟨i,hi⟩ := hne w.1
    obtain ⟨j,hj⟩ := ih w.2
    exact ⟨(i,j), Finset.mem_product.mpr ⟨hi,hj⟩⟩

private theorem rect_minimal {I J : Type} (f : (I → Bool) → Bool)
    (A : J → Finset I) (hne : ∀ j, (A j).Nonempty)
    (hm : ∀ j, MinimalRow f (A j)) (t : ℕ) :
    ∀ w : Axis J t, MinimalRow (table f t) (rect A t w) := by
  induction t with
  | zero =>
    intro w z _
    change z () = true ↔ ∀ i ∈ ({()} : Finset Unit), z i = true
    simp
  | succ t ih =>
    intro w
    exact compose_minimal (hm w.1) (ih w.2) (rect_nonempty A hne t w.2)

private theorem rect_disjoint {I J : Type} (A : J → Finset I)
    (hd : ∀ a b, a ≠ b → Disjoint (A a) (A b)) (t : ℕ) :
    ∀ v w : Axis J t, v ≠ w → Disjoint (rect A t v) (rect A t w) := by
  induction t with
  | zero =>
    intro v w h
    exact (h (@Subsingleton.elim Unit _ v w)).elim
  | succ t ih =>
    rintro ⟨i,v⟩ ⟨j,w⟩ h
    change Disjoint ((A i).product (rect A t v)) ((A j).product (rect A t w))
    apply Finset.disjoint_left.mpr
    intro p hp hq
    by_cases e : i = j
    · subst j
      have hne : v ≠ w := fun he => h (by cases he; rfl)
      exact Finset.disjoint_left.mp (ih v w hne)
        (Finset.mem_product.mp hp).2 (Finset.mem_product.mp hq).2
    · exact Finset.disjoint_left.mp (hd i j e)
        (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hq).1

private def count {J : Type} [DecidableEq J] :
    (t : ℕ) → Axis J t → J → ℕ
  | 0, _, _ => 0
  | t + 1, w, j => count t w.2 j + (if j = w.1 then 1 else 0)

private theorem count_le {J : Type} [DecidableEq J] (t : ℕ) :
    ∀ (w : Axis J t) (j : J), count t w j ≤ t := by
  induction t with
  | zero => intro _ _; exact Nat.le_refl 0
  | succ t ih =>
    intro w j
    change count t w.2 j + (if j = w.1 then 1 else 0) ≤ t + 1
    exact Nat.add_le_add (ih _ _) (by split <;> decide)

private theorem rect_card {I J : Type} [Fintype J] [DecidableEq J]
    (A : J → Finset I) (t : ℕ) :
    ∀ w : Axis J t, (rect A t w).card = ∏ j : J, (A j).card ^ count t w j := by
  have one (a : J) :
      (∏ j : J, (A j).card ^ (if j = a then 1 else 0 : ℕ)) = (A a).card := by
    calc
      _ = ∏ j : J, (if j = a then (A a).card else 1) := by
        apply Finset.prod_congr rfl
        intro j _
        by_cases h : j = a <;> simp [h]
      _ = _ := by simp
  induction t with
  | zero => intro w; simp [rect, count]
  | succ t ih =>
    intro w
    change ((A w.1).product (rect A t w.2)).card =
      ∏ j : J, (A j).card ^ (count t w.2 j + (if j = w.1 then 1 else 0))
    rw [Finset.card_product, ih w.2]
    simp_rw [pow_add]
    rw [Finset.prod_mul_distrib, one, Nat.mul_comm]

/-- At every depth the amplified packing admits a layer of equal-size *minimal*
blocks. The loss is only polynomial in the depth, even when the seed blocks
have different sizes. Thus a strict exponential advantage over squared
sensitivity survives the equal-size requirement. -/
theorem uniform_minimal_block_amplification {I J : Type} [Fintype I] [Fintype J]
    (f : (I → Bool) → Bool) (A : J → Finset I)
    (hne : ∀ j, (A j).Nonempty) (hm : ∀ j, MinimalRow f (A j))
    (hd : ∀ a b, a ≠ b → Disjoint (A a) (A b)) (t : ℕ) :
    ∃ (U : Finset (Axis J t)) (k : ℕ),
      Fintype.card J ^ t ≤ (t + 1) ^ Fintype.card J * U.card ∧
      sensitivity (table f t) ≤ sensitivity f ^ t ∧
      (∀ w ∈ U, (rect A t w).Nonempty ∧ (rect A t w).card = k ∧
        MinimalRow (table f t) (rect A t w)) ∧
      (∀ v ∈ U, ∀ w ∈ U, v ≠ w → Disjoint (rect A t v) (rect A t w)) := by
  classical
  let code (w : Axis J t) (j : J) : Fin (t+1) :=
    ⟨count t w j, Nat.lt_succ_of_le (count_le t w j)⟩
  let fiber (c : J → Fin (t+1)) : Finset (Axis J t) :=
    Finset.univ.filter fun w => code w = c
  have hu : (Finset.univ : Finset (J → Fin (t+1))).Nonempty :=
    ⟨fun _ => 0, Finset.mem_univ _⟩
  obtain ⟨c, _, hc⟩ := Finset.exists_max_image _ (fun a => (fiber a).card) hu
  have cover : (Finset.univ : Finset (Axis J t)) =
      (Finset.univ : Finset (J → Fin (t+1))).biUnion fiber := by
    apply Finset.ext
    intro w
    constructor
    · intro _
      exact Finset.mem_biUnion.mpr
        ⟨code w, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    · intro _
      exact Finset.mem_univ _
  refine ⟨fiber c, ∏ j : J, (A j).card ^ (c j).val, ?_, table_le f t, ?_,
    fun v _ w _ h => rect_disjoint A hd t v w h⟩
  · calc
      Fintype.card J ^ t = (Finset.univ : Finset (Axis J t)).card := by
        rw [Finset.card_univ, axis_card]
      _ = _ := congrArg Finset.card cover
      _ ≤ ∑ a : J → Fin (t+1), (fiber a).card := by apply Finset.card_biUnion_le
      _ ≤ ∑ _a : J → Fin (t+1), (fiber c).card :=
        Finset.sum_le_sum fun a ha => hc a ha
      _ = _ := by simp [Fintype.card_fun]
  · intro w hw
    have e : code w = c := (Finset.mem_filter.mp hw).2
    refine ⟨rect_nonempty A hne t w, ?_, rect_minimal f A hne hm t w⟩
    simpa only [← e] using rect_card A t w

end UniformRows



end Problem

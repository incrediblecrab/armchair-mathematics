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

namespace MedianCharge

private noncomputable def mark (p : Prop) : ℝ := if p then 1 else 0

private theorem mark_nonneg (p : Prop) : 0 ≤ mark p := by
  classical
  by_cases h : p <;> simp [mark, h]

private theorem mark_sum {T : Type} [Fintype T] (p : T → Prop) :
    (∑ t, mark (p t)) = ((Finset.univ.filter p).card : ℝ) := by
  classical
  unfold mark
  rw [← Finset.sum_filter]
  simp

private def pin {I : Type} (f : (I → Bool) → Bool) (x : I → Bool) (i : I) : Prop :=
  f (flip x {i}) ≠ f x

private theorem star_sum {I : Type} [Fintype I] (f : (I → Bool) → Bool) (x : I → Bool) :
    (∑ i, mark (pin f x i)) = (sensitivityAt f x : ℝ) := by
  classical
  refine (mark_sum (pin f x)).trans ?_
  unfold sensitivityAt
  apply congrArg (fun S : Finset I => (S.card : ℝ))
  ext i
  simp [pin]

noncomputable def bitSensitivity {I : Type} [Fintype I] (u : Bool → ℝ)
    (f : (I → Bool) → Bool) (x : I → Bool) : ℝ :=
  ∑ i, u (x i) * mark (pin f x i)

private theorem bool_opp {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

private noncomputable def fit {I : Type} (f : (I → Bool) → Bool)
    (z : I → Bool) (i : I) (b : Bool) : I → Bool :=
  if z i ≠ b ∧ f (flip z {i}) = f z then flip z {i} else z

private theorem fit_value {I : Type} (f : (I → Bool) → Bool)
    (z : I → Bool) (i : I) (b : Bool) : f (fit f z i b) = f z := by
  classical
  unfold fit
  split
  next h => exact h.2
  next => rfl

private theorem fit_other {I : Type} (f : (I → Bool) → Bool)
    (z : I → Bool) (i : I) (b : Bool) (k : I) (hk : k ≠ i) :
    fit f z i b k = z k := by
  classical
  unfold fit
  split <;> simp [flip, hk]

private theorem fit_miss {I : Type} (f : (I → Bool) → Bool)
    (z : I → Bool) (i : I) (b : Bool) :
    fit f z i b i ≠ b ↔ z i ≠ b ∧ pin f z i := by
  classical
  by_cases h : z i ≠ b ∧ f (flip z {i}) = f z
  · rw [fit, if_pos h]
    have e : (flip z {i}) i = b := by
      simpa [flip] using (bool_opp (Ne.symm h.1)).symm
    simp [e, pin, h.2]
  · rw [fit, if_neg h]
    unfold pin
    tauto

private noncomputable def load {I J : Type} [Fintype J] (w : J → ℝ)
    (x : I → Bool) (z : J → I → Bool) (i : I) : ℝ :=
  ∑ j, w j * mark (z j i ≠ x i)

private theorem row_two {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x z : I → Bool) (hf : f z ≠ f x) :
    (2 : ℝ) ≤ (∑ i, mark (z i ≠ x i)) +
      ∑ i, mark (z i ≠ x i ∧ pin f x i) := by
  classical
  let D := Finset.univ.filter fun i => z i ≠ x i
  have hcard : (∑ i, mark (z i ≠ x i)) = (D.card : ℝ) := by
    refine (mark_sum (fun i : I => z i ≠ x i)).trans ?_
    apply congrArg (fun S : Finset I => (S.card : ℝ))
    ext i
    simp [D]
  have hex : ∃ i, z i ≠ x i := by
    by_contra! h
    exact hf (congrArg f (funext h))
  obtain ⟨k, hk⟩ := hex
  have hpos : 0 < D.card := Finset.card_pos.mpr
    ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  by_cases htwo : 2 ≤ D.card
  · have hr : (2 : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast htwo
    have hn : 0 ≤ ∑ i, mark (z i ≠ x i ∧ pin f x i) :=
      Finset.sum_nonneg fun _ _ => mark_nonneg _
    linarith only [hcard, hr, hn]
  have hone : D.card = 1 := by omega
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hone
  have hm (a : I) : z a ≠ x a ↔ a = i := by
    have he : a ∈ D ↔ a ∈ ({i} : Finset I) := by rw [hi]
    simpa [D] using he
  have hz : z = flip x {i} := by
    funext a
    by_cases ha : a = i
    · subst a
      simpa [flip] using bool_opp ((hm i).2 rfl)
    · have he : z a = x a := by
        by_contra h
        exact ha ((hm a).1 h)
      simp [flip, ha, he]
  have hp : pin f x i := by
    change f (flip x {i}) ≠ f x
    rwa [← hz]
  have hcharge : (1 : ℝ) ≤ ∑ a, mark (z a ≠ x a ∧ pin f x a) := by
    calc
      (1 : ℝ) = mark (z i ≠ x i ∧ pin f x i) := by
        simp [mark, (hm i).2 rfl, hp]
      _ ≤ _ := Finset.single_le_sum
        (fun (a : I) _ => mark_nonneg (z a ≠ x a ∧ pin f x a)) (Finset.mem_univ i)
  rw [hcard, hone]
  push_cast
  linarith only [hcharge]

theorem weighted_fiber_inequality {I J : Type} [Fintype I] [Fintype J]
    (f : (I → Bool) → Bool) (x₀ : I → Bool) (B : J → Finset I)
    (w : J → ℝ) (u : Bool → ℝ) (d s₀ t₀ t₁ : ℝ)
    (hw : ∀ j, 0 ≤ w j) (hu : ∀ b, 0 ≤ u b) (hd : 0 ≤ d)
    (hB : ∀ j, f (flip x₀ (B j)) ≠ f x₀)
    (hc : ∀ i, (∑ j, if i ∈ B j then w j else 0) ≤ d)
    (h₀ : ∀ y, f y = f x₀ → (sensitivityAt f y : ℝ) ≤ s₀)
    (ht₀ : ∀ y, f y = f x₀ → bitSensitivity u f y ≤ t₀)
    (ht₁ : ∀ y, f y ≠ f x₀ → bitSensitivity u f y ≤ t₁) :
    (u false + u true) * (2 * ∑ j, w j) ≤
      (∑ j, w j) * t₁ + d * t₀ + (u false + u true) * (d * s₀) := by
  classical
  let Good (x : I → Bool) (z : J → I → Bool) : Prop :=
    f x = f x₀ ∧ (∀ j, f (z j) ≠ f x) ∧ ∀ i, load w x z i ≤ d
  let cost (x : I → Bool) (z : J → I → Bool) : ℝ := ∑ i, load w x z i
  let S : Finset ((I → Bool) × (J → I → Bool)) :=
    Finset.univ.filter fun p => Good p.1 p.2
  have memS (x : I → Bool) (z : J → I → Bool) : (x,z) ∈ S ↔ Good x z := by
    simp [S]
  have hstart : Good x₀ (fun j => flip x₀ (B j)) := by
    refine ⟨rfl, hB, fun i => ?_⟩
    calc
      load w x₀ (fun j => flip x₀ (B j)) i =
          ∑ j, if i ∈ B j then w j else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hi : i ∈ B j <;> cases hx : x₀ i <;> simp [mark, flip, hi, hx]
      _ ≤ d := hc i
  obtain ⟨⟨x,z⟩, hxz, hmin⟩ := S.exists_min_image (fun p => cost p.1 p.2)
    ⟨_, (memS _ _).2 hstart⟩
  have hg := (memS x z).1 hxz

  have move (i : I) (y : I → Bool) (fo : f y = f x)
      (hy : ∀ k, k ≠ i → y k = x k) :
      load w x z i ≤ ∑ j, w j * mark (z j i ≠ y i ∧ pin f (z j) i) := by
    let t : J → I → Bool := fun j => fit f (z j) i (y i)
    have at_i : load w y t i = ∑ j, w j * mark (z j i ≠ y i ∧ pin f (z j) i) := by
      simp only [load, t, fit_miss]
    have rest (k : I) (hk : k ≠ i) : load w y t k = load w x z k := by
      unfold load
      apply Finset.sum_congr rfl
      intro j _
      rw [show t j k = z j k from fit_other f (z j) i (y i) k hk, hy k hk]
    apply le_of_not_gt
    intro hbad
    have hi : load w y t i < load w x z i := at_i.trans_lt hbad
    have hle (k : I) : load w y t k ≤ load w x z k := by
      by_cases h : k = i
      · simpa only [h] using hi.le
      · exact (rest k h).le
    have g : Good y t := by
      refine ⟨fo.trans hg.1, ?_, fun k => (hle k).trans (hg.2.2 k)⟩
      intro j
      simpa only [t, fit_value, fo] using hg.2.1 j
    have hsm : cost y t < cost x z :=
      Finset.sum_lt_sum (fun k _ => hle k) ⟨i, Finset.mem_univ _, hi⟩
    exact (not_lt_of_ge (hmin (y,t) ((memS y t).2 g))) hsm

  let a := u false + u true
  have ua (b : Bool) : a = u (!b) + u b := by
    cases b <;> simp [a, add_comm]
  have column (i : I) : a * load w x z i ≤
      (∑ j, w j * (u (z j i) * mark (pin f (z j) i))) +
        d * (u (x i) * mark (pin f x i)) := by
    let A := ∑ j, w j * mark (z j i ≠ x i ∧ pin f (z j) i)
    let E := ∑ j, w j * mark (z j i ≠ (flip x {i}) i ∧ pin f (z j) i)
    have old : load w x z i ≤ A := move i x rfl (by intro k _; rfl)
    have other : load w x z i ≤ E + d * mark (pin f x i) := by
      by_cases hp : pin f x i
      · have he : 0 ≤ E := Finset.sum_nonneg fun j _ =>
          mul_nonneg (hw j) (mark_nonneg (z j i ≠ (flip x {i}) i ∧ pin f (z j) i))
        rw [show mark (pin f x i) = 1 by simp [mark, hp], mul_one]
        linarith only [he, hg.2.2 i]
      · have eqf : f (flip x {i}) = f x := by simpa only [pin, not_not] using hp
        rw [show mark (pin f x i) = 0 by simp [mark, hp], mul_zero, add_zero]
        exact move i (flip x {i}) eqf (by intro k hk; simp [flip, hk])
    have splitCost : u (!(x i)) * A + u (x i) * E =
        ∑ j, w j * (u (z j i) * mark (pin f (z j) i)) := by
      simp only [A, E, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases q : pin f (z j) i
      · simp only [q, and_true]
        cases he : z j i <;> cases hb : x i <;> simp [mark, flip, he, hb, mul_comm]
      · simp [q, mark]
    calc
      a * load w x z i = u (!(x i)) * load w x z i + u (x i) * load w x z i := by
        rw [ua (x i), add_mul]
      _ ≤ u (!(x i)) * A + u (x i) * (E + d * mark (pin f x i)) :=
        add_le_add (mul_le_mul_of_nonneg_left old (hu _))
          (mul_le_mul_of_nonneg_left other (hu _))
      _ = (u (!(x i)) * A + u (x i) * E) + d * (u (x i) * mark (pin f x i)) := by ring
      _ = _ := by rw [splitCost]

  have covercol (i : I) :
      (∑ j, w j * mark (z j i ≠ x i ∧ pin f x i)) ≤ d * mark (pin f x i) := by
    by_cases h : pin f x i
    · simpa [h, mark, load] using hg.2.2 i
    · simp [h, mark]
  have lower : 2 * (∑ j, w j) ≤ cost x z + d * (sensitivityAt f x : ℝ) := by
    calc
      2 * (∑ j, w j) = ∑ j, w j * 2 := by rw [mul_comm, Finset.sum_mul]
      _ ≤ ∑ j, w j * ((∑ i, mark (z j i ≠ x i)) +
          ∑ i, mark (z j i ≠ x i ∧ pin f x i)) :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (row_two f x (z j) (hg.2.1 j)) (hw j)
      _ = cost x z + ∑ i, ∑ j, w j * mark (z j i ≠ x i ∧ pin f x i) := by
        simp only [cost, load, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
        congr 1 <;> apply Finset.sum_comm
      _ ≤ cost x z + ∑ i, d * mark (pin f x i) :=
        add_le_add le_rfl (Finset.sum_le_sum fun i _ => covercol i)
      _ = _ := by rw [← Finset.mul_sum, star_sum]
  have top : (∑ i, ∑ j, w j * (u (z j i) * mark (pin f (z j) i))) ≤
      (∑ j, w j) * t₁ := by
    calc
      _ = ∑ j, w j * bitSensitivity u f (z j) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [bitSensitivity, Finset.mul_sum]
      _ ≤ ∑ j, w j * t₁ := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (ht₁ _ (by rw [← hg.1]; exact hg.2.1 j)) (hw j)
      _ = _ := by rw [Finset.sum_mul]
  have upper : a * cost x z ≤ (∑ j, w j) * t₁ + d * bitSensitivity u f x := by
    calc
      a * cost x z = ∑ i, a * load w x z i := by
        change a * (∑ i, load w x z i) = _
        rw [Finset.mul_sum]
      _ ≤ ∑ i, ((∑ j, w j * (u (z j i) * mark (pin f (z j) i))) +
          d * (u (x i) * mark (pin f x i))) :=
        Finset.sum_le_sum fun i _ => column i
      _ = (∑ i, ∑ j, w j * (u (z j i) * mark (pin f (z j) i))) +
          d * bitSensitivity u f x := by
        simp only [bitSensitivity, Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := add_le_add top le_rfl
  have ha : 0 ≤ a := add_nonneg (hu _) (hu _)
  calc
    a * (2 * ∑ j, w j) ≤ a * (cost x z + d * (sensitivityAt f x : ℝ)) :=
      mul_le_mul_of_nonneg_left lower ha
    _ = a * cost x z + a * (d * (sensitivityAt f x : ℝ)) := mul_add _ _ _
    _ ≤ _ := add_le_add
      (upper.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (ht₀ x hg.1) hd)))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h₀ x hg.1) hd) ha)

theorem fractional_fiber_inequality {I J : Type} [Fintype I] [Fintype J]
    (f : (I → Bool) → Bool) (x₀ : I → Bool) (B : J → Finset I)
    (w : J → ℝ) (d s₀ s₁ : ℝ) (hw : ∀ j, 0 ≤ w j) (hd : 0 ≤ d)
    (hB : ∀ j, f (flip x₀ (B j)) ≠ f x₀)
    (hc : ∀ i, (∑ j, if i ∈ B j then w j else 0) ≤ d)
    (h₀ : ∀ y, f y = f x₀ → (sensitivityAt f y : ℝ) ≤ s₀)
    (h₁ : ∀ y, f y ≠ f x₀ → (sensitivityAt f y : ℝ) ≤ s₁) :
    4 * (∑ j, w j) ≤ (∑ j, w j) * s₁ + 3 * (d * s₀) := by
  have eqs (y : I → Bool) : bitSensitivity (fun _ => 1) f y = (sensitivityAt f y : ℝ) := by
    simpa only [bitSensitivity, one_mul] using star_sum f y
  have h := weighted_fiber_inequality f x₀ B w (fun _ => 1) d s₀ s₀ s₁ hw
    (fun _ => zero_le_one) hd hB hc h₀
    (fun y hy => (eqs y).trans_le (h₀ y hy)) (fun y hy => (eqs y).trans_le (h₁ y hy))
  linarith only [h]

theorem small_bias_quadratic {I J : Type} [Fintype I] [Fintype J]
    (f : (I → Bool) → Bool) (x₀ : I → Bool) (B : J → Finset I)
    (w : J → ℝ) (d L q : ℝ) (hw : ∀ j, 0 ≤ w j) (hd : 0 ≤ d)
    (hL : 0 ≤ L) (hq : 0 < q) (hq₁ : q ≤ 1) (hlq : 1 ≤ L * q)
    (hcut : (L - 2) * q ≤ 1)
    (hB : ∀ j, f (flip x₀ (B j)) ≠ f x₀)
    (hc : ∀ i, (∑ j, if i ∈ B j then w j else 0) ≤ d)
    (h₀ : ∀ y, f y = f x₀ → bitSensitivity (fun b => if b then q else 1) f y ≤ L)
    (h₁ : ∀ y, f y ≠ f x₀ → bitSensitivity (fun b => if b then q else 1) f y ≤ L*q) :
    (∑ j, w j) ≤ d * L^2 := by
  classical
  let u (b : Bool) : ℝ := if b then q else 1
  have hmin (b : Bool) : q ≤ u b := by cases b <;> simp [u, hq₁]
  have low (y : I → Bool) (hy : f y = f x₀) : (sensitivityAt f y : ℝ) ≤ L / q := by
    apply (le_div_iff₀ hq).mpr
    calc
      (sensitivityAt f y : ℝ) * q = ∑ i, q * mark (pin f y i) := by
        rw [← star_sum, mul_comm, Finset.mul_sum]
      _ ≤ bitSensitivity u f y := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (hmin (y i)) (mark_nonneg (pin f y i))
      _ ≤ L := h₀ y hy
  let W := ∑ j, w j
  have h := weighted_fiber_inequality f x₀ B w u d (L/q) L (L*q) hw
    (fun b => hq.le.trans (hmin b)) hd hB hc low h₀ h₁
  change (1+q)*(2*W) ≤ W*(L*q) + d*L + (1+q)*(d*(L/q)) at h
  have hp : 0 ≤ 1 + (2-L)*q := by linarith only [hcut]
  have hlead : 0 < 2*(1+q)-L*q := by linarith only [hcut]
  have coeff : L + (1+q)*(L/q) ≤ (2*(1+q)-L*q)*L^2 := by
    apply le_of_not_gt
    intro hbad
    have hs := mul_lt_mul_of_pos_right hbad hq
    have e : (L + (1+q)*(L/q))*q = L*q + (1+q)*L := by
      field_simp [ne_of_gt hq] <;> ring
    rw [e] at hs
    nlinarith only [hs, mul_nonneg hL (mul_nonneg (sub_nonneg.mpr hlq) hp)]
  have bound : (2*(1+q)-L*q)*W ≤ (2*(1+q)-L*q)*(d*L^2) := by
    calc
      (2*(1+q)-L*q)*W ≤ d*(L+(1+q)*(L/q)) := by linarith only [h]
      _ ≤ d*((2*(1+q)-L*q)*L^2) := mul_le_mul_of_nonneg_left coeff hd
      _ = _ := by ring
  exact le_of_not_gt fun hbad =>
    (not_lt_of_ge bound) (mul_lt_mul_of_pos_left hbad hlead)

/-- Outside the interval `1 ≤ L*q` and `q ≤ L`, a sensitive edge cannot
have a `true` bit at its base-output end. The packing bound is then linear. -/
theorem extreme_bias_linear {I J : Type} [Fintype I] [Fintype J]
    (f : (I → Bool) → Bool) (x₀ : I → Bool) (B : J → Finset I)
    (w : J → ℝ) (d L q : ℝ) (hw : ∀ j, 0 ≤ w j) (hd : 0 ≤ d)
    (hq : 0 ≤ q) (hext : L < q ∨ L*q < 1)
    (hB : ∀ j, f (flip x₀ (B j)) ≠ f x₀)
    (hc : ∀ i, (∑ j, if i ∈ B j then w j else 0) ≤ d)
    (h₀ : ∀ y, f y = f x₀ → bitSensitivity (fun b => if b then q else 1) f y ≤ L)
    (h₁ : ∀ y, f y ≠ f x₀ → bitSensitivity (fun b => if b then q else 1) f y ≤ L*q) :
    (∑ j, w j) ≤ d * L := by
  classical
  let u (b : Bool) : ℝ := if b then q else 1
  let v (b : Bool) : ℝ := if b then 0 else 1
  have hu (b : Bool) : 0 ≤ u b := by cases b <;> simp [u, hq]
  have pin_le (y : I → Bool) (i : I) (h : pin f y i) :
      u (y i) ≤ bitSensitivity u f y := by
    calc
      u (y i) = u (y i) * mark (pin f y i) := by simp [mark, h]
      _ ≤ _ := Finset.single_le_sum (fun (k : I) _ =>
        mul_nonneg (hu (y k)) (mark_nonneg (pin f y k))) (Finset.mem_univ i)
  have back (y : I → Bool) (i : I) (h : pin f y i) : pin f (flip y {i}) i := by
    have hh : flip (flip y {i}) {i} = y := by
      funext k
      by_cases e : k = i <;> simp [flip, e]
    change f (flip (flip y {i}) {i}) ≠ f (flip y {i})
    rw [hh]
    exact Ne.symm h
  have base_bit (y : I → Bool) (i : I) (hy : f y = f x₀) (h : pin f y i) :
      y i = false := by
    cases hb : y i with
    | false => rfl
    | true =>
      exfalso
      rcases hext with e | e
      · have hh := (pin_le y i h).trans (h₀ y hy)
        exact (not_le_of_gt e) (by simpa [u, hb] using hh)
      · have hz : f (flip y {i}) ≠ f x₀ := by rw [← hy]; exact h
        have hh := (pin_le _ i (back y i h)).trans (h₁ _ hz)
        exact (not_le_of_gt e) (by simpa [u, flip, hb] using hh)
  have opp_bit (y : I → Bool) (i : I) (hy : f y ≠ f x₀) (h : pin f y i) :
      y i = true := by
    have hz : f (flip y {i}) = f x₀ :=
      (bool_opp h).trans (bool_opp (Ne.symm hy)).symm
    have hh := base_bit _ i hz (back y i h)
    cases hb : y i with
    | false => simp [flip, hb] at hh
    | true => rfl
  have base_eq (y : I → Bool) (hy : f y = f x₀) (g : Bool → ℝ) (hg : g false = 1) :
      bitSensitivity g f y = (sensitivityAt f y : ℝ) := by
    rw [← star_sum]
    unfold bitSensitivity
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : pin f y i
    · rw [base_bit y i hy h, hg, one_mul]
    · simp [mark, h]
  have base (y : I → Bool) (hy : f y = f x₀) : (sensitivityAt f y : ℝ) ≤ L :=
    (base_eq y hy u rfl).symm.trans_le (h₀ y hy)
  have opp (y : I → Bool) (hy : f y ≠ f x₀) : bitSensitivity v f y ≤ 0 := by
    have hz : bitSensitivity v f y = 0 := by
      unfold bitSensitivity
      apply Finset.sum_eq_zero
      intro i _
      by_cases h : pin f y i
      · simp [opp_bit y i hy h, v]
      · simp [mark, h]
    exact hz.le
  have h := weighted_fiber_inequality f x₀ B w v d L L 0 hw
    (by intro b; cases b <;> simp [v]) hd hB hc base
    (fun y hy => (base_eq y hy v rfl).trans_le (base y hy)) opp
  change (1+0)*(2*∑ j, w j) ≤ (∑ j, w j)*0 + d*L + (1+0)*(d*L) at h
  linarith only [h]

end MedianCharge



end Problem

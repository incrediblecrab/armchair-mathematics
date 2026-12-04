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
  rw [← Finset.sum_filter] <;> simp

private def pin {I : Type} (f : (I → Bool) → Bool) (x : I → Bool) (i : I) : Prop :=
  f (flip x {i}) ≠ f x

private theorem star_sum {I : Type} [Fintype I] (f : (I → Bool) → Bool) (x : I → Bool) :
    (∑ i, mark (pin f x i)) = (sensitivityAt f x : ℝ) := by
  classical
  refine (mark_sum (pin f x)).trans ?_
  unfold sensitivityAt
  apply congrArg (fun S : Finset I => (S.card : ℝ))
  ext i <;> simp [pin]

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
    ext i <;> simp [D]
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
      _ ≤ _ := Finset.single_le_sum (fun a _ => mark_nonneg _) (Finset.mem_univ i)
  rw [hcard, hone]
  push_cast
  linarith only [hcharge]

/-- With opposite-output sensitivity at most three, the fractional packing mass
is at most `3 * (d * s₀)`, hence at most `9 * d` at global sensitivity three. -/
theorem fractional_fiber_inequality {I J : Type} [Fintype I] [Fintype J]
    (f : (I → Bool) → Bool) (x₀ : I → Bool) (B : J → Finset I)
    (w : J → ℝ) (d s₀ s₁ : ℝ) (hw : ∀ j, 0 ≤ w j) (hd : 0 ≤ d)
    (hB : ∀ j, f (flip x₀ (B j)) ≠ f x₀)
    (hc : ∀ i, (∑ j, if i ∈ B j then w j else 0) ≤ d)
    (h₀ : ∀ y, f y = f x₀ → (sensitivityAt f y : ℝ) ≤ s₀)
    (h₁ : ∀ y, f y ≠ f x₀ → (sensitivityAt f y : ℝ) ≤ s₁) :
    4 * (∑ j, w j) ≤ (∑ j, w j) * s₁ + 3 * (d * s₀) := by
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

  have column (i : I) : 2 * load w x z i ≤
      (∑ j, w j * mark (pin f (z j) i)) + d * mark (pin f x i) := by
    have old := move i x rfl (by intro k _; rfl)
    by_cases hp : pin f x i
    · have a : load w x z i ≤ ∑ j, w j * mark (pin f (z j) i) := by
        refine old.trans (Finset.sum_le_sum ?_)
        intro j _
        by_cases e : z j i ≠ x i <;> by_cases q : pin f (z j) i <;>
          simp [mark, e, q, hw j]
      rw [show mark (pin f x i) = 1 by simp [mark, hp], mul_one]
      linarith only [a, hg.2.2 i]
    · have eqf : f (flip x {i}) = f x := by simpa only [pin, not_not] using hp
      have alt := move i (flip x {i}) eqf (by intro k hk; simp [flip, hk])
      have both :
          (∑ j, w j * mark (z j i ≠ x i ∧ pin f (z j) i)) +
          (∑ j, w j * mark (z j i ≠ (flip x {i}) i ∧ pin f (z j) i)) =
          ∑ j, w j * mark (pin f (z j) i) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        by_cases q : pin f (z j) i
        · simp only [q, and_true]
          cases he : z j i <;> cases hb : x i <;> simp [mark, flip, he, hb]
        · simp [q, mark]
      rw [show mark (pin f x i) = 0 by simp [mark, hp], mul_zero, add_zero]
      linarith only [old, alt, both]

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
  have top : (∑ i, ∑ j, w j * mark (pin f (z j) i)) ≤ (∑ j, w j) * s₁ := by
    calc
      _ = ∑ j, w j * (sensitivityAt f (z j) : ℝ) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [← Finset.mul_sum, star_sum]
      _ ≤ ∑ j, w j * s₁ := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (h₁ _ (by rw [← hg.1]; exact hg.2.1 j)) (hw j)
      _ = _ := by rw [Finset.sum_mul]
  have upper : 2 * cost x z ≤ (∑ j, w j) * s₁ + d * (sensitivityAt f x : ℝ) := by
    calc
      2 * cost x z = ∑ i, 2 * load w x z i := by
        change 2 * (∑ i, load w x z i) = _
        rw [Finset.mul_sum]
      _ ≤ ∑ i, ((∑ j, w j * mark (pin f (z j) i)) + d * mark (pin f x i)) :=
        Finset.sum_le_sum fun i _ => column i
      _ = (∑ i, ∑ j, w j * mark (pin f (z j) i)) + d * (sensitivityAt f x : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, star_sum]
      _ ≤ _ := add_le_add top le_rfl
  have bd := mul_le_mul_of_nonneg_left (h₀ x hg.1) hd
  linarith only [lower, upper, bd]

end MedianCharge



end Problem

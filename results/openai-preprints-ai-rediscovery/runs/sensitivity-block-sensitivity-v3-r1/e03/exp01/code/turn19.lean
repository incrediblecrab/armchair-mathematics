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

namespace FracOR

noncomputable def copies {I : Type} {t : ℕ} (f : (I → Bool) → Bool)
    (z : Fin t × I → Bool) : Bool := by
  classical
  exact decide (∃ a, f (fun i => z (a,i)) = true)

theorem copies_true {I : Type} {t : ℕ} (f : (I → Bool) → Bool)
    (z : Fin t × I → Bool) :
    copies f z = true ↔ ∃ a, f (fun i => z (a,i)) = true := by
  classical
  simp [copies]

theorem copies_sens {I : Type} [Fintype I] (t : ℕ)
    (f : (I → Bool) → Bool) {u v : ℕ}
    (lo : ∀ x, f x = false → sensitivityAt f x ≤ u)
    (hi : ∀ x, f x = true → sensitivityAt f x ≤ v) :
    sensitivity (copies (t := t) f) ≤ max (t*u) v := by
  classical
  unfold sensitivity
  apply Finset.sup_le
  intro z _
  let Y (a : Fin t) := fun i : I => z (a,i)
  let V (a : Fin t) := Finset.univ.filter fun i => f (flip (Y a) {i}) ≠ f (Y a)
  let T (a : Fin t) := (V a).image (Prod.mk a)
  let E := Finset.univ.filter fun p => copies f (flip z {p}) ≠ copies f z
  have localize (a : Fin t) (p : Fin t × I)
      (h : f (fun i => flip z {p} (a,i)) ≠ f (Y a)) : p ∈ T a := by
    rcases p with ⟨r,k⟩
    by_cases hr : a = r
    · subst r
      have row : (fun i => flip z {(a,k)} (a,i)) = flip (Y a) {k} := by
        funext i
        simp [flip,Y]
      rw [row] at h
      exact Finset.mem_image.mpr
        ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
    · have row : (fun i => flip z {(r,k)} (a,i)) = Y a := by
        funext i
        simp [flip,Y,hr]
      exact False.elim (h (congrArg f row))
  change E.card ≤ max (t*u) v
  cases hz : copies f z with
  | false =>
    have zero (r : Fin t) : f (Y r) = false := by
      cases h : f (Y r) with
      | false => rfl
      | true =>
        have ht := (copies_true f z).mpr ⟨r,h⟩
        simp [hz] at ht
    have incl : E ⊆ Finset.univ.biUnion T := by
      intro p hp
      have ht : copies f (flip z {p}) = true := by
        simpa [hz] using (Finset.mem_filter.mp hp).2
      obtain ⟨r,hr⟩ := (copies_true f _).mp ht
      exact Finset.mem_biUnion.mpr ⟨r,Finset.mem_univ _,
        localize r p (by rw [hr,zero r]; decide)⟩
    calc
      E.card ≤ (Finset.univ.biUnion T).card := Finset.card_le_card incl
      _ ≤ ∑ r : Fin t, (T r).card := Finset.card_biUnion_le
      _ ≤ ∑ _r : Fin t, u := Finset.sum_le_sum fun r _ =>
        Finset.card_image_le.trans (lo (Y r) (zero r))
      _ = t*u := by simp
      _ ≤ _ := le_max_left _ _
  | true =>
    obtain ⟨r,hr⟩ := (copies_true f z).mp hz
    have incl : E ⊆ T r := by
      intro p hp
      apply localize
      intro he
      apply (Finset.mem_filter.mp hp).2
      rw [hz]
      exact (copies_true f _).mpr ⟨r,he.trans hr⟩
    exact (Finset.card_le_card incl).trans
      (Finset.card_image_le.trans ((hi (Y r) hr).trans (le_max_right _ _)))

theorem copies_packing {I : Type} [Fintype I] (t : ℕ)
    (f : (I → Bool) → Bool) {b d : ℕ} (A : Fin b → Finset I)
    (base : f (fun _ => false) = false)
    (hit : ∀ j, f (flip (fun _ => false) (A j)) = true)
    (load : ∀ i, Fintype.card {j : Fin b // i ∈ A j} ≤ d) :
    ∃ D : Fin (t*b) → Finset (Fin t × I),
      copies (t := t) f (fun _ => false) = false ∧
      (∀ j, copies f (flip (fun _ => false) (D j)) = true) ∧
      ∀ p, Fintype.card {j : Fin (t*b) // p ∈ D j} ≤ d := by
  classical
  let e : Fin t × Fin b ≃ Fin (t*b) := finProdFinEquiv
  let D (j : Fin (t*b)) := (A (e.symm j).2).image (Prod.mk (e.symm j).1)
  have memD (j : Fin (t*b)) (a : Fin t) (i : I) :
      (a,i) ∈ D j ↔ (e.symm j).1 = a ∧ i ∈ A (e.symm j).2 := by
    constructor
    · intro h
      obtain ⟨l,hl,he⟩ := Finset.mem_image.mp h
      exact ⟨congrArg Prod.fst he,(congrArg Prod.snd he : l = i) ▸ hl⟩
    · rintro ⟨ha,hi⟩
      exact Finset.mem_image.mpr ⟨i,hi,Prod.ext ha rfl⟩
  refine ⟨D,by simp [copies,base],?_,?_⟩
  · intro j
    apply (copies_true f _).mpr
    refine ⟨(e.symm j).1,?_⟩
    have row : (fun i => flip (fun _ => false) (D j) ((e.symm j).1,i)) =
        flip (fun _ => false) (A (e.symm j).2) := by
      funext i
      simp [flip,memD]
    rw [row]
    exact hit _
  · rintro ⟨a,i⟩
    let R : {j : Fin (t*b) // (a,i) ∈ D j} → {l : Fin b // i ∈ A l} :=
      fun j => ⟨(e.symm j.val).2,((memD j.val a i).mp j.property).2⟩
    refine (Fintype.card_le_of_injective R ?_).trans (load i)
    intro j l he
    apply Subtype.ext
    apply e.symm.injective
    exact Prod.ext ((((memD j.val a i).mp j.property).1).trans
      (((memD l.val a i).mp l.property).1.symm)) (congrArg Subtype.val he)

end FracOR



end Problem

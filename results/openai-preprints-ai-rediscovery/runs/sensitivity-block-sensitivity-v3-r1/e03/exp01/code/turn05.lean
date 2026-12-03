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

namespace FracPack

def comp {I K : Type} (f : (I → Bool) → Bool)
    (g : (K → Bool) → Bool) (z : I × K → Bool) : Bool :=
  f (fun i => g (fun k => z (i,k)))

theorem sens_comp_le {I K : Type} [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool) (g : (K → Bool) → Bool) :
    sensitivity (comp f g) ≤ sensitivity f * sensitivity g := by
  classical
  unfold sensitivity at ⊢
  apply Finset.sup_le
  intro z _
  let Y (i : I) := fun k : K => z (i,k)
  let X := fun i => g (Y i)
  let U := Finset.univ.filter fun i => f (flip X {i}) ≠ f X
  let V := fun i => Finset.univ.filter fun k => g (flip (Y i) {k}) ≠ g (Y i)
  let T := fun i => (V i).image (Prod.mk i)
  have incl : (Finset.univ.filter fun p => comp f g (flip z {p}) ≠ comp f g z)
      ⊆ U.biUnion T := by
    rintro ⟨i,k⟩ hp
    have hc := (Finset.mem_filter.mp hp).2
    change f (fun a => g (fun t => flip z {(i,k)} (a,t))) ≠ f X at hc
    have row (a : I) :
        (fun t => flip z {(i,k)} (a,t)) =
        if a = i then flip (Y a) {k} else Y a := by
      by_cases ha : a = i
      · subst a
        funext t
        simp [flip,Y]
      · funext t
        simp [flip,Y,ha]
    have inner : g (flip (Y i) {k}) ≠ g (Y i) := by
      intro he
      apply hc
      apply congrArg f
      funext a
      rw [row]
      by_cases ha : a = i
      · subst a
        simpa [X] using he
      · simp [ha,X]
    have opp : ∀ a b : Bool, a ≠ b → a = !b := by decide
    have outer : (fun a => g (fun t => flip z {(i,k)} (a,t))) =
        flip X {i} := by
      funext a
      rw [row]
      by_cases ha : a = i
      · subst a
        simpa only [if_true, flip, Finset.mem_singleton_self, X] using
          opp _ _ inner
      · simp [flip,ha,X]
    rw [outer] at hc
    apply Finset.mem_biUnion.mpr
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩, ?_⟩
    exact Finset.mem_image.mpr
      ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,inner⟩,rfl⟩
  have hU : U.card ≤ sensitivity f :=
    Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ X)
  have hV (i : I) : (V i).card ≤ sensitivity g :=
    Finset.le_sup (f := sensitivityAt g) (Finset.mem_univ (Y i))
  change _ ≤ sensitivity f * sensitivity g
  calc
    sensitivityAt (comp f g) z ≤ (U.biUnion T).card := Finset.card_le_card incl
    _ ≤ ∑ i ∈ U, (T i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ U, sensitivity g :=
      Finset.sum_le_sum fun i _ => Finset.card_image_le.trans (hV i)
    _ = U.card * sensitivity g := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hU

#check Fintype.card_congr
#check Finset.card_bij
#check Finset.le_sup
#check Finset.sup_le
#check Finset.card_image_of_injective
#check Fintype.card_prod
#check Fintype.card_subtype_compl
#check Finset.card_univ
#check Equiv.prodCongr
#check Fin.divNat
#check Fin.modNat
#check finProdFinEquiv
#check exists_nat_gt
#check one_add_mul_le_pow
end FracPack



end Problem

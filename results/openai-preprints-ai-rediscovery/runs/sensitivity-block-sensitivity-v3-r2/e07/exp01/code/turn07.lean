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
theorem independent_certificates_le_sensitivityAt
    {I : Type} [Fintype I] (f : (I → Bool) → Bool) (x : I → Bool)
    (J : Finset (Finset I)) (cert : Finset I → Finset I)
    (hd : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → Disjoint A B)
    (hc : ∀ B ∈ J, ∀ y : I → Bool,
      (∀ i ∈ cert B, y i = flip x B i) → f y ≠ f x)
    (hind : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → Disjoint (cert A) B) :
    ∃ y : I → Bool, f y = f x ∧ J.card ≤ sensitivityAt f y := by
  classical
  let U := J.biUnion id
  let Z := U.powerset.filter fun S => f (flip x S) = f x
  have hflip0 : flip x ∅ = x := by
    funext i
    simp [flip]
  have hZ : (∅ : Finset I) ∈ Z :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by rw [hflip0]⟩
  obtain ⟨S, hSZ, hmax⟩ := Z.exists_max_image Finset.card ⟨∅, hZ⟩
  have hs : S ⊆ U ∧ f (flip x S) = f x := by simpa [Z] using hSZ
  have hmiss (B : {B // B ∈ J}) : ∃ i, i ∈ B.val ∧ i ∉ S := by
    by_contra! h
    apply hc B.val B.property (flip x S) ?_ hs.2
    intro i hi
    by_cases hib : i ∈ B.val
    · simp [flip, hib, h i hib]
    · have his : i ∉ S := by
        intro his
        have hiU : i ∈ J.biUnion id := hs.1 his
        obtain ⟨A, hA, hiA⟩ := Finset.mem_biUnion.mp hiU
        have hne : B.val ≠ A := by
          intro he
          exact hib (he.symm ▸ hiA)
        exact Finset.disjoint_left.mp (hind B.val B.property A hA hne) hi hiA
      simp [flip, hib, his]
  choose g hg hn using hmiss
  have hsing (i : I) (hiU : i ∈ U) (his : i ∉ S) :
      f (flip (flip x S) {i}) ≠ f (flip x S) := by
    have hiZ : insert i S ∉ Z := by
      intro hm
      have hle := hmax (insert i S) hm
      simp [his] at hle
    have hne : f (flip x (insert i S)) ≠ f x := by
      intro he
      exact hiZ (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hiU hs.1), he⟩)
    have hflip : flip (flip x S) {i} = flip x (insert i S) := by
      funext k
      by_cases hk : k = i
      · subst k
        simp [flip, his]
      · simp [flip, hk]
    rwa [hflip, hs.2]
  let D : Finset I :=
    Finset.univ.filter fun i => f (flip (flip x S) {i}) ≠ f (flip x S)
  let F : ↥J → ↥D :=
    fun B => ⟨g B, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hsing _ (Finset.mem_biUnion.mpr ⟨B.val, B.property, hg B⟩) (hn B)⟩⟩
  have hF : Function.Injective F := by
    intro A B hab
    have he : g A = g B := congrArg Subtype.val hab
    by_contra hAB
    have hne : A.val ≠ B.val := fun h => hAB (Subtype.ext h)
    exact Finset.disjoint_left.mp (hd A.val A.property B.val B.property hne)
      (hg A) (he.symm ▸ hg B)
  refine ⟨flip x S, hs.2, ?_⟩
  change J.card ≤ D.card
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective F hF

namespace TrianglePacking

noncomputable def upCross {I : Type} [Fintype I]
    (g : Finset I → Bool) (S : Finset I) : Finset I :=
  Finset.univ.filter fun i => i ∉ S ∧ g (insert i S) ≠ g S

noncomputable def downCross {I : Type} [Fintype I]
    (g : Finset I → Bool) (S : Finset I) : Finset I :=
  Finset.univ.filter fun i => i ∈ S ∧ g (S.erase i) ≠ g S

theorem packing_le_transversal {I : Type} (J : Finset (Finset I))
    (w : Finset I → ℕ) (d : ℕ) (T : Finset I)
    (hhit : ∀ B ∈ J, ∃ i ∈ T, i ∈ B)
    (hload : ∀ i ∈ T, (∑ B ∈ J, if i ∈ B then w B else 0) ≤ d) :
    (∑ B ∈ J, w B) ≤ T.card * d := by
  classical
  calc
    (∑ B ∈ J, w B) ≤ ∑ B ∈ J, ∑ i ∈ T, if i ∈ B then w B else 0 := by
      apply Finset.sum_le_sum
      intro B hB
      obtain ⟨i, hi, hiB⟩ := hhit B hB
      simpa only [if_pos hiB] using
        (Finset.single_le_sum (f := fun j => if j ∈ B then w B else 0)
          (fun j _ => Nat.zero_le _) hi)
    _ = ∑ i ∈ T, ∑ B ∈ J, if i ∈ B then w B else 0 := Finset.sum_comm
    _ ≤ ∑ _i ∈ T, d := Finset.sum_le_sum hload
    _ = T.card * d := by simp

/-- If the packing mass exceeds the rejecting upward cap, some edge
    goes from accepting to rejecting as its coordinate increases. -/
theorem falling_edge_of_packing {I : Type} [Fintype I]
    (g : Finset I → Bool) (g0 : g ∅ = false) (J : Finset (Finset I))
    (w : Finset I → ℕ) (d k : ℕ) (ha : ∀ B ∈ J, g B = true)
    (hload : ∀ i : I, (∑ B ∈ J, if i ∈ B then w B else 0) ≤ d)
    (hmass : k * d < ∑ B ∈ J, w B)
    (hcap : ∀ S, g S = false → (upCross g S).card ≤ k) :
    ∃ (S : Finset I) (i : I), i ∉ S ∧ g S = true ∧ g (insert i S) = false := by
  classical
  by_contra hnone
  have hstep (B : Finset I) (i : I) (hb : g B = true) : g (insert i B) = true := by
    by_cases hi : i ∈ B
    · simpa only [Finset.insert_eq_of_mem hi] using hb
    · cases he : g (insert i B) with
      | false => exact False.elim (hnone ⟨B, i, hi, hb, he⟩)
      | true => rfl
  let Z := Finset.univ.filter fun S : Finset I => g S = false
  have hz : (∅ : Finset I) ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, g0⟩
  obtain ⟨S, hSZ, hmax⟩ := Z.exists_max_image Finset.card ⟨_, hz⟩
  have hS : g S = false := (Finset.mem_filter.mp hSZ).2
  have hout (i : I) (hi : i ∉ S) : i ∈ upCross g S := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, hi, ?_⟩
    intro he
    have hm : insert i S ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.trans hS⟩
    have hbad := hmax _ hm
    simp [hi] at hbad
  have hhit (B : Finset I) (hB : B ∈ J) : ∃ i ∈ upCross g S, i ∈ B := by
    by_contra! hn
    have hsub : B ⊆ S := by
      intro i hi
      by_contra hh
      exact hn i (hout i hh) hi
    have htrue (T : Finset I) : g (T ∪ B) = true := by
      induction T using Finset.induction_on with
      | empty => simpa using ha B hB
      | insert i T hi ih => simpa only [Finset.insert_union] using hstep (T ∪ B) i ih
    have hbad := htrue S
    rw [Finset.union_eq_left.mpr hsub, hS] at hbad
    cases hbad
  exact (not_lt_of_ge ((packing_le_transversal J w d _ hhit (fun i _ => hload i)).trans
    (Nat.mul_le_mul_right d (hcap S hS)))) hmass

/-- Supplies the two hypotheses of `seven_menus` for any packing of
    mass greater than three, with no symmetry assumption on the function. -/
theorem ratio_bounds_of_packing {I : Type} [Fintype I]
    (g : Finset I → Bool) (g0 : g ∅ = false) (J : Finset (Finset I))
    (w : Finset I → ℕ) (d : ℕ) (ha : ∀ B ∈ J, g B = true)
    (hload : ∀ i : I, (∑ B ∈ J, if i ∈ B then w B else 0) ≤ d)
    (hmass : 3 * d < ∑ B ∈ J, w B) {r : ℝ} (hr : 0 < r)
    (h0 : ∀ S, g S = false →
      ((upCross g S).card : ℝ) + r * (downCross g S).card < Real.sqrt 10)
    (h1 : ∀ S, g S = true →
      ((upCross g S).card : ℝ) + r * (downCross g S).card < r * Real.sqrt 10) :
    1 < r * Real.sqrt 10 ∧ r < Real.sqrt 10 := by
  classical
  have hcap (S : Finset I) (hs : g S = false) : (upCross g S).card ≤ 3 := by
    have hh := h0 S hs
    have hsqrt := Real.sq_sqrt (show (0 : ℝ) ≤ 10 by norm_num)
    have hsmall : ((upCross g S).card : ℝ) < 4 := by
      have hn : 0 ≤ r * ((downCross g S).card : ℝ) := by positivity
      nlinarith
    have hh' : (upCross g S).card < 4 := by exact_mod_cast hsmall
    omega
  obtain ⟨S, i, hi, hs, ht⟩ :=
    falling_edge_of_packing g g0 J w d 3 ha hload hmass hcap
  have hu : i ∈ upCross g S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, by simp [ht, hs]⟩
  have hd : i ∈ downCross g (insert i S) := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, Finset.mem_insert_self _ _,
      by simp [Finset.erase_insert hi, hs, ht]⟩
  have hu' : 1 ≤ (upCross g S).card := Finset.card_pos.mpr ⟨_, hu⟩
  have hd' : 1 ≤ (downCross g (insert i S)).card := Finset.card_pos.mpr ⟨_, hd⟩
  have huR : (1 : ℝ) ≤ (upCross g S).card := by exact_mod_cast hu'
  have hdR : (1 : ℝ) ≤ (downCross g (insert i S)).card := by exact_mod_cast hd'
  constructor
  · have hh := h1 S hs
    have hn : 0 ≤ r * ((downCross g S).card : ℝ) := by positivity
    linarith
  · have hh := h0 _ ht
    have hm := mul_le_mul_of_nonneg_left hdR hr.le
    have hn : (0 : ℝ) ≤ (upCross g (insert i S)).card := by positivity
    linarith

end TrianglePacking



end Problem
